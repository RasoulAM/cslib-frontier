/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.Basic
public import CslibFrontier.Privacy.DifferentialPrivacy.Hamming
public import CslibFrontier.Privacy.DifferentialPrivacy.RandomizedResponse
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.PMF.Mix
public import CslibFrontier.Probability.PoissonBinomial
public import CslibFrontier.Probability.Uniform.Shuffle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Multiset.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Privacy.DifferentialPrivacy.SmoothedDP
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.HockeyStickMixture
import CslibFrontier.Probability.IID.Fintype
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PoissonBinomial.Reflection
import CslibFrontier.Probability.Product.Resample
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.FieldSimp

/-!
# Privacy amplification by shuffling (the clone reduction)

This module formalizes the clone reduction and closed-form privacy amplification bounds for
shuffling adaptive and non-adaptive locally differentially private randomizers
([FeldmanMcMillanTalwar2021], Section 3, Theorems 3.1, 3.2, 3.8, Lemmas 3.3, 3.4, 3.5, and
Appendix A Lemma A.1).

Given `n` users holding a dataset `x : Fin n → D`, `adaptiveShuffle R x` draws a uniformly random
permutation `π : Equiv.Perm (Fin n)` and runs an adaptive sequence of local randomizers
`R : List S → D → PMF S` on the shuffled records `x (π 0), …, x (π (n - 1))`. When `R` does not
depend on prior outputs, `adaptiveShuffle (fun _ => R) x` coincides with `shuffleReports R x`,
which first applies `R` independently to each record and then uniformly shuffles the `n` reports
(`shuffleReports_eq_adaptiveShuffle`), and is mutually equivalent under post-processing to
releasing the anonymized multiset of reports (`shuffleReports_map_multiset`,
`shuffleMultiset_bind_eq_shuffleReports`).

## Main definitions

* `Cslib.Privacy.halfI`, `Cslib.Privacy.expNegI`, `Cslib.Privacy.rrBias`: unit-interval weights
  `1 / 2`, `exp (-ε₀)`, and `exp ε₀ / (exp ε₀ + 1)`.
* `Cslib.Privacy.clonePairLaw`, `Cslib.Privacy.cloneP0`, `Cslib.Privacy.cloneQ0`,
  `Cslib.Privacy.cloneP`, `Cslib.Privacy.cloneQ`: the two-coordinate binomial clone-count
  distributions `(A + 1, C - A)` / `(A, C - A + 1)` and their `rrBias ε₀`-mixed versions
  `(A + Δ, C - A + 1 - Δ)` / `(A + 1 - Δ, C - A + Δ)` with `C ∼ Bin(n - 1, exp (-ε₀))` and
  `A ∼ Bin(C, 1 / 2)` ([FeldmanMcMillanTalwar2021, Theorem 3.2]).
* `Cslib.Privacy.shuffleEpsilon`: the closed-form amplified privacy loss
  `log (1 + ((exp ε₀ - 1) / (exp ε₀ + 1)) * (8 √(exp ε₀ log (4 / δ)) / √n + 8 exp ε₀ / n))`
  ([FeldmanMcMillanTalwar2021, Theorem 3.1 eq. (1), Lemma 3.5 eq. (7)]).
* `Cslib.Privacy.runAdaptiveAux`, `Cslib.Privacy.runAdaptive`, `Cslib.Privacy.adaptiveShuffle`:
  sequential adaptive local protocol on a uniformly shuffled dataset.
* `Cslib.Privacy.shuffleReports`, `Cslib.Privacy.shuffleMultiset`: non-adaptive report shuffler
  and anonymized multiset-to-shuffled-list kernel.

## Main results

* `Cslib.Privacy.exists_binaryRR_decomp`: binary randomized-response decomposition of any
  `ε₀`-indistinguishable pair ([FeldmanMcMillanTalwar2021, Lemma 3.4]).
* `Cslib.Privacy.exists_leftover_decomp`: clone-and-leftover mixture decomposition of any
  `ε₀`-LDP distribution relative to two anchor inputs ([FeldmanMcMillanTalwar2021, §3, eq. (5)]).
* `Cslib.Privacy.exists_postprocessing_adaptiveShuffle_of_cloneDecomp`: abstract clone reduction
  ([FeldmanMcMillanTalwar2021, Lemma 3.3]).
* `Cslib.Privacy.exists_postprocessing_adaptiveShuffle`: post-processing reduction from
  `adaptiveShuffle R x` / `adaptiveShuffle R y` to `cloneP (n - 1) ε₀` / `cloneQ (n - 1) ε₀`
  ([FeldmanMcMillanTalwar2021, Theorem 3.2]), yielding immediate data-processing bounds for
  `hockeyStick`, `renyiDiv`, and arbitrary Csiszár `efDiv`.
* `Cslib.Privacy.hockeyStick_cloneP0_cloneQ0_le`: concentration bound for the unmixed clone pair
  ([FeldmanMcMillanTalwar2021, Lemma A.1]).
* `Cslib.Privacy.hockeyStick_cloneP_cloneQ_le`: hockey-stick divergence bound for the mixed clone
  pair ([FeldmanMcMillanTalwar2021, Lemma 3.5]).
* `Cslib.Privacy.differentiallyPrivate_adaptiveShuffle`,
  `Cslib.Privacy.differentiallyPrivate_shuffleReports`,
  `Cslib.Privacy.differentiallyPrivate_shuffleReports_randomizedResponseLaw`: closed-form
  `(shuffleEpsilon n ε₀ δ, δ)`-central DP amplification for adaptive and non-adaptive `ε₀`-LDP
  protocols and binary randomized response ([FeldmanMcMillanTalwar2021, Theorem 3.1]).
* `Cslib.Privacy.differentiallyPrivate_adaptiveShuffle_approx`: extension of adaptive shuffle
  amplification to `(ε₀, δ₀)`-DP local randomizers with additive failure slack
  `δ + (exp (shuffleEpsilon n ε₀ δ) + 1) * (1 + exp (-ε₀) / 2) * n * δ₀`
  ([FeldmanMcMillanTalwar2021, Theorem 3.8]), invoking
  `Cslib.Privacy.hockeyStick_le_iff_exists_closeTo` and
  `Cslib.Privacy.DifferentiallyPrivate.exists_closeTo` from `SmoothedDP.lean` for Lemma 3.7.

## Model notes

* In [FeldmanMcMillanTalwar2021, Theorems 3.1 and 3.8], the range spaces `S⁽ⁱ⁾` may vary with the
  round `i` and `δ` is written as `δ ∈ [0, 1]`; here all rounds share a common output type `S`
  (any varying family embeds via a sigma type) and we require `0 < δ` and `δ ≤ 1` (matching Lemma
  3.5) because `log (2 / δ)` and `log (4 / δ)` are undefined at `δ = 0`.
* The threshold hypothesis is written in the division-free form
  `16 * Real.log (2 / δ) ≤ Real.exp (-ε₀) * n` (which excludes `n = 0` without relying on
  `Real.log 0 = 0`) and shown equivalent to `ε₀ ≤ Real.log (n / (16 * Real.log (2 / δ)))` for
  `0 < n` (`le_log_div_iff_mul_log_le_exp_neg_mul`).

## References

* [V. Feldman, A. McMillan, and K. Talwar, *Hiding Among the Clones: A Simple and Nearly Optimal
  Analysis of Privacy Amplification by Shuffling*][FeldmanMcMillanTalwar2021],
  arXiv:2012.12803v3 (7 Sep 2021), Section 3 and Appendices A, C.
-/

open scoped BigOperators ENNReal unitInterval

public section

namespace Cslib.Privacy

open Cslib.Probability (CloseTo shuffleList shuffleList_perm)
open Cslib.Probability.PMF
  (bind_map_apply_eq_of_unique bind_mix chernoff_lower_tail coin coin_apply coin_apply_toReal
   efDiv efDiv_bind_le eq_of_le
   hockeyStick hockeyStick_anti hockeyStick_bind_le hockeyStick_bind_mixture_le
   hockeyStick_bind_mixture_le_of_le hockeyStick_eq_zero_iff hockeyStick_le_one hockeyStick_map_le
   hockeyStick_mix_le
   hockeyStick_one_comm hockeyStick_one_le_iff_closeTo hockeyStick_self iid iid_apply
   IsFDivGen map_apply_of_injective map_congr_on_support
   map_pi_count_eq_poissonBinomial_replicate mix mix_apply mix_bind mix_map mix_one
   mix_self mix_symm
   pi piFin piFin_apply piFin_bind piFin_const piFin_eq_pi piFin_map piFin_map_comp_perm
   pi_apply pi_bind_update pi_map pi_sum_ge_mean_add pi_update_pure
   poissonBinomial poissonBinomial_cons poissonBinomial_nil
   poissonBinomial_replicate_apply_toReal poissonBinomial_replicate_map_sub
   renyiDiv renyiDiv_bind_le uniformOfFintype)

section CloneDistributions

/-- The fair-coin probability `1 / 2` in the unit interval. -/
@[expose] noncomputable def halfI : I :=
  ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩

/-- For `0 ≤ ε₀`, the clone probability `exp (-ε₀)` in `[0, 1]`. -/
@[expose] noncomputable def expNegI (ε₀ : ℝ) (hε₀ : 0 ≤ ε₀) : I :=
  ⟨Real.exp (-ε₀), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε₀)⟩

/-- Binary randomized-response truth probability `exp ε₀ / (exp ε₀ + 1)` in `[0, 1]`. -/
@[expose] noncomputable def rrBias (ε₀ : ℝ) : I :=
  ⟨Real.exp ε₀ / (Real.exp ε₀ + 1),
    div_nonneg (Real.exp_pos _).le (by linarith [Real.exp_pos ε₀]),
    (div_le_one (by linarith [Real.exp_pos ε₀])).mpr (by linarith)⟩

/-- Subsampling amplification weight `(exp ε₀ - 1) / (exp ε₀ + 1)` in `[0, 1]` for `0 ≤ ε₀`. -/
private noncomputable def rrSubsampleRate (ε₀ : ℝ) (hε₀ : 0 ≤ ε₀) : I :=
  ⟨(Real.exp ε₀ - 1) / (Real.exp ε₀ + 1),
    div_nonneg (sub_nonneg.mpr (Real.one_le_exp hε₀)) (by linarith [Real.exp_pos ε₀]),
    (div_le_one (by linarith [Real.exp_pos ε₀])).mpr (by linarith)⟩

/-- The joint distribution of `(A, C - A)` where `C ∼ Bin(m, p)` and `A ∼ Bin(C, 1 / 2)`
([FeldmanMcMillanTalwar2021, Lemma 3.3]). -/
@[expose] noncomputable def clonePairLaw (m : ℕ) (p : I) : PMF (ℕ × ℕ) :=
  (poissonBinomial (List.replicate m p)).bind fun c =>
    (poissonBinomial (List.replicate c halfI)).map fun a => (a, c - a)

/-- Unmixed clone count distribution `(A + 1, C - A)` for dataset `X₀`
([FeldmanMcMillanTalwar2021, Lemma 3.3, Lemma A.1]). -/
@[expose] noncomputable def cloneP0 (m : ℕ) (p : I) : PMF (ℕ × ℕ) :=
  (clonePairLaw m p).map fun ab => (ab.1 + 1, ab.2)

/-- Unmixed clone count distribution `(A, C - A + 1)` for dataset `X₁`
([FeldmanMcMillanTalwar2021, Lemma 3.3, Lemma A.1]). -/
@[expose] noncomputable def cloneQ0 (m : ℕ) (p : I) : PMF (ℕ × ℕ) :=
  (clonePairLaw m p).map fun ab => (ab.1, ab.2 + 1)

/-- Mixed clone count distribution `(A + Δ, C - A + 1 - Δ)` with `C ∼ Bin(m, exp (-ε₀))`,
`A ∼ Bin(C, 1 / 2)`, and `Δ ∼ Bern(exp ε₀ / (exp ε₀ + 1))`
([FeldmanMcMillanTalwar2021, Theorem 3.2, Lemma 3.5]). -/
@[expose] noncomputable def cloneP (m : ℕ) (ε₀ : ℝ) (hε₀ : 0 ≤ ε₀) : PMF (ℕ × ℕ) :=
  mix (rrBias ε₀) (cloneP0 m (expNegI ε₀ hε₀)) (cloneQ0 m (expNegI ε₀ hε₀))

/-- Mixed clone count distribution `(A + 1 - Δ, C - A + Δ)` for the neighboring dataset
([FeldmanMcMillanTalwar2021, Theorem 3.2, Lemma 3.5]). -/
@[expose] noncomputable def cloneQ (m : ℕ) (ε₀ : ℝ) (hε₀ : 0 ≤ ε₀) : PMF (ℕ × ℕ) :=
  mix (rrBias ε₀) (cloneQ0 m (expNegI ε₀ hε₀)) (cloneP0 m (expNegI ε₀ hε₀))

/-- Closed-form amplified privacy loss of shuffling `n` `ε₀`-LDP randomizers at failure level `δ`:
`log (1 + ((exp ε₀ - 1) / (exp ε₀ + 1)) * (8 √(exp ε₀ log (4 / δ)) / √n + 8 exp ε₀ / n))`
([FeldmanMcMillanTalwar2021, Theorem 3.1 eq. (1), Lemma 3.5 eq. (7)]). -/
@[expose] noncomputable def shuffleEpsilon (n : ℕ) (ε₀ δ : ℝ) : ℝ :=
  Real.log (1 + (Real.exp ε₀ - 1) / (Real.exp ε₀ + 1) *
    (8 * Real.sqrt (Real.exp ε₀ * Real.log (4 / δ)) / Real.sqrt n + 8 * Real.exp ε₀ / n))

/-- For `0 ≤ ε₀`, `shuffleEpsilon n ε₀ δ` is nonnegative. -/
theorem shuffleEpsilon_nonneg (n : ℕ) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (δ : ℝ) :
    0 ≤ shuffleEpsilon n ε₀ δ := by
  refine Real.log_nonneg ?_
  have h1 : 0 ≤ (Real.exp ε₀ - 1) / (Real.exp ε₀ + 1) :=
    div_nonneg (sub_nonneg.mpr (Real.one_le_exp hε₀)) (by linarith [Real.exp_pos ε₀])
  have h2 : 0 ≤ 8 * Real.sqrt (Real.exp ε₀ * Real.log (4 / δ)) / Real.sqrt n +
      8 * Real.exp ε₀ / n := by
    positivity
  linarith [mul_nonneg h1 h2]

/-- At `ε₀ = 0`, `shuffleEpsilon n 0 δ = 0`. -/
@[simp] theorem shuffleEpsilon_zero (n : ℕ) (δ : ℝ) : shuffleEpsilon n 0 δ = 0 := by
  simp [shuffleEpsilon]

/-- For `0 < n` and `0 < δ < 2`, the logarithmic threshold
`ε₀ ≤ log (n / (16 * log (2 / δ)))` of [FeldmanMcMillanTalwar2021, Theorem 3.1] is equivalent to
the division-free inequality `16 * log (2 / δ) ≤ exp (-ε₀) * n`. -/
theorem le_log_div_iff_mul_log_le_exp_neg_mul {n : ℕ} (hn : 0 < n) {ε₀ δ : ℝ}
    (hδ0 : 0 < δ) (hδ2 : δ < 2) :
    ε₀ ≤ Real.log ((n : ℝ) / (16 * Real.log (2 / δ))) ↔
      16 * Real.log (2 / δ) ≤ Real.exp (-ε₀) * n := by
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ2)
  have hden : 0 < 16 * Real.log (2 / δ) := by positivity
  have harg : 0 < (n : ℝ) / (16 * Real.log (2 / δ)) := div_pos (Nat.cast_pos.mpr hn) hden
  rw [Real.le_log_iff_exp_le harg, le_div_iff₀ hden, Real.exp_neg, inv_mul_eq_div,
    le_div_iff₀ (Real.exp_pos ε₀), mul_comm (Real.exp ε₀)]

/-- Swapping coordinates turns `cloneP0` into `cloneQ0`. -/
theorem cloneQ0_eq_map_swap (m : ℕ) (p : I) :
    cloneQ0 m p = (cloneP0 m p).map Prod.swap := by
  simp only [cloneQ0, cloneP0, clonePairLaw, PMF.map_bind, PMF.map_comp, Function.comp_def,
    Prod.swap_prod_mk]
  congr 1
  funext c
  have hσ : σ halfI = halfI := Subtype.ext (by
    simp only [unitInterval.coe_symm_eq, halfI]
    norm_num)
  have hhalf : (poissonBinomial (List.replicate c halfI)).map (fun a => c - a) =
      poissonBinomial (List.replicate c halfI) := by
    simpa only [hσ] using poissonBinomial_replicate_map_sub c halfI
  conv_lhs => rw [← hhalf, PMF.map_comp]
  refine map_congr_on_support _ _ _ fun a ha => ?_
  have hac : a ≤ c := by
    simpa only [List.length_replicate] using
      Cslib.Probability.PMF.mem_support_poissonBinomial_le ha
  simp [Nat.sub_sub_self hac]

/-- Swapping coordinates turns `cloneP` into `cloneQ`. -/
theorem cloneQ_eq_map_swap (m : ℕ) (ε₀ : ℝ) (hε₀ : 0 ≤ ε₀) :
    cloneQ m ε₀ hε₀ = (cloneP m ε₀ hε₀).map Prod.swap := by
  rw [cloneP, cloneQ, mix_map, ← cloneQ0_eq_map_swap]
  congr 1
  rw [cloneQ0_eq_map_swap, PMF.map_comp]
  have hswap : Prod.swap ∘ Prod.swap = (id : ℕ × ℕ → ℕ × ℕ) := by
    funext ⟨a, b⟩
    rfl
  rw [hswap, PMF.map_id]

/-- The mixed clone pair `(cloneP, cloneQ)` decomposes as a `rrSubsampleRate ε₀`-mixture with a
shared midpoint `T = mix halfI cloneP0 cloneQ0` ([FeldmanMcMillanTalwar2021, Lemma 3.5]). -/
private theorem cloneP_eq_mix_midpoint (m : ℕ) (ε₀ : ℝ) (hε₀ : 0 ≤ ε₀) :
    let T := mix halfI (cloneP0 m (expNegI ε₀ hε₀)) (cloneQ0 m (expNegI ε₀ hε₀))
    cloneP m ε₀ hε₀ = mix (rrSubsampleRate ε₀ hε₀) (cloneP0 m (expNegI ε₀ hε₀)) T ∧
      cloneQ m ε₀ hε₀ = mix (rrSubsampleRate ε₀ hε₀) (cloneQ0 m (expNegI ε₀ hε₀)) T := by
  intro T
  have hden : (0 : ℝ) < Real.exp ε₀ + 1 := by linarith [Real.exp_pos ε₀]
  have h1 : (rrSubsampleRate ε₀ hε₀ : ℝ) + (1 - (rrSubsampleRate ε₀ hε₀ : ℝ)) * (halfI : ℝ) =
      (rrBias ε₀ : ℝ) := by
    simp only [rrSubsampleRate, halfI, rrBias]
    field_simp
    ring
  have h2 : (1 - (rrSubsampleRate ε₀ hε₀ : ℝ)) * (1 - (halfI : ℝ)) = 1 - (rrBias ε₀ : ℝ) := by
    simp only [rrSubsampleRate, halfI, rrBias]
    field_simp
    ring
  have hmix (μ ν : PMF (ℕ × ℕ)) :
      mix (rrBias ε₀) μ ν = mix (rrSubsampleRate ε₀ hε₀) μ (mix halfI μ ν) := by
    ext x
    simp only [mix_apply, mul_add, ← mul_assoc, ← add_assoc, ← ENNReal.ofReal_mul (sub_nonneg.mpr
      (rrSubsampleRate ε₀ hε₀).property.2)]
    rw [← add_mul, ← ENNReal.ofReal_add (rrSubsampleRate ε₀ hε₀).property.1
      (mul_nonneg (sub_nonneg.mpr (rrSubsampleRate ε₀ hε₀).property.2) halfI.property.1),
      h1, h2]
  refine ⟨hmix _ _, ?_⟩
  have hTsym : T = mix halfI (cloneQ0 m (expNegI ε₀ hε₀)) (cloneP0 m (expNegI ε₀ hε₀)) := by
    have hhs : unitInterval.symm halfI = halfI := by
      ext
      simp [halfI]
      norm_num
    simpa only [hhs] using mix_symm halfI (cloneP0 m (expNegI ε₀ hε₀)) (cloneQ0 m (expNegI ε₀ hε₀))
  rw [hTsym]
  exact hmix _ _

end CloneDistributions

section LocalDecompositions

variable {S : Type*}

/-- Total mass of the residual weight `c * a - b` when `b ≤ c * a` pointwise and `1 < c`. -/
private theorem tsum_scaledDiff {c : ℝ} (hc : 1 < c) (a b : PMF S)
    (hba : ∀ s, b s ≤ ENNReal.ofReal c * a s) :
    ∑' s, (ENNReal.ofReal c * a s - b s) = ENNReal.ofReal (c - 1) := by
  have hadd : ∑' s, (ENNReal.ofReal c * a s - b s) + 1 = ENNReal.ofReal c := by
    calc ∑' s, (ENNReal.ofReal c * a s - b s) + 1
        = ∑' s, (ENNReal.ofReal c * a s - b s) + ∑' s, b s := by rw [b.tsum_coe]
      _ = ∑' s, ((ENNReal.ofReal c * a s - b s) + b s) := tsum_add.symm
      _ = ∑' s, ENNReal.ofReal c * a s := tsum_congr fun s => tsub_add_cancel_of_le (hba s)
      _ = ENNReal.ofReal c := by rw [ENNReal.tsum_mul_left, a.tsum_coe, mul_one]
  have heq : ENNReal.ofReal (c - 1) + 1 = ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sub_pos.mpr hc).le zero_le_one, sub_add_cancel]
  exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp (hadd.trans heq.symm)

/-- Construct the residual PMF `(c * a - b) / (c - 1)` via `PMF.normalize`. -/
private noncomputable def scaledDiffPMF {c : ℝ} (hc : 1 < c) (a b : PMF S)
    (hba : ∀ s, b s ≤ ENNReal.ofReal c * a s) : PMF S :=
  PMF.normalize (fun s => ENNReal.ofReal c * a s - b s)
    ((tsum_scaledDiff hc a b hba).symm ▸ (ENNReal.ofReal_pos.mpr (sub_pos.mpr hc)).ne')
    ((tsum_scaledDiff hc a b hba).symm ▸ ENNReal.ofReal_ne_top)

/-- **[FeldmanMcMillanTalwar2021, Lemma 3.4]** (binary randomized-response decomposition):
any two `ε₀`-indistinguishable discrete distributions `p₀, p₁` can be written as a post-processing
of binary randomized response with bias `exp ε₀ / (exp ε₀ + 1)`, namely
`p₀ = mix (rrBias ε₀) q₀ q₁` and `p₁ = mix (rrBias ε₀) q₁ q₀` with
`mix halfI q₀ q₁ = mix halfI p₀ p₁`. -/
theorem exists_binaryRR_decomp {ε₀ : ℝ} (p₀ p₁ : PMF S)
    (h01 : ∀ s, p₀ s ≤ ENNReal.ofReal (Real.exp ε₀) * p₁ s)
    (h10 : ∀ s, p₁ s ≤ ENNReal.ofReal (Real.exp ε₀) * p₀ s) :
    ∃ q₀ q₁ : PMF S,
      p₀ = mix (rrBias ε₀) q₀ q₁ ∧
      p₁ = mix (rrBias ε₀) q₁ q₀ ∧
      mix halfI q₀ q₁ = mix halfI p₀ p₁ := by
  have hε₀ : 0 ≤ ε₀ := nonneg_of_apply_le_exp_mul h01
  rcases hε₀.eq_or_lt with rfl | hpos
  · have heq : p₀ = p₁ := eq_of_le fun s => by simpa using h01 s
    subst heq
    exact ⟨p₀, p₀, by simp, by simp, by simp⟩
  have hexp_gt : 1 < Real.exp ε₀ := Real.one_lt_exp_iff.mpr hpos
  have hsub_pos : 0 < Real.exp ε₀ - 1 := sub_pos.mpr hexp_gt
  have hadd_pos : 0 < Real.exp ε₀ + 1 := by linarith
  have h1m : 1 - Real.exp ε₀ / (Real.exp ε₀ + 1) = 1 / (Real.exp ε₀ + 1) := by
    field_simp
    ring
  have hsd (u v : PMF S) (hvu : ∀ s, v s ≤ ENNReal.ofReal (Real.exp ε₀) * u s) (s : S) :
      scaledDiffPMF hexp_gt u v hvu s =
        (ENNReal.ofReal (Real.exp ε₀) * u s - v s) * (ENNReal.ofReal (Real.exp ε₀ - 1))⁻¹ := by
    rw [scaledDiffPMF, PMF.normalize_apply, tsum_scaledDiff hexp_gt u v hvu]
  have hmix (u v : PMF S) (huv : ∀ s, u s ≤ ENNReal.ofReal (Real.exp ε₀) * v s)
      (hvu : ∀ s, v s ≤ ENNReal.ofReal (Real.exp ε₀) * u s) :
      u = mix (rrBias ε₀) (scaledDiffPMF hexp_gt u v hvu) (scaledDiffPMF hexp_gt v u huv) := by
    ext s
    rw [mix_apply, hsd, hsd]
    have h1 := hvu s
    have h2 := huv s
    have hut := u.apply_ne_top s
    have hvt := v.apply_ne_top s
    change u s = ENNReal.ofReal (Real.exp ε₀ / (Real.exp ε₀ + 1)) * _ +
      ENNReal.ofReal (1 - Real.exp ε₀ / (Real.exp ε₀ + 1)) * _
    rw [h1m]
    ennreal_to_real
    field_simp
    ring
  refine ⟨scaledDiffPMF hexp_gt p₀ p₁ h10, scaledDiffPMF hexp_gt p₁ p₀ h01,
    hmix p₀ p₁ h01 h10, hmix p₁ p₀ h10 h01, ?_⟩
  ext s
  rw [mix_apply, mix_apply, hsd, hsd]
  have h1 := h10 s
  have h2 := h01 s
  have hp0t := p₀.apply_ne_top s
  have hp1t := p₁.apply_ne_top s
  change ENNReal.ofReal (1 / 2) * _ + ENNReal.ofReal (1 - 1 / 2) * _ =
    ENNReal.ofReal (1 / 2) * p₀ s + ENNReal.ofReal (1 - 1 / 2) * p₁ s
  ennreal_to_real
  field_simp
  ring

/-- Decompose a distribution `p` dominating `γ * q` pointwise into `mix γ q lo`. -/
private theorem exists_mix_of_mul_le (γ : I) (p q : PMF S)
    (hle : ∀ s, ENNReal.ofReal (γ : ℝ) * q s ≤ p s) :
    ∃ lo : PMF S, p = mix γ q lo := by
  rcases eq_or_lt_of_le γ.property.2 with hγ1 | hγlt
  · have hγ : γ = 1 := Subtype.ext hγ1
    subst hγ
    refine ⟨p, ?_⟩
    rw [mix_one]
    exact (eq_of_le fun s => by simpa using hle s).symm
  have hsub_pos : 0 < 1 - (γ : ℝ) := sub_pos.mpr hγlt
  have hden0 : ENNReal.ofReal (1 - (γ : ℝ)) ≠ 0 := (ENNReal.ofReal_pos.mpr hsub_pos).ne'
  have hsum : ∑' s, (p s - ENNReal.ofReal (γ : ℝ) * q s) = ENNReal.ofReal (1 - (γ : ℝ)) := by
    have hadd : ∑' s, (p s - ENNReal.ofReal (γ : ℝ) * q s) + ENNReal.ofReal (γ : ℝ) = 1 := by
      calc ∑' s, (p s - ENNReal.ofReal (γ : ℝ) * q s) + ENNReal.ofReal (γ : ℝ)
          = ∑' s, (p s - ENNReal.ofReal (γ : ℝ) * q s) +
              ∑' s, ENNReal.ofReal (γ : ℝ) * q s := by
            rw [ENNReal.tsum_mul_left, q.tsum_coe, mul_one]
        _ = ∑' s, ((p s - ENNReal.ofReal (γ : ℝ) * q s) + ENNReal.ofReal (γ : ℝ) * q s) :=
            tsum_add.symm
        _ = ∑' s, p s := tsum_congr fun s => tsub_add_cancel_of_le (hle s)
        _ = 1 := p.tsum_coe
    have heq : ENNReal.ofReal (1 - (γ : ℝ)) + ENNReal.ofReal (γ : ℝ) = 1 := by
      rw [← ENNReal.ofReal_add hsub_pos.le γ.property.1, sub_add_cancel, ENNReal.ofReal_one]
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp (hadd.trans heq.symm)
  refine ⟨PMF.normalize (fun s => p s - ENNReal.ofReal (γ : ℝ) * q s)
    (hsum ▸ hden0) (hsum ▸ ENNReal.ofReal_ne_top), ?_⟩
  ext s
  rw [mix_apply, PMF.normalize_apply, hsum, mul_left_comm,
    ENNReal.mul_inv_cancel hden0 ENNReal.ofReal_ne_top, mul_one, add_tsub_cancel_of_le (hle s)]

/-- **[FeldmanMcMillanTalwar2021, §3, eq. (5)]** (clone-and-leftover decomposition):
if `p₀ s ≤ exp ε₀ * p s` and `p₁ s ≤ exp ε₀ * p s` for all `s` (with `0 ≤ ε₀`), there exists a
leftover distribution `lo : PMF S` such that
`p = mix (expNegI ε₀ hε₀) (mix halfI p₀ p₁) lo`. -/
theorem exists_leftover_decomp {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (p p₀ p₁ : PMF S)
    (h0 : ∀ s, p₀ s ≤ ENNReal.ofReal (Real.exp ε₀) * p s)
    (h1 : ∀ s, p₁ s ≤ ENNReal.ofReal (Real.exp ε₀) * p s) :
    ∃ lo : PMF S, p = mix (expNegI ε₀ hε₀) (mix halfI p₀ p₁) lo := by
  refine exists_mix_of_mul_le (expNegI ε₀ hε₀) p (mix halfI p₀ p₁) fun s => ?_
  have h0' := h0 s
  have h1' := h1 s
  have hpt := p.apply_ne_top s
  have hp0t := p₀.apply_ne_top s
  have hp1t := p₁.apply_ne_top s
  rw [mix_apply]
  change ENNReal.ofReal (Real.exp (-ε₀)) *
      (ENNReal.ofReal (1 / 2) * p₀ s + ENNReal.ofReal (1 - 1 / 2) * p₁ s) ≤ p s
  ennreal_to_real at h0' h1' ⊢
  rw [Real.exp_neg]
  have hexp : 0 < Real.exp ε₀ := Real.exp_pos ε₀
  have havg : ((p₀ s).toReal + (p₁ s).toReal) / 2 ≤ Real.exp ε₀ * (p s).toReal := by linarith
  calc (Real.exp ε₀)⁻¹ * (1 / 2 * (p₀ s).toReal + (1 - 1 / 2) * (p₁ s).toReal)
      = (Real.exp ε₀)⁻¹ * (((p₀ s).toReal + (p₁ s).toReal) / 2) := by ring
    _ ≤ (Real.exp ε₀)⁻¹ * (Real.exp ε₀ * (p s).toReal) := by gcongr
    _ = (p s).toReal := inv_mul_cancel_left₀ hexp.ne' _

end LocalDecompositions

section ShuffleProtocol

variable {D S : Type*}

/-- Auxiliary accumulator for sequentially applying an adaptive local randomizer
`R : List S → D → PMF S` along a list of records, passing the accumulated history (most recent
first) to each step. -/
@[expose] noncomputable def runAdaptiveAux (R : List S → D → PMF S) (hist : List S) :
    List D → PMF (List S)
  | [] => PMF.pure hist
  | a :: as => (R hist a).bind fun z => runAdaptiveAux R (z :: hist) as

/-- Run an adaptive sequence of local randomizers `R : List S → D → PMF S` on an ordered list of
records, starting from the empty transcript `[]`. -/
@[expose] noncomputable def runAdaptive (R : List S → D → PMF S) (xs : List D) : PMF (List S) :=
  runAdaptiveAux R [] xs

/-- **Adaptive shuffle protocol** ([FeldmanMcMillanTalwar2021, Theorem 3.1]): sample a uniform
permutation `π : Equiv.Perm (Fin n)` and sequentially apply `R` to `x (π 0), …, x (π (n - 1))`. -/
@[expose] noncomputable def adaptiveShuffle (R : List S → D → PMF S) {n : ℕ}
    (x : Fin n → D) : PMF (List S) :=
  (uniformOfFintype (Equiv.Perm (Fin n))).bind fun π => runAdaptive R (List.ofFn (x ∘ π))

/-- **Non-adaptive shuffle model** ([FeldmanMcMillanTalwar2021, §2, p. 5]): each user `i : Fin n`
independently applies the local randomizer `R` to `x i`, and a shuffler outputs a uniformly random
permutation of the resulting `n` reports. -/
@[expose] noncomputable def shuffleReports (R : D → PMF S) {n : ℕ} (x : Fin n → D) :
    PMF (List S) :=
  (piFin fun i => R (x i)).bind fun z =>
    (uniformOfFintype (Equiv.Perm (Fin n))).map fun π => List.ofFn fun i => z (π i)

/-- Uniformly shuffle the elements of a finite multiset into a list, lifting
`Cslib.Probability.shuffleList` along `shuffleList_perm`. -/
@[expose] noncomputable def shuffleMultiset : Multiset S → PMF (List S) :=
  Quot.lift shuffleList fun _ _ h => shuffleList_perm h

/-- Applying `shuffleMultiset` to `Multiset.ofList xs` is `shuffleList xs`. -/
@[simp] theorem shuffleMultiset_coe (xs : List S) :
    shuffleMultiset (xs : Multiset S) = shuffleList xs :=
  rfl

/-- For a history-independent randomizer `R`, `runAdaptiveAux (fun _ => R) hist (List.ofFn y)` draws
independent outputs from `R ∘ y` and prepends them in reverse order onto `hist`. -/
private theorem runAdaptiveAux_const (R : D → PMF S) :
    ∀ {n : ℕ} (hist : List S) (y : Fin n → D),
      runAdaptiveAux (fun _ => R) hist (List.ofFn y) =
        (piFin fun i => R (y i)).map fun z => (List.ofFn z).reverse ++ hist
  | 0, hist, _ => by
      simp [runAdaptiveAux, piFin]
  | n + 1, hist, y => by
      rw [List.ofFn_succ, runAdaptiveAux, piFin, PMF.map_bind]
      congr 1
      funext z₀
      rw [runAdaptiveAux_const R (z₀ :: hist) (fun j => y j.succ), PMF.map_comp]
      congr 1
      funext z
      simp [List.ofFn_succ]

/-- **Equivalence of shuffling data before vs. reports after a fixed local randomizer**
([FeldmanMcMillanTalwar2021, §2, p. 5]): `shuffleReports R x = adaptiveShuffle (fun _ => R) x`. -/
theorem shuffleReports_eq_adaptiveShuffle (R : D → PMF S) {n : ℕ} (x : Fin n → D) :
    shuffleReports R x = adaptiveShuffle (fun _ => R) x := by
  simp only [shuffleReports, PMF.map]
  rw [PMF.bind_comm, adaptiveShuffle]
  relabel_uniform (Equiv.mulRight (Fin.revPerm : Equiv.Perm (Fin n))) with π
  simp only [Equiv.coe_mulRight, runAdaptive, runAdaptiveAux_const, List.append_nil]
  have hpi : (piFin fun i => R (x (π i))) = (piFin fun i => R (x i)).map (fun z => z ∘ π) :=
    (piFin_map_comp_perm (fun i => R (x i)) π).symm
  have hpi2 : (piFin fun i => R ((x ∘ ⇑(π * (Fin.revPerm : Equiv.Perm (Fin n)))) i)) =
      (piFin fun i => R (x (π i))).map (fun z => z ∘ Fin.revPerm) :=
    (piFin_map_comp_perm (fun i => R (x (π i))) Fin.revPerm).symm
  rw [hpi2, hpi, PMF.map_comp, PMF.map_comp]
  simp only [Function.comp_apply]
  change (piFin fun i => R (x i)).map (fun z => List.ofFn fun i => z (π i)) = _
  congr 1
  funext z
  simp only [Function.comp_apply]
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  simp only [List.length_ofFn] at hi₁
  simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn, Function.comp_apply,
    Fin.revPerm_apply]
  congr 2
  ext
  simp [Fin.rev]
  omega

/-- Taking the multiset of reports output by `shuffleReports R x` yields the multiset of the `n`
independent local reports. -/
theorem shuffleReports_map_multiset (R : D → PMF S) {n : ℕ} (x : Fin n → D) :
    (shuffleReports R x).map Multiset.ofList =
      (piFin fun i => R (x i)).map fun z => (List.ofFn z : Multiset S) := by
  rw [shuffleReports, PMF.map_bind]
  change (piFin fun i => R (x i)).bind _ = (piFin fun i => R (x i)).bind _
  congr 1
  funext z
  rw [PMF.map_comp]
  have hconst : (Multiset.ofList ∘ fun π : Equiv.Perm (Fin n) => List.ofFn fun i => z (π i)) =
      Function.const _ (List.ofFn z : Multiset S) := by
    funext π
    exact Multiset.coe_eq_coe.mpr (π.ofFn_comp_perm z)
  rw [hconst, PMF.map_const]
  rfl

/-- Uniformly shuffling the anonymized multiset of independent reports recovers `shuffleReports`. -/
theorem shuffleMultiset_bind_eq_shuffleReports (R : D → PMF S) {n : ℕ} (x : Fin n → D) :
    ((piFin fun i => R (x i)).map fun z => (List.ofFn z : Multiset S)).bind shuffleMultiset =
      shuffleReports R x := by
  rw [PMF.bind_map, shuffleReports]
  congr 1
  funext z
  simp only [Function.comp_apply, shuffleMultiset_coe, shuffleList]
  let e : Equiv.Perm (Fin (List.ofFn z).length) ≃ Equiv.Perm (Fin n) :=
    Equiv.permCongr (finCongr (List.length_ofFn (f := z)))
  relabel_uniform e with π
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  simp only [Cslib.Probability.permuteList, List.getElem_ofFn, Fin.getElem_fin,
    Equiv.permCongr_apply, e, finCongr_apply, finCongr_symm]
  exact congrArg z (Fin.ext (congrArg (fun k => (π k).val) (Fin.ext rfl)))

end ShuffleProtocol

section CloneReduction

variable {D S : Type*}

/-- Clone-tag distribution on `Fin 3`: `0` with probability `p / 2`, `1` with probability `p / 2`,
and `2` (leftover) with probability `1 - p` ([FeldmanMcMillanTalwar2021, proof of Lemma 3.3]). -/
private noncomputable def tagLaw (p : I) : PMF (Fin 3) :=
  mix p (mix halfI (PMF.pure 0) (PMF.pure 1)) (PMF.pure 2)

/-- Count of `0`s and `1`s in a `Fin 3`-valued vector. -/
private def tagCounts {k : ℕ} (v : Fin k → Fin 3) : ℕ × ℕ :=
  ((Finset.univ.filter fun i => v i = 0).card, (Finset.univ.filter fun i => v i = 1).card)

/-- Canonical `Fin 3`-valued vector of length `k` with `ab.1` zeros followed by `ab.2` ones and the
remaining entries equal to `2`. -/
private def canonTagVec (k : ℕ) (ab : ℕ × ℕ) : Fin k → Fin 3 :=
  fun i => if i.val < ab.1 then 0 else if i.val < ab.1 + ab.2 then 1 else 2

/-- For `a + b ≤ k`, `canonTagVec k (a, b)` has exactly `a` zeros and `b` ones. -/
private theorem tagCounts_canonTagVec {k a b : ℕ} (hab : a + b ≤ k) :
    tagCounts (canonTagVec k (a, b)) = (a, b) := by
  have hcard (lo hi : ℕ) (hhi : hi ≤ k) :
      (Finset.univ.filter fun i : Fin k => lo ≤ i.val ∧ i.val < hi).card = hi - lo := by
    rw [← Nat.card_Ico lo hi]
    exact Finset.card_bij (fun i _ => i.val)
      (fun i h => Finset.mem_Ico.mpr (Finset.mem_filter.mp h).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun j hj => ⟨⟨j, lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hhi⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hj⟩, rfl⟩)
  refine Prod.ext ?_ ?_
  · have hf : (Finset.univ.filter fun i : Fin k => canonTagVec k (a, b) i = 0) =
        Finset.univ.filter fun i : Fin k => 0 ≤ i.val ∧ i.val < a := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, canonTagVec]
      split_ifs <;> simp_all [show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide]
    dsimp only [tagCounts]
    rw [hf, hcard 0 a (by omega)]
    simp
  · have hf : (Finset.univ.filter fun i : Fin k => canonTagVec k (a, b) i = 1) =
        Finset.univ.filter fun i : Fin k => a ≤ i.val ∧ i.val < a + b := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, canonTagVec]
      split_ifs <;> simp_all [show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide]
    dsimp only [tagCounts]
    rw [hf, hcard a (a + b) hab, Nat.add_sub_cancel_left]

/-- Two `Fin 3`-valued vectors with equal counts of `0`s and `1`s differ by a permutation. -/
private theorem exists_perm_of_tagCounts_eq {k : ℕ} {v w : Fin k → Fin 3}
    (h : tagCounts v = tagCounts w) :
    ∃ τ : Equiv.Perm (Fin k), w ∘ τ = v := by
  have htot (u : Fin k → Fin 3) :
      (Finset.univ.filter fun i => u i = 0).card +
        (Finset.univ.filter fun i => u i = 1).card +
        (Finset.univ.filter fun i => u i = 2).card = k := by
    have hs := Finset.card_eq_sum_card_fiberwise (f := u) (s := Finset.univ)
      (t := (Finset.univ : Finset (Fin 3))) (fun _ _ => Finset.mem_univ _)
    simpa [Fin.sum_univ_three, add_assoc] using hs.symm
  have h0 : (Finset.univ.filter fun i => v i = 0).card =
      (Finset.univ.filter fun i => w i = 0).card := congrArg Prod.fst h
  have h1 : (Finset.univ.filter fun i => v i = 1).card =
      (Finset.univ.filter fun i => w i = 1).card := congrArg Prod.snd h
  have hcard (t : Fin 3) : Fintype.card {i : Fin k // v i = t} =
      Fintype.card {i : Fin k // w i = t} := by
    simp only [Fintype.card_subtype]
    fin_cases t
    · exact h0
    · exact h1
    · change (Finset.univ.filter fun i => v i = 2).card =
        (Finset.univ.filter fun i => w i = 2).card
      linarith [htot v, htot w]
  let e (t : Fin 3) : {i : Fin k // v i = t} ≃ {i : Fin k // w i = t} :=
    Fintype.equivOfCardEq (hcard t)
  refine ⟨(Equiv.sigmaFiberEquiv v).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv w)), funext fun i => ?_⟩
  exact (e (v i) ⟨i, rfl⟩).property

/-- The tag counts of `m` i.i.d. draws from `tagLaw p` follow `clonePairLaw m p`. -/
private theorem iid_tagLaw_map_tagCounts (m : ℕ) (p : I) :
    (iid (tagLaw p) m).map tagCounts = clonePairLaw m p := by
  induction m with
  | zero => simp [iid, tagCounts, clonePairLaw]
  | succ m ih =>
      simp only [iid, Cslib.Probability.PMF.monad_bind_eq_bind, PMF.map_bind, PMF.map_comp,
        Function.comp_def]
      have hmap_cons (t : Fin 3) :
          ((iid (tagLaw p) m).map fun u => tagCounts (Fin.cons (α := fun _ => Fin 3) t u)) =
          (clonePairLaw m p).map fun ab =>
            (if t = 0 then ab.1 + 1 else ab.1, if t = 1 then ab.2 + 1 else ab.2) := by
        rw [← ih, PMF.map_comp]
        congr 1
        funext u
        refine Prod.ext ?_ ?_ <;>
          simp only [Function.comp_apply, tagCounts, Fin.card_filter_univ_succ, Fin.cons_zero,
            Fin.cons_succ]
      simp_rw [hmap_cons]
      conv_rhs => rw [clonePairLaw, List.replicate_succ, poissonBinomial_cons, PMF.bind_bind]
      rw [tagLaw, mix_bind, mix_bind, mix, mix]
      congr 1
      funext isClone
      cases isClone with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, PMF.bind_map,
            Function.comp_def, clonePairLaw, PMF.map_bind, PMF.map_comp]
          have h20 : (2 : Fin 3) ≠ 0 := by decide
          have h21 : (2 : Fin 3) ≠ 1 := by decide
          simp only [h20, h21, ↓reduceIte]
      | true =>
          simp only [↓reduceIte, PMF.bind_map, Function.comp_def, clonePairLaw, PMF.map_bind,
            PMF.map_comp]
          conv_rhs =>
            arg 2
            ext c
            rw [List.replicate_succ, poissonBinomial_cons, PMF.map_bind]
          pmf_swap with isZero
          cases isZero with
          | true =>
              simp only [↓reduceIte, PMF.pure_bind, PMF.map_comp, Function.comp_def]
              congr 1
              funext c
              refine map_congr_on_support _ _ _ fun a _ => by simp [Nat.succ_sub_succ_eq_sub]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, PMF.map_comp,
                Function.comp_def]
              congr 1
              funext c
              refine map_congr_on_support _ _ _ fun a ha => ?_
              have hac : a ≤ c := by
                simpa only [List.length_replicate] using
                  Cslib.Probability.PMF.mem_support_poissonBinomial_le ha
              simp [Nat.succ_sub hac]

/-- Run an adaptive protocol indexed by position `k : Fin (m + 1)` using `R0` / `R1` at user `0`
and `Rrest hist j` at user `j.succ`. -/
private noncomputable def runIndexed {m : ℕ} (R0 R1 : List S → PMF S)
    (Rrest : List S → Fin m → PMF S) (b : Bool) (π : Equiv.Perm (Fin (m + 1))) (hist : List S) :
    List (Fin (m + 1)) → PMF (List S)
  | [] => PMF.pure hist
  | k :: ks =>
      let step : PMF S :=
        Fin.cases (motive := fun _ => PMF S) (if b then R0 hist else R1 hist)
          (fun j => Rrest hist j) (π k)
      step.bind fun z => runIndexed R0 R1 Rrest b π (z :: hist) ks

/-- `runAdaptiveAux` along `List.ofFn (x ∘ π)` coincides with `runIndexed` along
`List.finRange (m + 1)` for `x = Fin.cons (if b then a₀ else a₁) rest`. -/
private theorem runAdaptiveAux_eq_runIndexed {m : ℕ} (R : List S → D → PMF S)
    (a₀ a₁ : D) (rest : Fin m → D) (b : Bool) (π : Equiv.Perm (Fin (m + 1))) (hist : List S) :
    ∀ ks : List (Fin (m + 1)),
      runAdaptiveAux R hist
          (ks.map (fun k => Fin.cons (α := fun _ => D) (if b then a₀ else a₁) rest (π k))) =
        runIndexed (fun h => R h a₀) (fun h => R h a₁) (fun h j => R h (rest j)) b π hist ks
  | [] => rfl
  | k :: ks => by
      simp only [List.map_cons, runAdaptiveAux, runIndexed]
      have hstep : R hist (Fin.cons (α := fun _ => D) (if b then a₀ else a₁) rest (π k)) =
          Fin.cases (motive := fun _ => PMF S) (if b then R hist a₀ else R hist a₁)
            (fun j => R hist (rest j)) (π k) := by
        cases π k using Fin.cases with
        | zero =>
            cases b <;> simp
        | succ j =>
            simp
      rw [hstep]
      congr 1
      funext z
      exact runAdaptiveAux_eq_runIndexed R a₀ a₁ rest b π (z :: hist) ks

/-- Linearity of `runIndexed` in the first user's binary-mixture randomizer when `ks` has no
duplicate steps (so user `0` is visited at most once). -/
private theorem runIndexed_mix_first {m : ℕ} (γ : I) (Q0 Q1 : List S → PMF S)
    (Rrest : List S → Fin m → PMF S) (π : Equiv.Perm (Fin (m + 1))) :
    ∀ (ks : List (Fin (m + 1))), ks.Nodup → ∀ (hist : List S),
      runIndexed (fun h => mix γ (Q0 h) (Q1 h)) (fun h => mix γ (Q1 h) (Q0 h)) Rrest true π hist
          ks =
        mix γ (runIndexed Q0 Q1 Rrest true π hist ks) (runIndexed Q0 Q1 Rrest false π hist ks)
  | [], _, hist => by simp [runIndexed]
  | k :: ks, hnd, hist => by
      obtain ⟨hk_notMem, hks_nd⟩ := List.nodup_cons.mp hnd
      cases hπk : π k using Fin.cases with
      | zero =>
          simp only [runIndexed, hπk, Fin.cases_zero, ↓reduceIte, Bool.false_eq_true, mix_bind]
          have h0 : ∀ k' ∈ ks, π k' ≠ 0 := fun k' hk' heq =>
            hk_notMem ((π.injective (heq.trans hπk.symm)) ▸ hk')
          have hne (A0 A1 : List S → PMF S) (b₁ b₂ : Bool) (h : List S) :
              runIndexed A0 A1 Rrest b₁ π h ks = runIndexed Q0 Q1 Rrest b₂ π h ks := by
            clear hπk hk_notMem hnd hks_nd
            induction ks generalizing h with
            | nil => rfl
            | cons k' ks' ih =>
                simp only [runIndexed]
                cases hπk' : π k' using Fin.cases with
                | zero => exact absurd hπk' (h0 k' List.mem_cons_self)
                | succ j =>
                    simp only [Fin.cases_succ]
                    exact congrArg _ (funext fun z =>
                      ih (fun k'' hk'' => h0 k'' (List.mem_cons_of_mem k' hk'')) (z :: h))
          congr 1 <;>
            exact congrArg _ (funext fun z => hne _ _ _ _ (z :: hist))
      | succ j =>
          simp only [runIndexed, hπk, Fin.cases_succ]
          simp_rw [runIndexed_mix_first γ Q0 Q1 Rrest π ks hks_nd]
          exact bind_mix (Rrest hist j) γ _ _

/-- Run an adaptive protocol driven by a `Fin 3` tag vector `v` and an `Option (Fin m)` index
assignment `idx` for leftover entries (`v k = 2`), walking along a list of step positions `ks`. -/
private noncomputable def runWithIdx {m : ℕ} (R0 R1 : List S → PMF S)
    (LO : List S → Fin m → PMF S) (idx : Fin (m + 1) → Option (Fin m))
    (v : Fin (m + 1) → Fin 3) (hist : List S) : List (Fin (m + 1)) → PMF (List S)
  | [] => PMF.pure hist
  | k :: ks =>
      let step :=
        if v k = 0 then R0 hist
        else if v k = 1 then R1 hist
        else match idx k with
          | some j => LO hist j
          | none => R0 hist
      step.bind fun z => runWithIdx R0 R1 LO idx v (z :: hist) ks

/-- `runWithIdx` depends on `idx` only at positions `k ∈ ks` with `v k = 2`. -/
private theorem runWithIdx_congr_idx {m : ℕ} (R0 R1 : List S → PMF S)
    (LO : List S → Fin m → PMF S) {idx₁ idx₂ : Fin (m + 1) → Option (Fin m)}
    {v : Fin (m + 1) → Fin 3} (hist : List S) :
    ∀ ks : List (Fin (m + 1)), (∀ k ∈ ks, v k = 2 → idx₁ k = idx₂ k) →
      runWithIdx R0 R1 LO idx₁ v hist ks = runWithIdx R0 R1 LO idx₂ v hist ks
  | [], _ => rfl
  | k :: ks, h => by
      simp only [runWithIdx]
      have hk : (if v k = 0 then R0 hist else if v k = 1 then R1 hist else
            match idx₁ k with | some j => LO hist j | none => R0 hist) =
          (if v k = 0 then R0 hist else if v k = 1 then R1 hist else
            match idx₂ k with | some j => LO hist j | none => R0 hist) := by
        by_cases h0 : v k = 0
        · simp [h0]
        · by_cases h1 : v k = 1
          · simp [h1]
          · have h2 : v k = 2 := by
              have hlt := (v k).isLt
              ext
              have h0' : (v k).val ≠ 0 := fun hv => h0 (Fin.ext hv)
              have h1' : (v k).val ≠ 1 := fun hv => h1 (Fin.ext hv)
              omega
            simp [h0, h1, h k List.mem_cons_self h2]
      rw [hk]
      congr 1
      funext z
      exact runWithIdx_congr_idx R0 R1 LO (z :: hist) ks fun k' hk' =>
        h k' (List.mem_cons_of_mem k hk')

/-- `runWithIdx` depends on `v` only at positions `k ∈ ks`. -/
private theorem runWithIdx_congr_v {m : ℕ} (R0 R1 : List S → PMF S)
    (LO : List S → Fin m → PMF S) (idx : Fin (m + 1) → Option (Fin m))
    {v₁ v₂ : Fin (m + 1) → Fin 3} (hist : List S) :
    ∀ ks : List (Fin (m + 1)), (∀ k ∈ ks, v₁ k = v₂ k) →
      runWithIdx R0 R1 LO idx v₁ hist ks = runWithIdx R0 R1 LO idx v₂ hist ks
  | [], _ => rfl
  | k :: ks, h => by
      simp only [runWithIdx, h k List.mem_cons_self]
      congr 1
      funext z
      exact runWithIdx_congr_v R0 R1 LO idx (z :: hist) ks fun k' hk' =>
        h k' (List.mem_cons_of_mem k hk')

/-- Index map extracted from a permutation `π : Equiv.Perm (Fin (m + 1))`: `none` at `π k = 0` and
`some j` at `π k = j.succ`. -/
private def permIdx {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (k : Fin (m + 1)) : Option (Fin m) :=
  Fin.cases none some (π k)

/-- Canonical `Option (Fin m)` index assignment for the positions where `v k = 2`. -/
private def canonIdx {m : ℕ} (v : Fin (m + 1) → Fin 3) (k : Fin (m + 1)) : Option (Fin m) :=
  let s := Finset.univ.filter fun i : Fin (m + 1) => v i = 2
  if h : s.card ≤ m then
    if hk : k ∈ s then
      some (Fin.castLE h ((s.orderIsoOfFin rfl).symm ⟨k, hk⟩))
    else none
  else none

/-- Extending a permutation `ρ : Equiv.Perm (Fin m)` to `Equiv.Perm (Fin (m + 1))` by fixing `0`. -/
private def extendPermZero {m : ℕ} (ρ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
  { toFun := Fin.cases 0 (fun j => (ρ j).succ)
    invFun := Fin.cases 0 (fun j => (ρ.symm j).succ)
    left_inv := fun i => by cases i using Fin.cases <;> simp
    right_inv := fun i => by cases i using Fin.cases <;> simp }

/-- Step 1 of Lemma 3.3: averaging `runWithIdx` over independent clone tags `u ∼ (tagLaw p)^m`
recovers `runIndexed` with each non-differing user `j` using
`mix p (mix halfI (R0 hist) (R1 hist)) (LO hist j)`. -/
private theorem bind_pi_tagLaw_runWithIdx {m : ℕ} (R0 R1 : List S → PMF S)
    (LO : List S → Fin m → PMF S) (p : I) (b : Bool) (π : Equiv.Perm (Fin (m + 1))) :
    ∀ (ks : List (Fin (m + 1))), ks.Nodup → ∀ (hist : List S),
      (pi fun _ : Fin m => tagLaw p).bind (fun u =>
        runWithIdx R0 R1 LO (permIdx π) ((Fin.cons (if b then (0 : Fin 3) else 1) u) ∘ π) hist ks) =
      runIndexed R0 R1 (fun h j => mix p (mix halfI (R0 h) (R1 h)) (LO h j)) b π hist ks
  | [], _, hist => by simp [runWithIdx, runIndexed, PMF.bind_const]
  | k :: ks, hnd, hist => by
      obtain ⟨hk_notMem, hks_nd⟩ := List.nodup_cons.mp hnd
      cases hπk : π k using Fin.cases with
      | zero =>
          simp only [runWithIdx, runIndexed, Function.comp_apply, hπk, Fin.cons_zero,
            Fin.cases_zero]
          have hstep : (if (if b then (0 : Fin 3) else 1) = 0 then R0 hist
              else if (if b then (0 : Fin 3) else 1) = 1 then R1 hist
              else match permIdx π k with | some j => LO hist j | none => R0 hist) =
              if b then R0 hist else R1 hist := by cases b <;> simp
          simp only [hstep]
          pmf_swap with z
          exact bind_pi_tagLaw_runWithIdx R0 R1 LO p b π ks hks_nd (z :: hist)
      | succ j =>
          conv_lhs => rw [← pi_bind_update (fun _ : Fin m => tagLaw p) j, PMF.bind_bind]
          have hinner (t : Fin 3) :
              (pi (Function.update (fun _ : Fin m => tagLaw p) j (PMF.pure t))).bind (fun u =>
                runWithIdx R0 R1 LO (permIdx π)
                  ((Fin.cons (if b then (0 : Fin 3) else 1) u) ∘ π) hist (k :: ks)) =
              (if t = 0 then R0 hist else if t = 1 then R1 hist else LO hist j).bind fun z =>
                (pi fun _ : Fin m => tagLaw p).bind fun u =>
                  runWithIdx R0 R1 LO (permIdx π)
                    ((Fin.cons (if b then (0 : Fin 3) else 1) u) ∘ π) (z :: hist) ks := by
            rw [pi_update_pure, PMF.bind_map]
            have hupd : ∀ (u : Fin m → Fin 3) (z : S),
                runWithIdx R0 R1 LO (permIdx π)
                  ((Fin.cons (if b then (0 : Fin 3) else 1) (Function.update u j t)) ∘ π)
                  (z :: hist) ks =
                runWithIdx R0 R1 LO (permIdx π)
                  ((Fin.cons (if b then (0 : Fin 3) else 1) u) ∘ π) (z :: hist) ks := fun u z =>
              runWithIdx_congr_v R0 R1 LO (permIdx π) (z :: hist) ks fun k' hk' => by
                have hπne : π k' ≠ j.succ := hπk ▸ π.injective.ne fun h => hk_notMem (h ▸ hk')
                cases hπk' : π k' using Fin.cases with
                | zero => simp only [Function.comp_apply, hπk', Fin.cons_zero]
                | succ j' =>
                    have hj' : j' ≠ j := fun h => hπne (hπk'.trans (congrArg Fin.succ h))
                    simp only [Function.comp_apply, hπk', Fin.cons_succ, Function.update_of_ne hj']
            simp only [Function.comp_def, runWithIdx, hπk, Fin.cons_succ, Function.update_self,
              permIdx, Fin.cases_succ]
            pmf_swap with z u
            exact hupd u z
          simp_rw [hinner]
          rw [← PMF.bind_bind]
          have htag : (tagLaw p).bind (fun t =>
              if t = 0 then R0 hist else if t = 1 then R1 hist else LO hist j) =
              mix p (mix halfI (R0 hist) (R1 hist)) (LO hist j) := by simp [tagLaw, mix_bind]
          rw [htag]
          simp only [runIndexed, hπk, Fin.cases_succ]
          exact congrArg _ (funext fun z =>
            bind_pi_tagLaw_runWithIdx R0 R1 LO p b π ks hks_nd (z :: hist))

/-- Step 2 of Lemma 3.3: averaging `runWithIdx` over a uniform leftover permutation `ρ` depends
only on the shuffled tag vector `v` and not on `π`. -/
private theorem bind_uniform_runWithIdx_eq_canon {m : ℕ} (R0 R1 : List S → PMF S)
    (LO : List S → Fin m → PMF S) (b : Bool) (π : Equiv.Perm (Fin (m + 1))) (u : Fin m → Fin 3) :
    let v := (Fin.cons (if b then (0 : Fin 3) else 1) u) ∘ π
    (uniformOfFintype (Equiv.Perm (Fin m))).bind (fun ρ =>
      runWithIdx R0 R1 LO (Option.map ρ ∘ permIdx π) v [] (List.finRange (m + 1))) =
    (uniformOfFintype (Equiv.Perm (Fin m))).bind (fun ρ =>
      runWithIdx R0 R1 LO (Option.map ρ ∘ canonIdx v) v [] (List.finRange (m + 1))) := by
  intro v
  set s := Finset.univ.filter fun k : Fin (m + 1) => v k = 2
  have hne0 : ∀ k ∈ s, π k ≠ 0 := fun k hk h0 => by
    have hv2 : v k = 2 := (Finset.mem_filter.mp hk).2
    have hbv : v k = if b then 0 else 1 := by simp [v, h0]
    cases b <;> simp_all
  let gπ : s → Fin m := fun x => (π x.val).pred (hne0 x.val x.property)
  have hgπ_inj : Function.Injective gπ := fun x₁ x₂ heq => Subtype.ext <| π.injective <| by
    dsimp only [gπ] at heq
    rw [← Fin.succ_pred (π x₁.val) (hne0 x₁.val x₁.property),
      ← Fin.succ_pred (π x₂.val) (hne0 x₂.val x₂.property), heq]
  have hcard : s.card ≤ m := by
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective gπ hgπ_inj
  let gc : s → Fin m := fun x => Fin.castLE hcard ((s.orderIsoOfFin rfl).symm x)
  have hgc_inj : Function.Injective gc := fun _ _ heq =>
    ((s.orderIsoOfFin rfl).symm).injective (Fin.castLE_injective hcard heq)
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair gπ gc hgπ_inj hgc_inj
  relabel_uniform ← (Equiv.mulRight τ) with ρ
  refine runWithIdx_congr_idx R0 R1 LO [] (List.finRange (m + 1)) fun k _ hk2 => ?_
  have hks : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk2⟩
  have hperm : permIdx π k = some (gπ ⟨k, hks⟩) := by
    obtain ⟨j, hj⟩ : ∃ j : Fin m, π k = j.succ :=
      ⟨(π k).pred (hne0 k hks), (Fin.succ_pred _ _).symm⟩
    simp [permIdx, gπ, hj]
  have hcan : canonIdx v k = some (gc ⟨k, hks⟩) := by
    simp only [gc, canonIdx, s, dite_eq_left hcard, dite_eq_left hks]
  simp only [Function.comp_apply, Equiv.coe_mulRight, hperm, hcan, Option.map_some,
    Equiv.Perm.mul_apply, hτ ⟨k, hks⟩]

/-- Internal post-processing reduction for `runIndexed` (the engine behind Lemma 3.3 and
Theorem 3.2). -/
private theorem exists_postprocessing_runIndexed_of_cloneDecomp {m : ℕ} (p : I)
    (R0 R1 : List S → PMF S) (LO : List S → Fin m → PMF S) :
    ∃ Φ : ℕ × ℕ → PMF (List S),
      ((uniformOfFintype (Equiv.Perm (Fin (m + 1)))).bind fun π =>
        runIndexed R0 R1 (fun h j => mix p (mix halfI (R0 h) (R1 h)) (LO h j))
          true π [] (List.finRange (m + 1))) = (cloneP0 m p).bind Φ ∧
      ((uniformOfFintype (Equiv.Perm (Fin (m + 1)))).bind fun π =>
        runIndexed R0 R1 (fun h j => mix p (mix halfI (R0 h) (R1 h)) (LO h j))
          false π [] (List.finRange (m + 1))) = (cloneQ0 m p).bind Φ := by
  let postVec : (Fin (m + 1) → Fin 3) → PMF (List S) := fun v =>
    (uniformOfFintype (Equiv.Perm (Fin m))).bind fun ρ =>
      runWithIdx R0 R1 LO (Option.map ρ ∘ canonIdx v) v [] (List.finRange (m + 1))
  let Φ : ℕ × ℕ → PMF (List S) := fun ab =>
    ((uniformOfFintype (Equiv.Perm (Fin (m + 1)))).map fun (π : Equiv.Perm (Fin (m + 1))) =>
      canonTagVec (m + 1) ab ∘ ⇑π).bind postVec
  have hrun (b : Bool) :
      ((uniformOfFintype (Equiv.Perm (Fin (m + 1)))).bind fun π =>
        runIndexed R0 R1 (fun h j => mix p (mix halfI (R0 h) (R1 h)) (LO h j))
          b π [] (List.finRange (m + 1))) =
      ((iid (tagLaw p) m).map fun u => tagCounts (Fin.cons (if b then (0 : Fin 3) else 1) u)).bind
        Φ := by
    have hstep1 :
        ((uniformOfFintype (Equiv.Perm (Fin (m + 1)))).bind fun π =>
          runIndexed R0 R1 (fun h j => mix p (mix halfI (R0 h) (R1 h)) (LO h j))
            b π [] (List.finRange (m + 1))) =
        (uniformOfFintype (Equiv.Perm (Fin m))).bind fun ρ =>
          (uniformOfFintype (Equiv.Perm (Fin (m + 1)))).bind fun π =>
            (pi fun _ : Fin m => tagLaw p).bind fun u =>
              runWithIdx R0 R1 LO (Option.map ρ ∘ permIdx π)
                ((Fin.cons (if b then (0 : Fin 3) else 1) u) ∘ π) [] (List.finRange (m + 1)) := by
      drop_uniform ← with ρ
      relabel_uniform ← (Equiv.mulLeft (extendPermZero ρ)) with π
      simp only [Equiv.coe_mulLeft]
      rw [← bind_pi_tagLaw_runWithIdx R0 R1 LO p b (extendPermZero ρ * π)
        (List.finRange (m + 1)) (List.nodup_finRange _)]
      have hpi_perm : (pi fun _ : Fin m => tagLaw p).map (fun u => u ∘ ρ.symm) =
          pi fun _ : Fin m => tagLaw p := by
        rw [← piFin_eq_pi, piFin_map_comp_perm]
        rfl
      conv_lhs => rw [← hpi_perm, PMF.bind_map]
      refine congrArg _ (funext fun u => ?_)
      have hvec : (Fin.cons (if b then (0 : Fin 3) else 1) (u ∘ ρ.symm)) ∘
          ⇑(extendPermZero ρ * π) = (Fin.cons (if b then (0 : Fin 3) else 1) u) ∘ π :=
        funext fun k => by
          simp only [Function.comp_apply, Equiv.Perm.mul_apply, extendPermZero, Equiv.coe_fn_mk]
          cases π k using Fin.cases <;> simp
      have hidx : permIdx (extendPermZero ρ * π) = Option.map ρ ∘ permIdx π :=
        funext fun k => by
          simp only [permIdx, Function.comp_apply, Equiv.Perm.mul_apply, extendPermZero,
            Equiv.coe_fn_mk]
          cases π k using Fin.cases <;> simp
      simp only [Function.comp_apply, hvec, hidx]
    rw [hstep1, show ((uniformOfFintype (Equiv.Perm (Fin m))).bind fun ρ =>
          (uniformOfFintype (Equiv.Perm (Fin (m + 1)))).bind fun π =>
            (pi fun _ : Fin m => tagLaw p).bind fun u =>
              runWithIdx R0 R1 LO (Option.map ρ ∘ permIdx π)
                ((Fin.cons (if b then (0 : Fin 3) else 1) u) ∘ π) [] (List.finRange (m + 1))) =
        (pi fun _ : Fin m => tagLaw p).bind fun u =>
          (uniformOfFintype (Equiv.Perm (Fin (m + 1)))).bind fun π =>
            postVec ((Fin.cons (if b then (0 : Fin 3) else 1) u) ∘ π) by
      pmf_swap with u π
      exact bind_uniform_runWithIdx_eq_canon R0 R1 LO b π u]
    rw [← piFin_eq_pi, piFin_const, PMF.bind_map]
    refine congrArg _ (funext fun u => ?_)
    simp only [Φ, Function.comp_apply, PMF.bind_map]
    set v : Fin (m + 1) → Fin 3 := Fin.cons (if b then (0 : Fin 3) else 1) u
    have hsum : (tagCounts v).1 + (tagCounts v).2 ≤ m + 1 := by
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin (m + 1) => v i = 0)
          (Finset.univ.filter fun i : Fin (m + 1) => v i = 1) :=
        Finset.disjoint_filter.mpr fun _ _ h0 h1 => by simp [h0] at h1
      simpa [tagCounts, ← Finset.card_union_of_disjoint hdisj] using
        Finset.card_le_univ ((Finset.univ.filter fun i => v i = 0) ∪
          (Finset.univ.filter fun i => v i = 1))
    obtain ⟨τ, hτ⟩ := exists_perm_of_tagCounts_eq (tagCounts_canonTagVec hsum).symm
    relabel_uniform ← (Equiv.mulLeft τ.symm) with π
    exact congrArg postVec (funext fun k => by
      simpa [Equiv.Perm.mul_apply] using (congrFun hτ (τ.symm (π k))).symm)
  refine ⟨Φ, ?_, ?_⟩
  · rw [hrun true, cloneP0, ← iid_tagLaw_map_tagCounts, PMF.map_comp]
    congr 2
    funext u
    simp [tagCounts, Fin.card_filter_univ_succ, show (0 : Fin 3) ≠ 1 by decide, add_comm]
  · rw [hrun false, cloneQ0, ← iid_tagLaw_map_tagCounts, PMF.map_comp]
    congr 2
    funext u
    simp [tagCounts, Fin.card_filter_univ_succ, show (1 : Fin 3) ≠ 0 by decide, add_comm]

/-- **[FeldmanMcMillanTalwar2021, Lemma 3.3]** (abstract clone reduction):
if for every history `hist` and every non-differing user `j : Fin m`, `R hist (rest j)` decomposes
as `mix p (mix halfI (R hist a₀) (R hist a₁)) lo`, then there exists a randomized post-processing
kernel `Φ : ℕ × ℕ → PMF (List S)` such that `adaptiveShuffle R (Fin.cons a₀ rest) =
(cloneP0 m p).bind Φ` and `adaptiveShuffle R (Fin.cons a₁ rest) = (cloneQ0 m p).bind Φ`. -/
theorem exists_postprocessing_adaptiveShuffle_of_cloneDecomp {m : ℕ} (p : I)
    (R : List S → D → PMF S) (a₀ a₁ : D) (rest : Fin m → D)
    (hdecomp : ∀ (hist : List S) (j : Fin m),
      ∃ lo : PMF S, R hist (rest j) = mix p (mix halfI (R hist a₀) (R hist a₁)) lo) :
    ∃ Φ : ℕ × ℕ → PMF (List S),
      adaptiveShuffle R (Fin.cons a₀ rest) = (cloneP0 m p).bind Φ ∧
      adaptiveShuffle R (Fin.cons a₁ rest) = (cloneQ0 m p).bind Φ := by
  choose LO hLO using hdecomp
  obtain ⟨Φ, hΦ0, hΦ1⟩ := exists_postprocessing_runIndexed_of_cloneDecomp p
    (fun h => R h a₀) (fun h => R h a₁) LO
  refine ⟨Φ, ?_, ?_⟩
  · rw [adaptiveShuffle]
    refine (congrArg _ (funext fun π => ?_)).trans hΦ0
    rw [runAdaptive, List.ofFn_eq_map]
    simpa only [↓reduceIte, Function.comp_def, hLO] using
      runAdaptiveAux_eq_runIndexed R a₀ a₁ rest true π [] (List.finRange (m + 1))
  · rw [adaptiveShuffle]
    refine (congrArg _ (funext fun π => ?_)).trans hΦ1
    rw [runAdaptive, List.ofFn_eq_map]
    simpa only [Bool.false_eq_true, ↓reduceIte, Function.comp_def, hLO] using
      runAdaptiveAux_eq_runIndexed R a₀ a₁ rest false π [] (List.finRange (m + 1))

/-- Combined Lemma 3.3 + binary-RR mixture reduction: if the first user uses `mix (rrBias ε₀) Q0 Q1`
vs. `mix (rrBias ε₀) Q1 Q0` and every remaining user `j` decomposes as
`mix (expNegI ε₀ hε₀) (mix halfI (Q0 hist) (Q1 hist)) (LO hist j)`, then the two shuffled
protocols are post-processings of `cloneP m ε₀ hε₀` and `cloneQ m ε₀ hε₀`. -/
private theorem exists_postprocessing_of_rrDecomp {m : ℕ} {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (Q0 Q1 : List S → PMF S) (LO : List S → Fin m → PMF S) :
    ∃ Φ : ℕ × ℕ → PMF (List S),
      ((uniformOfFintype (Equiv.Perm (Fin (m + 1)))).bind fun π =>
        runIndexed (fun h => mix (rrBias ε₀) (Q0 h) (Q1 h))
          (fun h => mix (rrBias ε₀) (Q1 h) (Q0 h))
          (fun h j => mix (expNegI ε₀ hε₀) (mix halfI (Q0 h) (Q1 h)) (LO h j))
          true π [] (List.finRange (m + 1))) = (cloneP m ε₀ hε₀).bind Φ ∧
      ((uniformOfFintype (Equiv.Perm (Fin (m + 1)))).bind fun π =>
        runIndexed (fun h => mix (rrBias ε₀) (Q0 h) (Q1 h))
          (fun h => mix (rrBias ε₀) (Q1 h) (Q0 h))
          (fun h j => mix (expNegI ε₀ hε₀) (mix halfI (Q0 h) (Q1 h)) (LO h j))
          false π [] (List.finRange (m + 1))) = (cloneQ m ε₀ hε₀).bind Φ := by
  obtain ⟨Φ, hΦ0, hΦ1⟩ :=
    exists_postprocessing_runIndexed_of_cloneDecomp (expNegI ε₀ hε₀) Q0 Q1 LO
  refine ⟨Φ, ?_, ?_⟩
  · simp_rw [runIndexed_mix_first (rrBias ε₀) Q0 Q1 _ _ (List.finRange (m + 1))
      (List.nodup_finRange _)]
    rw [bind_mix, hΦ0, hΦ1, cloneP, mix_bind]
  · have hswap (π : Equiv.Perm (Fin (m + 1))) :
        runIndexed (fun h => mix (rrBias ε₀) (Q0 h) (Q1 h))
          (fun h => mix (rrBias ε₀) (Q1 h) (Q0 h))
          (fun h j => mix (expNegI ε₀ hε₀) (mix halfI (Q0 h) (Q1 h)) (LO h j))
          false π [] (List.finRange (m + 1)) =
        mix (rrBias ε₀)
          (runIndexed Q0 Q1 (fun h j => mix (expNegI ε₀ hε₀) (mix halfI (Q0 h) (Q1 h)) (LO h j))
            false π [] (List.finRange (m + 1)))
          (runIndexed Q0 Q1 (fun h j => mix (expNegI ε₀ hε₀) (mix halfI (Q0 h) (Q1 h)) (LO h j))
            true π [] (List.finRange (m + 1))) := by
      have hflip : ∀ (ks : List (Fin (m + 1))) (hist : List S) (A B : List S → PMF S)
          (C : List S → Fin m → PMF S),
          runIndexed A B C false π hist ks = runIndexed B A C true π hist ks := by
        intro ks
        induction ks with
        | nil =>
            intros
            rfl
        | cons k ks ih =>
            intro hist A B C
            simp only [runIndexed, Bool.false_eq_true, ↓reduceIte]
            congr 1
            funext z
            exact ih (z :: hist) A B C
      rw [hflip, runIndexed_mix_first (rrBias ε₀) Q1 Q0 _ π (List.finRange (m + 1))
        (List.nodup_finRange _)]
      congr 1
      · exact (hflip _ _ Q0 Q1 _).symm
      · exact hflip _ _ Q1 Q0 _
    simp_rw [hswap]
    rw [bind_mix, hΦ1, hΦ0, cloneQ, mix_bind]

/-- Permuting the coordinates of a dataset does not change `adaptiveShuffle R x`. -/
private theorem adaptiveShuffle_comp_perm (R : List S → D → PMF S) {n : ℕ}
    (x : Fin n → D) (ρ : Equiv.Perm (Fin n)) :
    adaptiveShuffle R (x ∘ ρ) = adaptiveShuffle R x := by
  unfold adaptiveShuffle
  relabel_uniform ← (Equiv.mulLeft ρ.symm) with π
  congr 2
  funext k
  simp

/-- Move the unique differing coordinate of two distinct Hamming-adjacent datasets to index `0`. -/
private theorem exists_cons_perm_of_hammingAdjacent {m : ℕ} {x y : Fin (m + 1) → D}
    (hxy : HammingAdjacent x y) (hne : x ≠ y) :
    ∃ (ρ : Equiv.Perm (Fin (m + 1))) (a₀ a₁ : D) (rest : Fin m → D),
      x ∘ ρ = Fin.cons a₀ rest ∧ y ∘ ρ = Fin.cons a₁ rest := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  let ρ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
  refine ⟨ρ, x i₀, y i₀, fun j => x (ρ j.succ), ?_, ?_⟩
  · funext i
    cases i using Fin.cases with
    | zero => simp [ρ]
    | succ j => simp
  · funext i
    cases i using Fin.cases with
    | zero => simp [ρ]
    | succ j =>
        have hne' : ρ j.succ ≠ i₀ := fun h =>
          Fin.succ_ne_zero j (ρ.injective (h.trans (Equiv.swap_apply_left 0 i₀).symm))
        simp [(hxy.eq_of_ne hi₀ hne').symm]

/-- **[FeldmanMcMillanTalwar2021, Theorem 3.2]** (clone post-processing reduction):
for any adaptive sequence `R : List S → D → PMF S` of `ε₀`-DP local randomizers (`0 ≤ ε₀`) and
any Hamming-adjacent datasets `x, y : Fin n → D`, there exists a randomized post-processing kernel
`Φ : ℕ × ℕ → PMF (List S)` such that `adaptiveShuffle R x = (cloneP (n - 1) ε₀ hε₀).bind Φ` and
`adaptiveShuffle R y = (cloneQ (n - 1) ε₀ hε₀).bind Φ`. -/
theorem exists_postprocessing_adaptiveShuffle {n : ℕ} {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    {R : List S → D → PMF S}
    (hR : ∀ hist, DifferentiallyPrivate (fun _ _ => True) (R hist) ε₀ 0)
    {x y : Fin n → D} (hxy : HammingAdjacent x y) :
    ∃ Φ : ℕ × ℕ → PMF (List S),
      adaptiveShuffle R x = (cloneP (n - 1) ε₀ hε₀).bind Φ ∧
      adaptiveShuffle R y = (cloneQ (n - 1) ε₀ hε₀).bind Φ := by
  by_cases heq : x = y
  · subst heq
    exact ⟨fun _ => adaptiveShuffle R x, (PMF.bind_const _ _).symm, (PMF.bind_const _ _).symm⟩
  cases n with
  | zero => exact absurd (funext fun i => i.elim0) heq
  | succ m =>
      obtain ⟨ρ, a₀, a₁, rest, hxρ, hyρ⟩ := exists_cons_perm_of_hammingAdjacent hxy heq
      have hRR (hist : List S) := exists_binaryRR_decomp (R hist a₀) (R hist a₁)
        (DifferentiallyPrivate.iff_apply_le.mp (hR hist) trivial)
        (DifferentiallyPrivate.iff_apply_le.mp (hR hist) trivial)
      choose Q0 Q1 hQ0 hQ1 hQmid using hRR
      have hLO (hist : List S) (j : Fin m) :
          ∃ lo : PMF S, R hist (rest j) =
            mix (expNegI ε₀ hε₀) (mix halfI (Q0 hist) (Q1 hist)) lo := by
        rw [hQmid hist]
        exact exists_leftover_decomp hε₀ (R hist (rest j)) (R hist a₀) (R hist a₁)
          (DifferentiallyPrivate.iff_apply_le.mp (hR hist) trivial)
          (DifferentiallyPrivate.iff_apply_le.mp (hR hist) trivial)
      choose LO hLO using hLO
      obtain ⟨Φ, hΦ0, hΦ1⟩ := exists_postprocessing_of_rrDecomp hε₀ Q0 Q1 LO
      refine ⟨Φ, ?_, ?_⟩
      · rw [← adaptiveShuffle_comp_perm R x ρ, hxρ, adaptiveShuffle, Nat.add_sub_cancel]
        refine (congrArg _ (funext fun π => ?_)).trans hΦ0
        rw [runAdaptive, List.ofFn_eq_map]
        simpa only [↓reduceIte, Function.comp_def, hQ0, hQ1, hLO] using
          runAdaptiveAux_eq_runIndexed R a₀ a₁ rest true π [] (List.finRange (m + 1))
      · rw [← adaptiveShuffle_comp_perm R y ρ, hyρ, adaptiveShuffle, Nat.add_sub_cancel]
        refine (congrArg _ (funext fun π => ?_)).trans hΦ1
        rw [runAdaptive, List.ofFn_eq_map]
        simpa only [Bool.false_eq_true, ↓reduceIte, Function.comp_def, hQ0, hQ1, hLO] using
          runAdaptiveAux_eq_runIndexed R a₀ a₁ rest false π [] (List.finRange (m + 1))

/-- **Hockey-stick divergence reduction** ([FeldmanMcMillanTalwar2021, Theorem 3.2]):
for every factor `c : ℝ≥0∞` and Hamming-adjacent datasets `x, y`, the hockey-stick divergence of
`adaptiveShuffle R x` and `adaptiveShuffle R y` is bounded by that of `cloneP (n - 1) ε₀` and
`cloneQ (n - 1) ε₀`. -/
theorem hockeyStick_adaptiveShuffle_le {n : ℕ} {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    {R : List S → D → PMF S}
    (hR : ∀ hist, DifferentiallyPrivate (fun _ _ => True) (R hist) ε₀ 0)
    {x y : Fin n → D} (hxy : HammingAdjacent x y) (c : ℝ≥0∞) :
    hockeyStick c (adaptiveShuffle R x) (adaptiveShuffle R y) ≤
      hockeyStick c (cloneP (n - 1) ε₀ hε₀) (cloneQ (n - 1) ε₀ hε₀) := by
  obtain ⟨Φ, hx, hy⟩ := exists_postprocessing_adaptiveShuffle hε₀ hR hxy
  rw [hx, hy]
  exact hockeyStick_bind_le c _ _ Φ

/-- **Rényi divergence reduction** ([FeldmanMcMillanTalwar2021, Theorem 3.2, §6.1]):
for every order `1 < α` and Hamming-adjacent datasets `x, y`, the order-`α` Rényi divergence of
`adaptiveShuffle R x` and `adaptiveShuffle R y` is bounded by that of `cloneP (n - 1) ε₀` and
`cloneQ (n - 1) ε₀`. -/
theorem renyiDiv_adaptiveShuffle_le {n : ℕ} {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    {R : List S → D → PMF S}
    (hR : ∀ hist, DifferentiallyPrivate (fun _ _ => True) (R hist) ε₀ 0)
    {x y : Fin n → D} (hxy : HammingAdjacent x y) {α : ℝ} (hα : 1 < α) :
    renyiDiv α (adaptiveShuffle R x) (adaptiveShuffle R y) ≤
      renyiDiv α (cloneP (n - 1) ε₀ hε₀) (cloneQ (n - 1) ε₀ hε₀) := by
  obtain ⟨Φ, hx, hy⟩ := exists_postprocessing_adaptiveShuffle hε₀ hR hxy
  rw [hx, hy]
  exact renyiDiv_bind_le hα _ _ Φ

/-- **General Csiszár `f`-divergence reduction** ([FeldmanMcMillanTalwar2021, Theorem 3.2]):
every convex `f`-divergence between `adaptiveShuffle R x` and `adaptiveShuffle R y` is bounded by
that between `cloneP (n - 1) ε₀` and `cloneQ (n - 1) ε₀`. -/
theorem efDiv_adaptiveShuffle_le {n : ℕ} {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    {R : List S → D → PMF S}
    (hR : ∀ hist, DifferentiallyPrivate (fun _ _ => True) (R hist) ε₀ 0)
    {x y : Fin n → D} (hxy : HammingAdjacent x y)
    {f : ℝ → ℝ} {s : ℝ≥0∞} (hf : IsFDivGen f s) :
    efDiv f s (adaptiveShuffle R x) (adaptiveShuffle R y) ≤
      efDiv f s (cloneP (n - 1) ε₀ hε₀) (cloneQ (n - 1) ε₀ hε₀) := by
  obtain ⟨Φ, hx, hy⟩ := exists_postprocessing_adaptiveShuffle hε₀ hR hxy
  rw [hx, hy]
  exact efDiv_bind_le hf _ _ Φ

end CloneReduction

section ConcentrationBounds

/-- Pointwise mass formula for `clonePairLaw m p` at `(a, b)`. -/
theorem clonePairLaw_apply (m : ℕ) (p : I) (a b : ℕ) :
    clonePairLaw m p (a, b) =
      poissonBinomial (List.replicate m p) (a + b) *
        poissonBinomial (List.replicate (a + b) halfI) a := by
  refine bind_map_apply_eq_of_unique (poissonBinomial (List.replicate m p))
    (f := fun c a' => (a', c - a')) (a₀ := a + b) (b₀ := a) (by simp) fun c _ a' ha' heq => ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  have ha'c : a' ≤ c := by
    simpa only [List.length_replicate] using
      Cslib.Probability.PMF.mem_support_poissonBinomial_le ha'
  exact ⟨(Nat.add_sub_of_le ha'c).symm, rfl⟩

/-- **[FeldmanMcMillanTalwar2021, proof of Lemma A.1, p. 25]**: exact likelihood-ratio identity
`b * cloneP0 m p (a + 1, b) = (a + 1) * cloneQ0 m p (a + 1, b)`. -/
theorem mul_cloneP0_eq_mul_cloneQ0 (m : ℕ) (p : I) (a b : ℕ) :
    (b : ℝ≥0∞) * cloneP0 m p (a + 1, b) = ((a + 1 : ℕ) : ℝ≥0∞) * cloneQ0 m p (a + 1, b) := by
  have hp0 : cloneP0 m p (a + 1, b) = clonePairLaw m p (a, b) :=
    map_apply_of_injective _ (fun _ _ h => by grind) (a, b)
  rw [hp0, clonePairLaw_apply]
  cases b with
  | zero =>
      have hq0 : cloneQ0 m p (a + 1, 0) = 0 := by
        rw [cloneQ0, PMF.map_apply]
        exact tsum_eq_zero_iff.mpr fun ⟨_, _⟩ => by simp
      simp [hq0]
  | succ b' =>
      have hq0 : cloneQ0 m p (a + 1, b' + 1) = clonePairLaw m p (a + 1, b') :=
        map_apply_of_injective _ (fun _ _ h => by grind) (a + 1, b')
      rw [hq0, clonePairLaw_apply, show a + 1 + b' = a + (b' + 1) by omega,
        mul_left_comm, mul_left_comm ((a + 1 : ℕ) : ℝ≥0∞)]
      congr 1
      have hne1 := (poissonBinomial (List.replicate (a + (b' + 1)) halfI)).apply_ne_top a
      have hne2 := (poissonBinomial (List.replicate (a + (b' + 1)) halfI)).apply_ne_top (a + 1)
      ennreal_to_real
      have hhalf : (1 : ℝ) - (halfI : ℝ) = (halfI : ℝ) := by
        simp only [halfI]
        norm_num
      rw [poissonBinomial_replicate_apply_toReal, poissonBinomial_replicate_apply_toReal, hhalf,
        mul_assoc, mul_assoc, ← pow_add, ← pow_add,
        show a + (a + (b' + 1) - a) = a + (b' + 1) by omega,
        show a + 1 + (a + (b' + 1) - (a + 1)) = a + (b' + 1) by omega]
      have hchR : ((a + (b' + 1)).choose (a + 1) : ℝ) * ((a + 1 : ℕ) : ℝ) =
          ((a + (b' + 1)).choose a : ℝ) * ((b' + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by simpa [Nat.add_sub_cancel_left] using
          Nat.choose_succ_right_eq (a + (b' + 1)) a :
          (a + (b' + 1)).choose (a + 1) * (a + 1) = (a + (b' + 1)).choose a * (b' + 1))
      linear_combination -(halfI : ℝ) ^ (a + (b' + 1)) * hchR

/-- Casting a Boolean indicator sum from `ℕ` to `ℝ`. -/
private theorem sum_ite_bool_cast {c : ℕ} (f : Fin c → Bool) :
    (∑ i : Fin c, if f i then (1 : ℝ) else 0) =
      ((∑ i : Fin c, if f i then (1 : ℕ) else 0 : ℕ) : ℝ) := by
  push_cast
  exact Finset.sum_congr rfl fun i _ => by cases f i <;> simp

/-- Lower-tail concentration of `C ∼ Bin(n - 1, p)`: when `16 * log (2 / δ) ≤ p * n` and
`0 < δ ≤ 1`, `Pr[C < p * n / 2] ≤ δ / 2`. -/
private theorem prob_bin_lt_half_le {n : ℕ} {p : I} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hpn : 16 * Real.log (2 / δ) ≤ (p : ℝ) * n) :
    (poissonBinomial (List.replicate (n - 1) p)).toOuterMeasure
        {c : ℕ | (c : ℝ) < (p : ℝ) * n / 2} ≤ ENNReal.ofReal (δ / 2) := by
  have hlog2 : (2 : ℝ) / 3 ≤ Real.log 2 := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num, show (1 : ℝ) + 2 = 3 by norm_num] using
      Real.le_log_one_add_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)
  have hlog_ge : (2 : ℝ) / 3 ≤ Real.log (2 / δ) :=
    hlog2.trans (Real.log_le_log two_pos ((le_div_iff₀ hδ0).mpr (by linarith)))
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero fun hn0 => by
    subst hn0
    simp at hpn
    linarith
  set μ : ℝ := (p : ℝ) * ((n - 1 : ℕ) : ℝ)
  have hμ : (9 : ℝ) / 10 * ((p : ℝ) * n) ≤ μ := by
    simp only [μ, Nat.cast_sub hn1, Nat.cast_one]
    nlinarith [p.property.2]
  set η : ℝ := 1 - (p : ℝ) * n / (2 * μ)
  have hη_ge : (4 : ℝ) / 9 ≤ η := by
    have : (p : ℝ) * n / (2 * μ) ≤ 5 / 9 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have hthr : (1 - η) * μ = (p : ℝ) * n / 2 := by
    have hμ0 : (0 : ℝ) < μ := by linarith
    dsimp only [η]
    field_simp
    ring
  rw [ENNReal.le_ofReal_iff_toReal_le (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (by positivity), ← map_pi_count_eq_poissonBinomial_replicate (coin p) id (PMF.map_id _) (n - 1),
    PMF.toOuterMeasure_map_apply]
  refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun f hf => ?_).trans
    ((chernoff_lower_tail (n - 1) p (by linarith : 0 ≤ η)).trans ?_)
  · simp only [Set.mem_preimage, Set.mem_ofPred_eq, id_eq] at hf ⊢
    rw [hthr, sum_ite_bool_cast]
    exact hf.le
  · have hexp_le : Real.log (2 / δ) ≤ η ^ 2 * μ / 2 := by nlinarith
    calc Real.exp (-(η ^ 2 * μ / 2))
        ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr (neg_le_neg hexp_le)
      _ = δ / 2 := by rw [Real.exp_neg, Real.exp_log (div_pos two_pos hδ0), inv_div]

/-- Upper-tail Hoeffding bound for `A ∼ Bin(c, 1 / 2)` when `0 < c` and `0 < δ ≤ 1`:
`Pr[c / 2 + √(c / 2 * log (2 / δ)) < A] ≤ δ / 2`. -/
private theorem prob_half_bin_gt_le {c : ℕ} (hc : 0 < c) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (poissonBinomial (List.replicate c halfI)).toOuterMeasure
        {a : ℕ | (c : ℝ) / 2 + Real.sqrt ((c : ℝ) / 2 * Real.log (2 / δ)) < (a : ℝ)} ≤
      ENNReal.ofReal (δ / 2) := by
  have : Nonempty (Fin c) := Fin.pos_iff_nonempty.mp hc
  have hlog0 : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  set t : ℝ := Real.sqrt ((c : ℝ) / 2 * Real.log (2 / δ))
  have hhoeff := pi_sum_ge_mean_add (fun _ : Fin c => coin halfI)
    (fun _ b => if b then (1 : ℝ) else 0) (bound := 1) zero_lt_one
    (fun _ b _ => by cases b <;> simp) (show 0 ≤ t from Real.sqrt_nonneg _)
  have hmean : ∑ _i : Fin c, ∑ b : Bool, (coin halfI b).toReal * (if b then (1 : ℝ) else 0) =
      (c : ℝ) / 2 := by simp [coin_apply_toReal, halfI, div_eq_mul_inv]
  rw [hmean, Fintype.card_fin] at hhoeff
  rw [ENNReal.le_ofReal_iff_toReal_le (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (by positivity), ← map_pi_count_eq_poissonBinomial_replicate (coin halfI) id (PMF.map_id _) c,
    PMF.toOuterMeasure_map_apply]
  refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun f hf => ?_).trans
    (hhoeff.trans ?_)
  · simp only [Set.mem_preimage, Set.mem_ofPred_eq, id_eq] at hf ⊢
    rw [sum_ite_bool_cast]
    exact hf.le
  · have hcR : (0 : ℝ) < c := Nat.cast_pos.mpr hc
    have hexp : -2 * t ^ 2 / ((c : ℝ) * 1 ^ 2) = -Real.log (2 / δ) := by
      rw [Real.sq_sqrt (by positivity)]
      field_simp
    rw [hexp, Real.exp_neg, Real.exp_log (div_pos two_pos hδ0), inv_div]

/-- Algebraic ratio step of [FeldmanMcMillanTalwar2021, Lemma A.1]: when `16 * log (2 / δ) ≤ pn`,
`pn / 2 ≤ c`, and `a ≤ c / 2 + √(c / 2 * log (2 / δ))`, we have `0 < c - a` and
`(a + 1) / (c - a) ≤ 1 + 8 √(log (2 / δ)) / √pn + 8 / pn`. -/
private theorem ratio_bound_of_good {pn c a : ℝ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hpn : 16 * Real.log (2 / δ) ≤ pn) (hc : pn / 2 ≤ c)
    (ha : a ≤ c / 2 + Real.sqrt (c / 2 * Real.log (2 / δ))) :
    0 < c - a ∧
      a + 1 ≤ (1 + 8 * Real.sqrt (Real.log (2 / δ)) / Real.sqrt pn + 8 / pn) * (c - a) := by
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have hpn_pos : 0 < pn := by linarith
  have hc_pos : 0 < c := by linarith
  set t : ℝ := Real.sqrt (c / 2 * Real.log (2 / δ))
  have ht_le : t ≤ c / 4 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hca_ge : c / 4 ≤ c - a := by linarith
  have hca_pos : 0 < c - a := by linarith
  refine ⟨hca_pos, ?_⟩
  have h8t : 8 * t / c ≤ 8 * Real.sqrt (Real.log (2 / δ)) / Real.sqrt pn := by
    have h1 : Real.sqrt (2 * c) * t = c * Real.sqrt (Real.log (2 / δ)) :=
      (sq_eq_sq₀ (by positivity) (by positivity)).mp <| by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity),
          Real.sq_sqrt hlog.le]
        ring
    have ht_eq : t / c = Real.sqrt (Real.log (2 / δ)) / Real.sqrt (2 * c) := by
      rw [div_eq_div_iff hc_pos.ne' (Real.sqrt_pos.mpr (by linarith)).ne', mul_comm t, h1, mul_comm]
    rw [mul_div_assoc, ht_eq, ← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hpn_pos)
      (Real.sqrt_le_sqrt (by linarith))
  have h4c : 4 / c ≤ 8 / pn := (div_le_div_iff₀ hc_pos hpn_pos).mpr (by linarith)
  have hstep2 : (8 * t / c + 4 / c) * (c / 4) ≤ (8 * t / c + 4 / c) * (c - a) :=
    mul_le_mul_of_nonneg_left hca_ge (by positivity)
  have hstep3 : (8 * t / c + 4 / c) * (c / 4) = 2 * t + 1 := by
    field_simp
    ring
  nlinarith

/-- **[FeldmanMcMillanTalwar2021, Lemma A.1]** (sharper `log (2 / δ)` form):
for `p : I`, `n : ℕ`, `0 < δ ≤ 1` with `16 * log (2 / δ) ≤ p * n`, the unmixed clone pair
`cloneP0 (n - 1) p` and `cloneQ0 (n - 1) p` has hockey-stick divergence at most `δ` at factor
`1 + 8 √(log (2 / δ)) / √(p * n) + 8 / (p * n)`. -/
theorem hockeyStick_cloneP0_cloneQ0_le_log_two {n : ℕ} {p : I} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hpn : 16 * Real.log (2 / δ) ≤ (p : ℝ) * n) :
    hockeyStick
        (ENNReal.ofReal (1 + 8 * Real.sqrt (Real.log (2 / δ)) / Real.sqrt ((p : ℝ) * n) +
          8 / ((p : ℝ) * n)))
        (cloneP0 (n - 1) p) (cloneQ0 (n - 1) p) ≤ ENNReal.ofReal δ := by
  set R : ℝ := 1 + 8 * Real.sqrt (Real.log (2 / δ)) / Real.sqrt ((p : ℝ) * n) + 8 / ((p : ℝ) * n)
  have hpn_pos : 0 < (p : ℝ) * n := by
    have : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
    linarith
  have hR0 : 0 ≤ R := by positivity
  set good : Set (ℕ × ℕ) := {ab | 1 ≤ ab.1 ∧ (p : ℝ) * n / 2 ≤ ((ab.1 - 1 + ab.2 : ℕ) : ℝ) ∧
    ((ab.1 - 1 : ℕ) : ℝ) ≤ ((ab.1 - 1 + ab.2 : ℕ) : ℝ) / 2 +
      Real.sqrt (((ab.1 - 1 + ab.2 : ℕ) : ℝ) / 2 * Real.log (2 / δ))}
  have hhs_le : hockeyStick (ENNReal.ofReal R) (cloneP0 (n - 1) p) (cloneQ0 (n - 1) p) ≤
      (cloneP0 (n - 1) p).toOuterMeasure goodᶜ := by
    rw [hockeyStick, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun ⟨a₁, b⟩ => ?_
    by_cases hx : (a₁, b) ∈ good
    · have ⟨ha1, hc_ge, ha_le⟩ := hx
      obtain ⟨a, rfl⟩ : ∃ a, a₁ = a + 1 := ⟨a₁ - 1, by omega⟩
      simp only [Nat.add_sub_cancel, Nat.cast_add] at hc_ge ha_le
      obtain ⟨hb_pos, hrat⟩ := ratio_bound_of_good hδ0 hδ1 hpn hc_ge ha_le
      have hb0 : (b : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by exact_mod_cast (show (0 : ℝ) < b by linarith).ne')
      have hle_mul : (b : ℝ≥0∞) * cloneP0 (n - 1) p (a + 1, b) ≤
          (b : ℝ≥0∞) * (ENNReal.ofReal R * cloneQ0 (n - 1) p (a + 1, b)) := by
        rw [mul_cloneP0_eq_mul_cloneQ0, ← mul_assoc, mul_comm (b : ℝ≥0∞)]
        refine mul_le_mul_left ?_ _
        rw [← ENNReal.ofReal_natCast (a + 1), ← ENNReal.ofReal_natCast b, ← ENNReal.ofReal_mul hR0]
        exact ENNReal.ofReal_le_ofReal (by
          rw [Nat.cast_add, Nat.cast_one]
          linarith)
      simp [hx, tsub_eq_zero_of_le
        ((ENNReal.mul_le_mul_iff_right hb0 (ENNReal.natCast_ne_top b)).mp hle_mul)]
    · simp [hx]
  refine hhs_le.trans ?_
  rw [cloneP0, clonePairLaw, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_bind_apply]
  have hsplit (c : ℕ) :
      poissonBinomial (List.replicate (n - 1) p) c *
          ((poissonBinomial (List.replicate c halfI)).map fun a => (a, c - a)).toOuterMeasure
            ((fun ab : ℕ × ℕ => (ab.1 + 1, ab.2)) ⁻¹' goodᶜ) ≤
        Set.indicator {c : ℕ | (c : ℝ) < (p : ℝ) * n / 2}
            (fun c => poissonBinomial (List.replicate (n - 1) p) c) c +
          poissonBinomial (List.replicate (n - 1) p) c * ENNReal.ofReal (δ / 2) := by
    by_cases hclt : (c : ℝ) < (p : ℝ) * n / 2
    · rw [Set.indicator_of_mem hclt]
      exact (mul_le_of_le_one_right' (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)).trans
        le_self_add
    · rw [Set.indicator_of_notMem hclt, zero_add]
      refine mul_le_mul_right ?_ _
      have hc_ge : (p : ℝ) * n / 2 ≤ (c : ℝ) := not_lt.mp hclt
      rw [PMF.toOuterMeasure_map_apply]
      refine le_trans ?_
        (prob_half_bin_gt_le (by exact_mod_cast (show (0 : ℝ) < c by linarith)) hδ0 hδ1)
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
      refine tsum_le_tsum fun a => ?_
      by_cases ha : a ∈ (poissonBinomial (List.replicate c halfI)).support
      · have hac : a ≤ c := by
          simpa only [List.length_replicate] using
            Cslib.Probability.PMF.mem_support_poissonBinomial_le ha
        by_cases hmem :
            a ∈ (fun a => (a, c - a)) ⁻¹' ((fun ab : ℕ × ℕ => (ab.1 + 1, ab.2)) ⁻¹' goodᶜ)
        · have hgt :
              a ∈ {a : ℕ | (c : ℝ) / 2 + Real.sqrt ((c : ℝ) / 2 * Real.log (2 / δ)) < a} := by
            simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, good,
              Nat.add_sub_cancel, Nat.add_sub_of_le hac] at hmem ⊢
            push Not at hmem
            exact hmem (Nat.succ_pos a) hc_ge
          simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hgt, le_rfl]
        · simp only [Set.indicator_of_notMem hmem, zero_le]
      · simp [Set.indicator_apply, (PMF.apply_eq_zero_iff _ _).mpr ha]
  calc ∑' c, poissonBinomial (List.replicate (n - 1) p) c *
          ((poissonBinomial (List.replicate c halfI)).map fun a => (a, c - a)).toOuterMeasure
            ((fun ab : ℕ × ℕ => (ab.1 + 1, ab.2)) ⁻¹' goodᶜ)
      ≤ (poissonBinomial (List.replicate (n - 1) p)).toOuterMeasure
          {c : ℕ | (c : ℝ) < (p : ℝ) * n / 2} + ENNReal.ofReal (δ / 2) := by
        refine (tsum_le_tsum hsplit).trans_eq ?_
        rw [tsum_add, ← PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right,
          (poissonBinomial (List.replicate (n - 1) p)).tsum_coe, one_mul]
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
        add_le_add (prob_bin_lt_half_le hδ0 hδ1 hpn) le_rfl
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- **[FeldmanMcMillanTalwar2021, Lemma A.1]** (`log (4 / δ)` form):
for `p : I`, `n : ℕ`, `0 < δ ≤ 1` with `16 * log (2 / δ) ≤ p * n`, the unmixed clone pair
`cloneP0 (n - 1) p` and `cloneQ0 (n - 1) p` has hockey-stick divergence at most `δ` at factor
`1 + 8 √(log (4 / δ)) / √(p * n) + 8 / (p * n)`. -/
theorem hockeyStick_cloneP0_cloneQ0_le {n : ℕ} {p : I} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hpn : 16 * Real.log (2 / δ) ≤ (p : ℝ) * n) :
    hockeyStick
        (ENNReal.ofReal (1 + 8 * Real.sqrt (Real.log (4 / δ)) / Real.sqrt ((p : ℝ) * n) +
          8 / ((p : ℝ) * n)))
        (cloneP0 (n - 1) p) (cloneQ0 (n - 1) p) ≤ ENNReal.ofReal δ := by
  refine (hockeyStick_anti (ENNReal.ofReal_le_ofReal ?_) _ _).trans
    (hockeyStick_cloneP0_cloneQ0_le_log_two hδ0 hδ1 hpn)
  have hlog : Real.log (2 / δ) ≤ Real.log (4 / δ) :=
    Real.log_le_log (div_pos two_pos hδ0) (div_le_div_of_nonneg_right (by norm_num) hδ0.le)
  gcongr

/-- **[FeldmanMcMillanTalwar2021, Lemma 3.5]** (sharper `q * δ` form):
for `0 ≤ ε₀`, `0 < δ ≤ 1`, and `16 * log (2 / δ) ≤ exp (-ε₀) * n`, the hockey-stick divergence
between `cloneP (n - 1) ε₀ hε₀` and `cloneQ (n - 1) ε₀ hε₀` at `exp (shuffleEpsilon n ε₀ δ)` is at
most `((exp ε₀ - 1) / (exp ε₀ + 1)) * δ` (hence at most `δ`). -/
theorem hockeyStick_cloneP_cloneQ_le_mul {n : ℕ} {ε₀ δ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hthr : 16 * Real.log (2 / δ) ≤ Real.exp (-ε₀) * n) :
    hockeyStick (ENNReal.ofReal (Real.exp (shuffleEpsilon n ε₀ δ)))
        (cloneP (n - 1) ε₀ hε₀) (cloneQ (n - 1) ε₀ hε₀) ≤
      ENNReal.ofReal ((Real.exp ε₀ - 1) / (Real.exp ε₀ + 1)) * ENNReal.ofReal δ := by
  have hlog2 : 0 < Real.log (2 / δ) := Real.log_pos (by
    rw [one_lt_div hδ0]
    linarith)
  have hlog4 : 0 < Real.log (4 / δ) := Real.log_pos (by
    rw [one_lt_div hδ0]
    linarith)
  have hn_pos : (0 : ℝ) < n := by
    by_contra h
    rw [le_antisymm (not_lt.mp h) (Nat.cast_nonneg n), mul_zero] at hthr
    linarith
  set x : ℝ := 8 * Real.sqrt (Real.exp ε₀ * Real.log (4 / δ)) / Real.sqrt n + 8 * Real.exp ε₀ / n
  have hx0 : 0 ≤ x := by positivity
  have hx_eq : x = 8 * Real.sqrt (Real.log (4 / δ)) / Real.sqrt ((expNegI ε₀ hε₀ : ℝ) * n) +
      8 / ((expNegI ε₀ hε₀ : ℝ) * n) := by
    simp only [x, expNegI]
    have h1 : 8 * Real.sqrt (Real.exp ε₀ * Real.log (4 / δ)) / Real.sqrt n =
        8 * Real.sqrt (Real.log (4 / δ)) / Real.sqrt (Real.exp (-ε₀) * n) := by
      rw [Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_mul (Real.exp_pos _).le, Real.exp_neg,
        Real.sqrt_inv]
      field_simp
    have h2 : 8 * Real.exp ε₀ / (n : ℝ) = 8 / (Real.exp (-ε₀) * (n : ℝ)) := by
      rw [Real.exp_neg]
      field_simp
    rw [h1, h2]
  set α : ℝ≥0∞ := ENNReal.ofReal (1 + x)
  have hα1 : 1 ≤ α := ENNReal.one_le_ofReal.mpr (by linarith)
  have hα_exp : ENNReal.ofReal (Real.exp (shuffleEpsilon n ε₀ δ)) =
      1 + ENNReal.ofReal (rrSubsampleRate ε₀ hε₀ : ℝ) * (α - 1) := by
    have harg : 0 < 1 + (rrSubsampleRate ε₀ hε₀ : ℝ) * x :=
      by linarith [mul_nonneg (rrSubsampleRate ε₀ hε₀).property.1 hx0]
    change ENNReal.ofReal (Real.exp (Real.log (1 + (rrSubsampleRate ε₀ hε₀ : ℝ) * x))) = _
    rw [Real.exp_log harg, ENNReal.ofReal_add zero_le_one
        (mul_nonneg (rrSubsampleRate ε₀ hε₀).property.1 hx0),
      ENNReal.ofReal_one, ENNReal.ofReal_mul (rrSubsampleRate ε₀ hε₀).property.1,
      show α - 1 = ENNReal.ofReal x by
        simp only [α, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one,
          add_sub_cancel_left]]
  obtain ⟨hP, hQ⟩ := cloneP_eq_mix_midpoint (n - 1) ε₀ hε₀
  rw [hα_exp, hP, hQ]
  have h0 : hockeyStick α (cloneP0 (n - 1) (expNegI ε₀ hε₀))
      (cloneQ0 (n - 1) (expNegI ε₀ hε₀)) ≤ ENNReal.ofReal δ := by
    simpa only [α, hx_eq, add_assoc] using
      hockeyStick_cloneP0_cloneQ0_le (p := expNegI ε₀ hε₀) hδ0 hδ1 hthr
  have hT : hockeyStick α (cloneP0 (n - 1) (expNegI ε₀ hε₀))
      (mix halfI (cloneP0 (n - 1) (expNegI ε₀ hε₀)) (cloneQ0 (n - 1) (expNegI ε₀ hε₀))) ≤
      hockeyStick α (cloneP0 (n - 1) (expNegI ε₀ hε₀))
        (cloneQ0 (n - 1) (expNegI ε₀ hε₀)) := by
    conv_lhs =>
      arg 2
      rw [← mix_self halfI (cloneP0 (n - 1) (expNegI ε₀ hε₀))]
    exact hockeyStick_bind_mixture_le_of_le α (coin halfI) _ _ fun b _ => by
      cases b <;> simp [hockeyStick_self hα1]
  refine (hockeyStick_mix_le hα1 (rrSubsampleRate ε₀ hε₀) _ _ _).trans ?_
  rw [max_eq_left hT]
  exact mul_le_mul_right h0 _

/-- **[FeldmanMcMillanTalwar2021, Lemma 3.5]**:
for `0 ≤ ε₀`, `0 < δ ≤ 1`, and `16 * log (2 / δ) ≤ exp (-ε₀) * n`,
`hockeyStick (exp (shuffleEpsilon n ε₀ δ)) (cloneP (n - 1) ε₀) (cloneQ (n - 1) ε₀) ≤ δ`. -/
theorem hockeyStick_cloneP_cloneQ_le {n : ℕ} {ε₀ δ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hthr : 16 * Real.log (2 / δ) ≤ Real.exp (-ε₀) * n) :
    hockeyStick (ENNReal.ofReal (Real.exp (shuffleEpsilon n ε₀ δ)))
        (cloneP (n - 1) ε₀ hε₀) (cloneQ (n - 1) ε₀ hε₀) ≤ ENNReal.ofReal δ :=
  (hockeyStick_cloneP_cloneQ_le_mul hε₀ hδ0 hδ1 hthr).trans
    (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (rrSubsampleRate ε₀ hε₀).property.2))

end ConcentrationBounds

section MainTheorems

variable {D S : Type*}

/-- **[FeldmanMcMillanTalwar2021, Theorem 3.1]** (privacy amplification by shuffling for adaptive
`ε₀`-DP local randomizers): if every round `R hist` is `(ε₀, 0)`-DP over all pairs of inputs,
`0 < δ ≤ 1`, and `16 * log (2 / δ) ≤ exp (-ε₀) * n`, then `adaptiveShuffle R` is
`(shuffleEpsilon n ε₀ δ, δ)`-DP under `HammingAdjacent`. -/
theorem differentiallyPrivate_adaptiveShuffle {n : ℕ} {ε₀ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hthr : 16 * Real.log (2 / δ) ≤ Real.exp (-ε₀) * n)
    {R : List S → D → PMF S}
    (hR : ∀ hist, DifferentiallyPrivate (fun _ _ => True) (R hist) ε₀ 0) :
    DifferentiallyPrivate HammingAdjacent (adaptiveShuffle R (n := n))
      (shuffleEpsilon n ε₀ δ) (ENNReal.ofReal δ) := by
  rw [DifferentiallyPrivate.iff_hockeyStick_le]
  intro x y hxy
  have hlog2 : 0 < Real.log (2 / δ) := Real.log_pos (by
    rw [one_lt_div hδ0]
    linarith)
  have hn_pos : 0 < n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hthr
    linarith
  have hε₀ : 0 ≤ ε₀ :=
    nonneg_of_apply_le_exp_mul (DifferentiallyPrivate.iff_apply_le.mp (hR [])
      (x := x ⟨0, hn_pos⟩) (y := x ⟨0, hn_pos⟩) trivial)
  exact (hockeyStick_adaptiveShuffle_le hε₀ hR hxy _).trans
    (hockeyStick_cloneP_cloneQ_le hε₀ hδ0 hδ1 hthr)

/-- Valid-budget bundle for [FeldmanMcMillanTalwar2021, Theorem 3.1] when `0 < δ < 1`. -/
theorem differentiallyPrivateWithValidBudget_adaptiveShuffle {n : ℕ} {ε₀ δ : ℝ}
    (hε₀ : 0 ≤ ε₀) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hthr : 16 * Real.log (2 / δ) ≤ Real.exp (-ε₀) * n)
    {R : List S → D → PMF S}
    (hR : ∀ hist, DifferentiallyPrivate (fun _ _ => True) (R hist) ε₀ 0) :
    DifferentiallyPrivateWithValidBudget HammingAdjacent (adaptiveShuffle R (n := n))
      (shuffleEpsilon n ε₀ δ) (ENNReal.ofReal δ) :=
  ⟨shuffleEpsilon_nonneg n hε₀ δ, ENNReal.ofReal_lt_one.mpr hδ1,
   differentiallyPrivate_adaptiveShuffle hδ0 hδ1.le hthr hR⟩

/-- **Non-adaptive shuffle model amplification** ([FeldmanMcMillanTalwar2021, §2 & Theorem 3.1]):
if `R : D → PMF S` is an `ε₀`-DP local randomizer, shuffling `n` independent reports achieves
`(shuffleEpsilon n ε₀ δ, δ)`-central DP under `HammingAdjacent`. -/
theorem differentiallyPrivate_shuffleReports {n : ℕ} {ε₀ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hthr : 16 * Real.log (2 / δ) ≤ Real.exp (-ε₀) * n)
    {R : D → PMF S} (hR : DifferentiallyPrivate (fun _ _ => True) R ε₀ 0) :
    DifferentiallyPrivate HammingAdjacent (shuffleReports R (n := n))
      (shuffleEpsilon n ε₀ δ) (ENNReal.ofReal δ) := by
  have h := differentiallyPrivate_adaptiveShuffle (R := fun _ => R) hδ0 hδ1 hthr fun _ => hR
  have hfun : adaptiveShuffle (fun _ => R) (n := n) = shuffleReports R (n := n) :=
    funext fun x => (shuffleReports_eq_adaptiveShuffle R x).symm
  rwa [hfun] at h

/-- **Anonymized multiset amplification**: releasing the multiset of `n` independent reports of an
`ε₀`-DP local randomizer `R` achieves `(shuffleEpsilon n ε₀ δ, δ)`-central DP. -/
theorem differentiallyPrivate_multisetReports {n : ℕ} {ε₀ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hthr : 16 * Real.log (2 / δ) ≤ Real.exp (-ε₀) * n)
    {R : D → PMF S} (hR : DifferentiallyPrivate (fun _ _ => True) R ε₀ 0) :
    DifferentiallyPrivate HammingAdjacent
      (fun x : Fin n → D => (piFin fun i => R (x i)).map fun z => (List.ofFn z : Multiset S))
      (shuffleEpsilon n ε₀ δ) (ENNReal.ofReal δ) := by
  have h := (differentiallyPrivate_shuffleReports hδ0 hδ1 hthr hR).map Multiset.ofList
  simpa only [shuffleReports_map_multiset] using h

/-- **Shuffled binary randomized response amplification**: instantiating `randomizedResponseLaw p`
(`0 < p < 1`, local budget `ε₀ = |log (p / (1 - p))|`) in the shuffle model achieves
`(shuffleEpsilon n |log (p / (1 - p))| δ, δ)`-central DP under `HammingAdjacent`. -/
theorem differentiallyPrivate_shuffleReports_randomizedResponseLaw {n : ℕ} {p : I}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hthr : 16 * Real.log (2 / δ) ≤ Real.exp (-|Real.log ((p : ℝ) / (1 - p))|) * n) :
    DifferentiallyPrivate HammingAdjacent (shuffleReports (randomizedResponseLaw p) (n := n))
      (shuffleEpsilon n |Real.log ((p : ℝ) / (1 - p))| δ) (ENNReal.ofReal δ) :=
  differentiallyPrivate_shuffleReports hδ0 hδ1 hthr
    (differentiallyPrivate_randomizedResponseLaw hp0 hp1)

end MainTheorems

section ApproxLocalDP

variable {D S : Type*}

/-- Statistical distance between `runIndexed` protocols accumulates at most additively across
steps. -/
private theorem closeTo_runIndexed {m : ℕ}
    (A0 A1 B0 B1 : List S → PMF S) (Arest Brest : List S → Fin m → PMF S)
    (b : Bool) (π : Equiv.Perm (Fin (m + 1))) {η : ℝ≥0∞}
    (h0 : ∀ h, CloseTo (A0 h) (B0 h) η) (h1 : ∀ h, CloseTo (A1 h) (B1 h) η)
    (hr : ∀ h j, CloseTo (Arest h j) (Brest h j) η) :
    ∀ (ks : List (Fin (m + 1))) (hist : List S),
      CloseTo (runIndexed A0 A1 Arest b π hist ks)
        (runIndexed B0 B1 Brest b π hist ks) (ks.length * η)
  | [], hist => by
      simp [runIndexed]
  | k :: ks, hist => by
      simp only [runIndexed, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        add_comm (ks.length * η) η]
      refine CloseTo.bind ?_ fun z _ => closeTo_runIndexed A0 A1 B0 B1 Arest Brest b π h0 h1 hr ks
        (z :: hist)
      cases π k using Fin.cases with
      | zero =>
          cases b
          · exact h1 hist
          · exact h0 hist
      | succ j => exact hr hist j

/-- Mixing preserves `CloseTo` in the second sub-component with scaled error. -/
private theorem closeTo_mix_right {α : Type*} (γ : I) (μ ν₁ ν₂ : PMF α) {η : ℝ≥0∞}
    (h : CloseTo ν₁ ν₂ η) :
    CloseTo (mix γ μ ν₁) (mix γ μ ν₂) (ENNReal.ofReal (1 - (γ : ℝ)) * η) := by
  rw [← hockeyStick_one_le_iff_closeTo] at h ⊢
  refine (hockeyStick_bind_mixture_le 1 (coin γ) (fun b => if b then μ else ν₁)
    (fun b => if b then μ else ν₂)).trans ?_
  rw [tsum_bool, coin_apply, coin_apply]
  simp [hockeyStick_self, mul_le_mul_right h]

/-- Mixing preserves `CloseTo` in the first component with scaled error. -/
private theorem closeTo_mix_left {α : Type*} (γ : I) (μ₁ μ₂ ν : PMF α) {η : ℝ≥0∞}
    (h : CloseTo μ₁ μ₂ η) :
    CloseTo (mix γ μ₁ ν) (mix γ μ₂ ν) (ENNReal.ofReal (γ : ℝ) * η) := by
  rw [mix_symm, mix_symm γ μ₂]
  simpa only [unitInterval.coe_symm_eq, sub_sub_cancel] using
    closeTo_mix_right (unitInterval.symm γ) ν μ₁ μ₂ h

/-- Per-history local projection step of [FeldmanMcMillanTalwar2021, Theorem 3.8]:
approximates an `(ε₀, δ₀)`-DP local randomizer on `(a₀, a₁, rest)` by an `ε₀`-decomposable triple
within statistical distance `(1 + exp (-ε₀) / 2) * δ₀`. -/
private theorem exists_approx_clone_decomp {m : ℕ} {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) {δ₀ : ℝ≥0∞}
    (R : D → PMF S) (hR : DifferentiallyPrivate (fun _ _ => True) R ε₀ δ₀)
    (a₀ a₁ : D) (rest : Fin m → D) :
    ∃ (Q0 Q1 : PMF S) (LO : Fin m → PMF S),
      CloseTo (R a₀) (mix (rrBias ε₀) Q0 Q1) (ENNReal.ofReal (1 + Real.exp (-ε₀) / 2) * δ₀) ∧
      CloseTo (R a₁) (mix (rrBias ε₀) Q1 Q0) (ENNReal.ofReal (1 + Real.exp (-ε₀) / 2) * δ₀) ∧
      ∀ j : Fin m,
        CloseTo (R (rest j)) (mix (expNegI ε₀ hε₀) (mix halfI Q0 Q1) (LO j))
          (ENNReal.ofReal (1 + Real.exp (-ε₀) / 2) * δ₀) := by
  have hhs := DifferentiallyPrivate.iff_hockeyStick_le.mp hR
  obtain ⟨R1', hclose1, h1'0, h01'⟩ :=
    DifferentiallyPrivate.exists_closeTo hR hε₀ (x := a₁) (y := a₀) trivial trivial
  obtain ⟨Q0, Q1, hQ0, hQ1, hQmid⟩ := exists_binaryRR_decomp (R a₀) R1' h01' h1'0
  have hstep_rest (j : Fin m) :
      ∃ lo : PMF S,
        CloseTo (R (rest j)) (mix (expNegI ε₀ hε₀) (mix halfI Q0 Q1) lo)
          (ENNReal.ofReal (1 + Real.exp (-ε₀) / 2) * δ₀) := by
    set mid := mix halfI (R a₀) (R a₁)
    have hboth :
        hockeyStick (ENNReal.ofReal (Real.exp ε₀)) (R (rest j)) mid ≤ δ₀ ∧
        hockeyStick (ENNReal.ofReal (Real.exp ε₀)) mid (R (rest j)) ≤ δ₀ := by
      constructor <;>
        (rw [← mix_self halfI (R (rest j)), show mid = mix halfI (R a₀) (R a₁) from rfl, mix]
         exact hockeyStick_bind_mixture_le_of_le _ (coin halfI) _ _ fun b _ => by
           cases b <;> exact hhs trivial)
    obtain ⟨R'', hclose_r, _, hmidR''⟩ :=
      (hockeyStick_le_iff_exists_closeTo (R (rest j)) mid hε₀ δ₀).mp
        ⟨hboth.1, hboth.2.trans
          (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε₀)))⟩
    obtain ⟨lo, hlo⟩ := exists_mix_of_mul_le (expNegI ε₀ hε₀) R'' mid fun s => by
      have h1 := hmidR'' s
      have hmt := mid.apply_ne_top s
      have hrt := R''.apply_ne_top s
      change ENNReal.ofReal (Real.exp (-ε₀)) * mid s ≤ R'' s
      ennreal_to_real at h1 ⊢
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos ε₀)]
      exact h1
    refine ⟨lo, ?_⟩
    have hcl_mid : CloseTo mid (mix halfI Q0 Q1) (ENNReal.ofReal (1 / 2) * δ₀) := by
      rw [show mid = mix halfI (R a₀) (R a₁) from rfl, hQmid]
      simpa only [halfI, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
        closeTo_mix_right halfI (R a₀) (R a₁) R1' hclose1
    have hcl_lo : CloseTo R'' (mix (expNegI ε₀ hε₀) (mix halfI Q0 Q1) lo)
        (ENNReal.ofReal (Real.exp (-ε₀) / 2) * δ₀) := by
      rw [hlo]
      simpa only [← mul_assoc, expNegI, ← ENNReal.ofReal_mul (Real.exp_nonneg (-ε₀)),
        mul_one_div] using
        closeTo_mix_left (expNegI ε₀ hε₀) mid (mix halfI Q0 Q1) lo hcl_mid
    refine (hclose_r.trans hcl_lo).mono ?_
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]
  choose LO hLO using hstep_rest
  exact ⟨Q0, Q1, LO, hQ0 ▸ (CloseTo.refl _).mono zero_le,
    hQ1 ▸ hclose1.mono (le_mul_of_one_le_left'
      (ENNReal.one_le_ofReal.mpr (by linarith [Real.exp_pos (-ε₀)]))), hLO⟩

/-- **[FeldmanMcMillanTalwar2021, Theorem 3.8]** (privacy amplification by shuffling for adaptive
`(ε₀, δ₀)`-DP local randomizers): if every round `R hist` is `(ε₀, δ₀)`-DP over all pairs of
inputs (with `0 ≤ ε₀`), `0 < δ ≤ 1`, and `16 * log (2 / δ) ≤ exp (-ε₀) * n`, then
`adaptiveShuffle R` is `(ε, δ + (exp ε + 1) * (1 + exp (-ε₀) / 2) * n * δ₀)`-DP under
`HammingAdjacent`, where `ε = shuffleEpsilon n ε₀ δ`. -/
theorem differentiallyPrivate_adaptiveShuffle_approx {n : ℕ} {ε₀ δ : ℝ} {δ₀ : ℝ≥0∞}
    (hε₀ : 0 ≤ ε₀) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hthr : 16 * Real.log (2 / δ) ≤ Real.exp (-ε₀) * n)
    {R : List S → D → PMF S}
    (hR : ∀ hist, DifferentiallyPrivate (fun _ _ => True) (R hist) ε₀ δ₀) :
    DifferentiallyPrivate HammingAdjacent (adaptiveShuffle R (n := n))
      (shuffleEpsilon n ε₀ δ)
      (ENNReal.ofReal δ +
        (1 + ENNReal.ofReal (Real.exp (shuffleEpsilon n ε₀ δ))) *
          (n * (ENNReal.ofReal (1 + Real.exp (-ε₀) / 2) * δ₀))) := by
  intro x y hxy E
  by_cases heq : x = y
  · subst heq
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (shuffleEpsilon n ε₀ δ)) :=
      ENNReal.one_le_ofReal.mpr (Real.one_le_exp (shuffleEpsilon_nonneg n hε₀ δ))
    exact (le_mul_of_one_le_left' h1).trans le_self_add
  cases n with
  | zero => exact absurd (funext fun i => i.elim0) heq
  | succ m =>
      obtain ⟨ρ, a₀, a₁, rest, hxρ, hyρ⟩ := exists_cons_perm_of_hammingAdjacent hxy heq
      choose Q0 Q1 LO hcl0 hcl1 hcl_r using fun hist =>
        exists_approx_clone_decomp hε₀ (R hist) (hR hist) a₀ a₁ rest
      obtain ⟨Φ, hΦ0, hΦ1⟩ := exists_postprocessing_of_rrDecomp hε₀ Q0 Q1 LO
      have hclose (b : Bool) (z : Fin (m + 1) → D)
          (hz : z ∘ ρ = Fin.cons (if b then a₀ else a₁) rest) :
          CloseTo (adaptiveShuffle R z)
            ((uniformOfFintype (Equiv.Perm (Fin (m + 1)))).bind fun π =>
              runIndexed (fun h => mix (rrBias ε₀) (Q0 h) (Q1 h))
                (fun h => mix (rrBias ε₀) (Q1 h) (Q0 h))
                (fun h j => mix (expNegI ε₀ hε₀) (mix halfI (Q0 h) (Q1 h)) (LO h j))
                b π [] (List.finRange (m + 1)))
            ((m + 1 : ℕ) * (ENNReal.ofReal (1 + Real.exp (-ε₀) / 2) * δ₀)) := by
        rw [← adaptiveShuffle_comp_perm R z ρ, hz, adaptiveShuffle]
        refine CloseTo.bind_right _ fun π _ => ?_
        rw [runAdaptive, List.ofFn_eq_map,
          show List.map (Fin.cons (if b then a₀ else a₁) rest ∘ ⇑π) (List.finRange (m + 1)) =
            List.map (fun k => Fin.cons (α := fun _ => D) (if b then a₀ else a₁) rest (π k))
              (List.finRange (m + 1)) from rfl,
          runAdaptiveAux_eq_runIndexed R a₀ a₁ rest b π [] (List.finRange (m + 1))]
        simpa only [List.length_finRange] using
          closeTo_runIndexed _ _ _ _ _ _ b π hcl0 hcl1 hcl_r (List.finRange (m + 1)) []
      have hdp_pair : DifferentiallyPrivate (fun a b : Bool => a = true ∧ b = false)
          (fun b => (if b then cloneP m ε₀ hε₀ else cloneQ m ε₀ hε₀).bind Φ)
          (shuffleEpsilon (m + 1) ε₀ δ) (ENNReal.ofReal δ) := by
        rw [DifferentiallyPrivate.iff_hockeyStick_le]
        rintro _ _ ⟨rfl, rfl⟩
        exact (hockeyStick_bind_le _ _ _ Φ).trans
          (by simpa only [↓reduceIte, Bool.false_eq_true, Nat.add_sub_cancel] using
            hockeyStick_cloneP_cloneQ_le (n := m + 1) hε₀ hδ0 hδ1 hthr)
      exact (hdp_pair.of_closeTo (M' := fun b => adaptiveShuffle R (if b then x else y))
        fun b => match b with
          | false => hΦ1 ▸ hclose false y hyρ
          | true => hΦ0 ▸ hclose true x hxρ) ⟨rfl, rfl⟩ E

end ApproxLocalDP

/-! ### Non-vacuous concrete witnesses -/

/-- Concrete strict-amplification witness: shuffling `n = 120000` respondents running two-fair-coin
binary randomized response (`p = 3 / 4`, local budget `ε₀ = log 3`) at `δ = 1 / 4` satisfies valid
`(shuffleEpsilon 120000 (log 3) (1 / 4), 1 / 4)`-central DP with strict amplification
`shuffleEpsilon 120000 (log 3) (1 / 4) < log 3`. -/
private example :
    let p : I := ⟨(3 : ℝ) / 4, by norm_num, by norm_num⟩
    DifferentiallyPrivateWithValidBudget HammingAdjacent
        (shuffleReports (randomizedResponseLaw p) (n := 120000))
        (shuffleEpsilon 120000 (Real.log 3) (1 / 4)) (ENNReal.ofReal (1 / 4)) ∧
      shuffleEpsilon 120000 (Real.log 3) (1 / 4) < Real.log 3 := by
  let p : I := ⟨(3 : ℝ) / 4, by norm_num, by norm_num⟩
  have hp0 : 0 < (p : ℝ) := by norm_num [p]
  have hp1 : (p : ℝ) < 1 := by norm_num [p]
  have hlog3_pos : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hratio : |Real.log ((p : ℝ) / (1 - p))| = Real.log 3 := by
    have h3 : (p : ℝ) / (1 - p) = 3 := by norm_num [p]
    rw [h3, abs_of_nonneg hlog3_pos]
  have hlog8 : Real.log (2 / (1 / 4 : ℝ)) ≤ 3 :=
    Real.log_le_of_le_two_pow (by norm_num) (by norm_num : (2 / (1 / 4 : ℝ)) ≤ 2 ^ 3)
  have hlog16 : Real.log (4 / (1 / 4 : ℝ)) ≤ 4 :=
    Real.log_le_of_le_two_pow (by norm_num) (by norm_num : (4 / (1 / 4 : ℝ)) ≤ 2 ^ 4)
  have hexp_neg : Real.exp (-Real.log 3) = 1 / 3 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hthr : 16 * Real.log (2 / (1 / 4 : ℝ)) ≤ Real.exp (-Real.log 3) * (120000 : ℕ) := by
    rw [hexp_neg]
    push_cast
    linarith
  have hdp : DifferentiallyPrivate HammingAdjacent
      (shuffleReports (randomizedResponseLaw p) (n := 120000))
      (shuffleEpsilon 120000 (Real.log 3) (1 / 4)) (ENNReal.ofReal (1 / 4)) := by
    simpa only [hratio] using
      differentiallyPrivate_shuffleReports_randomizedResponseLaw (n := 120000) hp0 hp1
        (by norm_num) (by norm_num) (by rwa [hratio])
  refine ⟨⟨shuffleEpsilon_nonneg 120000 hlog3_pos _, ENNReal.ofReal_lt_one.mpr (by norm_num), hdp⟩,
    ?_⟩
  unfold shuffleEpsilon
  rw [Real.exp_log (by norm_num)]
  refine Real.log_lt_log ?_ ?_
  · positivity
  · have hsq : Real.sqrt (3 * Real.log (4 / (1 / 4 : ℝ))) / Real.sqrt (120000 : ℕ) ≤ 1 / 100 := by
      have hnum : Real.sqrt (3 * Real.log (4 / (1 / 4 : ℝ))) ≤ Real.sqrt 12 :=
        Real.sqrt_le_sqrt (by linarith)
      have hden : Real.sqrt (120000 : ℕ) = 100 * Real.sqrt 12 := by
        rw [show ((120000 : ℕ) : ℝ) = 100 ^ 2 * 12 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
      rw [hden, div_le_iff₀ (by positivity)]
      linarith
    push_cast at hsq ⊢
    rw [mul_div_assoc]
    linarith

/-- Boundary witness at `ε₀ = 0`: shuffling `n = 32` constant-output local randomizers at
`δ = 1 / 2` achieves zero amplified privacy loss `shuffleEpsilon 32 0 (1 / 2) = 0`. -/
private example :
    shuffleEpsilon 32 0 (1 / 2) = 0 ∧
      DifferentiallyPrivate HammingAdjacent
        (shuffleReports (fun _ : Bool => PMF.pure true) (n := 32))
        (shuffleEpsilon 32 0 (1 / 2)) (ENNReal.ofReal (1 / 2)) := by
  have hlog4 : Real.log (2 / (1 / 2 : ℝ)) ≤ 2 :=
    Real.log_le_of_le_two_pow (by norm_num) (by norm_num : (2 / (1 / 2 : ℝ)) ≤ 2 ^ 2)
  have hthr : 16 * Real.log (2 / (1 / 2 : ℝ)) ≤ Real.exp (-0) * (32 : ℕ) := by
    simp only [neg_zero, Real.exp_zero, one_mul]
    push_cast
    linarith
  refine ⟨shuffleEpsilon_zero 32 (1 / 2),
    differentiallyPrivate_shuffleReports (by norm_num) (by norm_num) hthr ?_⟩
  exact DifferentiallyPrivate.of_apply_le fun _ _ _ _ => by simp only [Real.exp_zero,
    ENNReal.ofReal_one, one_mul, le_rfl]

/-- Approximate-LDP witness (Theorem 3.8): shuffling `n = 32` respondents with `(0, 1 / 1000)`-LDP
adaptive randomizers at `δ = 1 / 2` gives valid `(0, 1 / 2 + 2 * (32 * (3 / 2 * 1 / 1000)))`-DP. -/
private example :
    let γ : I := ⟨(1 : ℝ) / 1000, by norm_num, by norm_num⟩
    let R : List Bool → Bool → PMF Bool := fun _ b => mix γ (PMF.pure b) (PMF.pure true)
    DifferentiallyPrivate HammingAdjacent (adaptiveShuffle R (n := 32))
      (shuffleEpsilon 32 0 (1 / 2))
      (ENNReal.ofReal (1 / 2) +
        (1 + ENNReal.ofReal (Real.exp (shuffleEpsilon 32 0 (1 / 2)))) *
          (32 * (ENNReal.ofReal (1 + Real.exp (-0) / 2) * ENNReal.ofReal (1 / 1000)))) := by
  let γ : I := ⟨(1 : ℝ) / 1000, by norm_num, by norm_num⟩
  have hlog4 : Real.log (2 / (1 / 2 : ℝ)) ≤ 2 :=
    Real.log_le_of_le_two_pow (by norm_num) (by norm_num : (2 / (1 / 2 : ℝ)) ≤ 2 ^ 2)
  have hthr : 16 * Real.log (2 / (1 / 2 : ℝ)) ≤ Real.exp (-0) * (32 : ℕ) := by
    simp only [neg_zero, Real.exp_zero, one_mul]
    push_cast
    linarith
  refine differentiallyPrivate_adaptiveShuffle_approx le_rfl (by norm_num) (by norm_num) hthr
    fun _ => (DifferentiallyPrivate.iff_hockeyStick_le).mpr fun a b _ => ?_
  rw [Real.exp_zero, ENNReal.ofReal_one]
  refine (hockeyStick_bind_mixture_le 1 (coin γ) _ _).trans ?_
  rw [tsum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, hockeyStick_self le_rfl, mul_zero, zero_add,
    coin_apply, γ]
  exact mul_le_of_le_one_right' ((hockeyStick_le_one 1 _ _).trans_eq rfl)

end Cslib.Privacy
