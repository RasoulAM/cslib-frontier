/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.BoundedRange
public import CslibFrontier.Privacy.DifferentialPrivacy.Hamming
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow

/-!
# Differentially private single and joint quantiles via the exponential mechanism

This module formalizes discrete-candidate differentially private quantile estimation via the
exponential mechanism under swap adjacency (`HammingAdjacent`), for both a single target quantile
and `m` simultaneous quantiles:

1. **Single private quantile (`privateQuantile`)**: given a finite dataset `x : ι → α`, a target
   quantile `q : ℝ`, and a finite nonempty set of candidate outputs `cand : R → α`, each candidate
   `r : R` is scored by `quantileUtility cand q x r = -|rankCount x (cand r) - q * |ι||`, where
   `rankCount x c = |{i | x i ≤ c}|`. Under `HammingAdjacent`, `quantileUtility` has pointwise
   sensitivity at most `1` (`pointwiseSensitivity_quantileUtility`,
   [GillenwaterJosephKulesza2021, §5.1, Lemma 7]). Running `exponentialMechanism` at sensitivity
   `1` yields pure `(ε, 0)`-DP (`differentiallyPrivate_privateQuantile`), `ε`-bounded-range privacy
   (`boundedRange_privateQuantile`), `(ε ^ 2 / 8)`-zCDP
   (`zeroConcentratedDP_privateQuantile`), and rank-error tail bounds
   (`privateQuantile_toOuterMeasure_rankError_ge_le`,
   `privateQuantile_toOuterMeasure_rankError_ge_le_beta`).

2. **Joint multi-quantile exponential mechanism (`jointPrivateQuantile`)**: the discrete-candidate
   analogue of `M_Q` (sampled by `JointExp` in [GillenwaterJosephKulesza2021, §3.1, Lemmas 3–4, and
   §4]). Given `m`
   target quantiles `q : Fin m → ℝ` (extended by `q₀ = 0` and `q_{m+1} = 1`), the output space is
   `OrderedCandidates cand m`, the subtype of nondecreasing `m`-tuples `o : Fin m → R`
   (`Monotone (fun j => cand (o j))`). Each data point `x i` falls into a unique half-open bin
   `intervalIndex (cand ∘ o) (x i) : Fin (m + 1)` (`intervalIndex_spec`), partitioning the dataset
   into `m + 1` counts `binCount` summing to `|ι|` (`sum_binCount`). The utility
   `jointQuantileUtility cand q x o = -∑ j, |binCount (cand ∘ o) x j - targetBinMass q |ι| j|` has
   pointwise sensitivity at most `2` under `HammingAdjacent` independent of `m`
   (`pointwiseSensitivity_jointQuantileUtility`, [GillenwaterJosephKulesza2021, Lemma 3]). Running
   `exponentialMechanism` at sensitivity `2` gives pure `(ε, 0)`-DP
   (`differentiallyPrivate_jointPrivateQuantile`, discrete-candidate analogue of
   [GillenwaterJosephKulesza2021, Lemma 4]), `ε`-bounded-range privacy
   (`boundedRange_jointPrivateQuantile`), `(ε ^ 2 / 8)`-zCDP
   (`zeroConcentratedDP_jointPrivateQuantile`), and a joint `ℓ₁` bin-count error bound scaling
   linearly in `m * log |R|` (`jointPrivateQuantile_toOuterMeasure_error_ge_le`,
   `jointPrivateQuantile_toOuterMeasure_error_ge_le_beta`, [GillenwaterJosephKulesza2021, §4,
   Lemma 6 and discussion]).

## Model scope and deviations from [GillenwaterJosephKulesza2021]

* Both mechanisms operate over an explicit finite nonempty candidate type `R` (`cand : R → α`)
  using discrete `PMF` exponential-mechanism laws rather than continuous Lebesgue densities over
  `[a, b]^m` with data clamped to `[a, b]`; accordingly, the extreme bins `0` and `m` are
  open-ended (`x i < cand (o 0)` and `cand (o (m - 1)) ≤ x i`), matching `[a, o₁)` and `[oₘ, b]`
  whenever data lie in `[a, b]`.
* The continuous-to-interval equivalence (`Lemma 5`), dynamic-programming FFT sampler and
  `O(m n log n + m² n)` time / `O(m² n)` space bounds (`Theorem 1`), and add-remove sensitivity
  refinement are not formalized here; sampling cost is not modelled.

## Main definitions

* `Cslib.Privacy.rankCount`, `Cslib.Privacy.quantileUtility`, `Cslib.Privacy.privateQuantile`:
  single-quantile rank count, utility score, and exponential mechanism.
* `Cslib.Privacy.OrderedCandidates`, `Cslib.Privacy.intervalIndex`, `Cslib.Privacy.binCount`,
  `Cslib.Privacy.targetBinMass`, `Cslib.Privacy.jointQuantileUtility`,
  `Cslib.Privacy.jointPrivateQuantile`: discrete-candidate joint multi-quantile exponential
  mechanism [GillenwaterJosephKulesza2021, §3.1].

## Main results

* `Cslib.Privacy.pointwiseSensitivity_quantileUtility`: sensitivity `1` of the single-quantile
  utility [GillenwaterJosephKulesza2021, Lemma 7].
* `Cslib.Privacy.differentiallyPrivate_privateQuantile`,
  `Cslib.Privacy.boundedRange_privateQuantile`,
  `Cslib.Privacy.zeroConcentratedDP_privateQuantile`: pure DP, bounded-range, and `(ε² / 8)`-zCDP
  of `privateQuantile`.
* `Cslib.Privacy.privateQuantile_toOuterMeasure_rankError_ge_le`,
  `Cslib.Privacy.privateQuantile_toOuterMeasure_rankError_ge_le_beta`: single-quantile rank-error
  tail bounds.
* `Cslib.Privacy.intervalIndex_spec`, `Cslib.Privacy.sum_binCount`: exact half-open interval
  partition of a dataset by a monotone candidate tuple.
* `Cslib.Privacy.pointwiseSensitivity_jointQuantileUtility`: `m`-independent sensitivity `2` of
  the joint multi-quantile utility [GillenwaterJosephKulesza2021, Lemma 3].
* `Cslib.Privacy.differentiallyPrivate_jointPrivateQuantile`,
  `Cslib.Privacy.boundedRange_jointPrivateQuantile`,
  `Cslib.Privacy.zeroConcentratedDP_jointPrivateQuantile`: pure DP, bounded-range, and
  `(ε² / 8)`-zCDP of `jointPrivateQuantile` [GillenwaterJosephKulesza2021, Lemma 4,
  discrete-candidate analogue].
* `Cslib.Privacy.jointPrivateQuantile_toOuterMeasure_error_ge_le`,
  `Cslib.Privacy.jointPrivateQuantile_toOuterMeasure_error_ge_le_beta`: joint `m * log |R|`
  bin-error tail bounds [GillenwaterJosephKulesza2021, §4].

## References

* [J. Gillenwater, M. Joseph, and A. Kulesza, *Differentially Private
  Quantiles*][GillenwaterJosephKulesza2021]
-/

open scoped ENNReal

public section

namespace Cslib.Privacy

section SingleQuantile

variable {ι α R : Type*}

/-- The number of records in dataset `x : ι → α` that are at most `c`. -/
@[expose] def rankCount [Fintype ι] [LinearOrder α] (x : ι → α) (c : α) : ℕ :=
  (Finset.univ.filter fun i : ι => x i ≤ c).card

/-- Single-quantile utility score `u(x, r) = -|rankCount x (cand r) - q * |ι||`
[GillenwaterJosephKulesza2021, §5.1, Lemma 7]. -/
@[expose] def quantileUtility [Fintype ι] [LinearOrder α] (cand : R → α) (q : ℝ)
    (x : ι → α) (r : R) : ℝ :=
  -|((rankCount x (cand r) : ℕ) : ℝ) - q * Fintype.card ι|

private theorem card_filter_le_add_one_of_hammingAdjacent [Fintype ι] (P : α → Prop)
    [DecidablePred P] {x y : ι → α} (hxy : HammingAdjacent x y) :
    (Finset.univ.filter fun i : ι => P (x i)).card ≤
      (Finset.univ.filter fun i : ι => P (y i)).card + 1 := by
  classical
  by_cases heq : x = y
  · subst heq
    exact Nat.le_succ _
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp heq
  have hsub : (Finset.univ.filter fun i : ι => P (x i)) ⊆
      insert i₀ (Finset.univ.filter fun i : ι => P (y i)) := fun i hi => by
    rcases eq_or_ne i i₀ with rfl | hne
    · exact Finset.mem_insert_self i _
    · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩)
      rw [← hxy.eq_of_ne hi₀ hne]
      exact (Finset.mem_filter.mp hi).2
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le i₀ _)

/-- Changing one row changes `rankCount x c` by at most `1`. -/
theorem rankCount_le_add_one_of_hammingAdjacent [Fintype ι] [LinearOrder α] {x y : ι → α}
    (hxy : HammingAdjacent x y) (c : α) : rankCount x c ≤ rankCount y c + 1 :=
  card_filter_le_add_one_of_hammingAdjacent (fun a => a ≤ c) hxy

/-- **Sensitivity of the single-quantile utility** [GillenwaterJosephKulesza2021, §5.1, Lemma 7]:
under `HammingAdjacent`, `quantileUtility cand q` has pointwise sensitivity at most `1`. -/
theorem pointwiseSensitivity_quantileUtility [Fintype ι] [LinearOrder α] (cand : R → α) (q : ℝ) :
    PointwiseSensitivity (HammingAdjacent (ι := ι)) (quantileUtility cand q) 1 := by
  intro x y hxy r
  have h1 : (rankCount x (cand r) : ℝ) ≤ (rankCount y (cand r) : ℝ) + 1 := by
    exact_mod_cast rankCount_le_add_one_of_hammingAdjacent hxy (cand r)
  have h2 : (rankCount y (cand r) : ℝ) ≤ (rankCount x (cand r) : ℝ) + 1 := by
    exact_mod_cast rankCount_le_add_one_of_hammingAdjacent hxy.symm (cand r)
  have hdiff : |(rankCount x (cand r) : ℝ) - (rankCount y (cand r) : ℝ)| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  dsimp only [quantileUtility]
  rw [show -|(rankCount x (cand r) : ℝ) - q * Fintype.card ι| -
      -|((rankCount y (cand r) : ℕ) : ℝ) - q * Fintype.card ι| =
      |((rankCount y (cand r) : ℕ) : ℝ) - q * Fintype.card ι| -
      |((rankCount x (cand r) : ℕ) : ℝ) - q * Fintype.card ι| by ring]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  simpa only [sub_sub_sub_cancel_right, abs_sub_comm] using hdiff

/-- The single private quantile mechanism over a finite nonempty candidate set `cand : R → α`:
an instance of `exponentialMechanism` with utility `quantileUtility cand q` and sensitivity `1`. -/
noncomputable def privateQuantile [Fintype ι] [LinearOrder α] [Fintype R] [Nonempty R]
    (cand : R → α) (q ε : ℝ) (x : ι → α) : PMF R :=
  exponentialMechanism (quantileUtility cand q) 1 ε x

/-- Defining equation for `privateQuantile` in terms of `exponentialMechanism`. -/
theorem privateQuantile_eq_exponentialMechanism [Fintype ι] [LinearOrder α] [Fintype R]
    [Nonempty R] (cand : R → α) (q ε : ℝ) (x : ι → α) :
    privateQuantile cand q ε x = exponentialMechanism (quantileUtility cand q) 1 ε x := by
  simp only [privateQuantile]

/-- `privateQuantile cand q ε` is `ε`-bounded-range under `HammingAdjacent` for `0 ≤ ε`. -/
theorem boundedRange_privateQuantile [Fintype ι] [LinearOrder α] [Fintype R] [Nonempty R]
    (cand : R → α) (q : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    BoundedRange (HammingAdjacent (ι := ι)) (privateQuantile cand q ε) ε :=
  boundedRange_exponentialMechanism one_pos hε (pointwiseSensitivity_quantileUtility cand q)

/-- `privateQuantile cand q ε` is `(ε, 0)`-differentially private under `HammingAdjacent` for
`0 ≤ ε`. -/
theorem differentiallyPrivate_privateQuantile [Fintype ι] [LinearOrder α] [Fintype R] [Nonempty R]
    (cand : R → α) (q : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    DifferentiallyPrivate (HammingAdjacent (ι := ι)) (privateQuantile cand q ε) ε 0 :=
  (boundedRange_privateQuantile cand q hε).differentiallyPrivate

/-- `privateQuantile cand q ε` satisfies `(ε ^ 2 / 8)`-zCDP under `HammingAdjacent` for
`0 ≤ ε`. -/
theorem zeroConcentratedDP_privateQuantile [Fintype ι] [LinearOrder α] [Fintype R] [Nonempty R]
    (cand : R → α) (q : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ZeroConcentratedDP (HammingAdjacent (ι := ι)) (privateQuantile cand q ε) (ε ^ 2 / 8) :=
  (boundedRange_privateQuantile cand q hε).zeroConcentratedDP

/-- **Single-quantile rank-error tail bound**: if some candidate `r₀` achieves rank error at most
`γ`, then for `0 < ε` and any `t : ℝ`, `privateQuantile cand q ε x` outputs a candidate with rank
error at least `γ + (2 / ε) * (log |R| + t)` with probability at most `exp (-t)`. -/
theorem privateQuantile_toOuterMeasure_rankError_ge_le [Fintype ι] [LinearOrder α] [Fintype R]
    [Nonempty R] (cand : R → α) (q : ℝ) {ε γ : ℝ} (hε : 0 < ε) (x : ι → α)
    (hγ : ∃ r₀ : R, |(rankCount x (cand r₀) : ℝ) - q * Fintype.card ι| ≤ γ) (t : ℝ) :
    (privateQuantile cand q ε x).toOuterMeasure
        {r : R | γ + 2 / ε * (Real.log (Fintype.card R) + t) ≤
          |(rankCount x (cand r) : ℝ) - q * Fintype.card ι|} ≤
      ENNReal.ofReal (Real.exp (-t)) := by
  obtain ⟨r₀, hr₀⟩ := hγ
  have hopt : -γ ≤ optUtility (quantileUtility cand q) x :=
    (neg_le_neg hr₀).trans (le_optUtility (quantileUtility cand q) x r₀)
  rw [privateQuantile_eq_exponentialMechanism]
  refine (MeasureTheory.measure_mono fun r hr => ?_).trans
    (exponentialMechanism_toOuterMeasure_utility_le_opt_sub_log_card
      (u := quantileUtility cand q) one_pos hε x t)
  change quantileUtility cand q x r ≤
    optUtility (quantileUtility cand q) x - 2 * 1 / ε * (Real.log (Fintype.card R) + t)
  change γ + 2 / ε * (Real.log (Fintype.card R) + t) ≤
    |(rankCount x (cand r) : ℝ) - q * Fintype.card ι| at hr
  dsimp only [quantileUtility]
  linarith

/-- **Failure-probability `β` rank-error bound for `privateQuantile`**: if some candidate achieves
rank error at most `γ`, then for `0 < ε` and `0 < β`, the output has rank error strictly below
`γ + (2 / ε) * log (|R| / β)` except with probability at most `ofReal β`. -/
theorem privateQuantile_toOuterMeasure_rankError_ge_le_beta [Fintype ι] [LinearOrder α]
    [Fintype R] [Nonempty R] (cand : R → α) (q : ℝ) {ε γ β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (x : ι → α) (hγ : ∃ r₀ : R, |(rankCount x (cand r₀) : ℝ) - q * Fintype.card ι| ≤ γ) :
    (privateQuantile cand q ε x).toOuterMeasure
        {r : R | γ + 2 / ε * Real.log (Fintype.card R / β) ≤
          |(rankCount x (cand r) : ℝ) - q * Fintype.card ι|} ≤
      ENNReal.ofReal β := by
  have hR : (0 : ℝ) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
  have hlog : Real.log (Fintype.card R) + Real.log (1 / β) = Real.log (Fintype.card R / β) := by
    rw [← Real.log_mul hR.ne' (one_div_pos.mpr hβ).ne', mul_one_div]
  have h := privateQuantile_toOuterMeasure_rankError_ge_le cand q hε x hγ (Real.log (1 / β))
  rw [hlog] at h
  refine h.trans_eq ?_
  rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hβ), one_div, inv_inv]

end SingleQuantile

section JointQuantiles

variable {ι α R : Type*}

/-- The subtype of nondecreasing `m`-tuples of candidates from `R` under `cand : R → α`, the
discrete output space of `jointPrivateQuantile` [GillenwaterJosephKulesza2021, §3.1]. -/
abbrev OrderedCandidates [Preorder α] (cand : R → α) (m : ℕ) :=
  { o : Fin m → R // Monotone fun j => cand (o j) }

instance OrderedCandidates.instNonempty [Preorder α] [Nonempty R] (cand : R → α) (m : ℕ) :
    Nonempty (OrderedCandidates cand m) :=
  ⟨⟨fun _ => Classical.arbitrary R, fun _ _ _ => le_rfl⟩⟩

/-- There are at most `|R| ^ m` nondecreasing `m`-tuples of candidates from `R`. -/
theorem card_orderedCandidates_le [Preorder α] [Fintype R] (cand : R → α) (m : ℕ)
    [Fintype (OrderedCandidates cand m)] :
    Fintype.card (OrderedCandidates cand m) ≤ Fintype.card R ^ m := by
  calc Fintype.card (OrderedCandidates cand m)
      ≤ Fintype.card (Fin m → R) := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    _ = Fintype.card R ^ m := by simp

/-- The index `j : Fin (m + 1)` of the half-open interval induced by a nondecreasing tuple
`o : Fin m → α` containing `v : α`: namely the number of entries `o k ≤ v`. -/
@[expose] def intervalIndex [LinearOrder α] {m : ℕ} (o : Fin m → α) (v : α) : Fin (m + 1) :=
  ⟨(Finset.univ.filter fun k : Fin m => o k ≤ v).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m))⟩

/-- **Exact half-open interval characterization**: for a monotone threshold tuple `o : Fin m → α`,
`intervalIndex o v = j` if and only if `o k ≤ v` for every `k < j` and `v < o k` for every
`j ≤ k` (corresponding to `v ∈ [o_{j-1}, o_j)` with `o_{-1} = -∞` and `o_m = +∞`). -/
theorem intervalIndex_spec [LinearOrder α] {m : ℕ} {o : Fin m → α} (ho : Monotone o)
    (v : α) (j : Fin (m + 1)) :
    intervalIndex o v = j ↔
      (∀ k : Fin m, k.val < j.val → o k ≤ v) ∧ (∀ k : Fin m, j.val ≤ k.val → v < o k) := by
  set S := Finset.univ.filter fun k : Fin m => o k ≤ v
  constructor
  · intro h
    have hcard : S.card = j.val := congrArg Fin.val h
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · by_contra hlt
      push Not at hlt
      have hsub : S ⊆ Finset.univ.filter fun l : Fin m => l.val < k.val := by
        intro l hl
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ l, ?_⟩
        by_contra hge
        push Not at hge
        have hokl : o k ≤ o l := ho hge
        exact (hlt.trans_le hokl).not_ge (Finset.mem_filter.mp hl).2
      have hle : S.card ≤ k.val := by
        refine (Finset.card_le_card hsub).trans ?_
        have himg : (Finset.univ.filter fun l : Fin m => l.val < k.val).image Fin.val ⊆
            Finset.range k.val := fun n hn => by
          obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hn
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hl).2
        rw [← Finset.card_image_of_injective _ Fin.val_injective]
        exact (Finset.card_le_card himg).trans_eq (Finset.card_range k.val)
      omega
    · by_contra hle
      push Not at hle
      have hsub : (Finset.univ.filter fun l : Fin m => l.val ≤ k.val) ⊆ S := by
        intro l hl
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ l, ?_⟩
        exact (ho (Finset.mem_filter.mp hl).2).trans hle
      have hge : k.val + 1 ≤ S.card := by
        have hrange : Finset.range (k.val + 1) ⊆
            (Finset.univ.filter fun l : Fin m => l.val ≤ k.val).image Fin.val := fun n hn => by
          have hnk : n ≤ k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
          refine Finset.mem_image.mpr ⟨⟨n, lt_of_le_of_lt hnk k.isLt⟩, ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnk⟩
        have h1 := (Finset.card_range (k.val + 1)).symm.trans_le (Finset.card_le_card hrange)
        rw [Finset.card_image_of_injective _ Fin.val_injective] at h1
        exact h1.trans (Finset.card_le_card hsub)
      omega
  · rintro ⟨hlo, hhi⟩
    apply Fin.ext
    change S.card = j.val
    have hS : S = Finset.univ.filter fun k : Fin m => k.val < j.val := by
      ext k
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => by_contra fun hge => (hhi k (not_lt.mp hge)).not_ge h, hlo k⟩
    rw [hS, ← Finset.card_image_of_injective _ Fin.val_injective]
    have himg : (Finset.univ.filter fun k : Fin m => k.val < j.val).image Fin.val =
        Finset.range j.val := by
      ext n
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨fun ⟨k, hk, hkn⟩ => hkn ▸ hk,
        fun hn => ⟨⟨n, lt_of_lt_of_le hn (Nat.le_of_lt_succ j.isLt)⟩, hn, rfl⟩⟩
    rw [himg, Finset.card_range]

/-- Number of records in dataset `x : ι → α` falling into interval `j : Fin (m + 1)` induced by
`o : Fin m → α`. -/
@[expose] def binCount [Fintype ι] [LinearOrder α] {m : ℕ} (o : Fin m → α) (x : ι → α)
    (j : Fin (m + 1)) : ℕ :=
  (Finset.univ.filter fun i : ι => intervalIndex o (x i) = j).card

/-- The `m + 1` interval bin counts partition the dataset `x : ι → α`. -/
theorem sum_binCount [Fintype ι] [LinearOrder α] {m : ℕ} (o : Fin m → α) (x : ι → α) :
    ∑ j : Fin (m + 1), binCount o x j = Fintype.card ι := by
  classical
  simp only [binCount]
  rw [← Finset.card_biUnion]
  · congr 1
    ext i
    simp
  · intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ => hne ?_
    exact (Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2

/-- Extended quantile grid `0 = q₀, q₁, …, qₘ, q_{m+1} = 1` used to define expected interval
masses [GillenwaterJosephKulesza2021, §3.1]. -/
@[expose] def quantileBoundary {m : ℕ} (q : Fin m → ℝ) (j : Fin (m + 2)) : ℝ :=
  if h0 : j.val = 0 then 0
  else if hm : j.val ≤ m then q ⟨j.val - 1, by omega⟩
  else 1

/-- Target number of points `n_j = (q_j - q_{j-1}) * n` in interval `j : Fin (m + 1)`
[GillenwaterJosephKulesza2021, §3.1]. -/
@[expose] def targetBinMass {m : ℕ} (q : Fin m → ℝ) (n : ℕ) (j : Fin (m + 1)) : ℝ :=
  (quantileBoundary q j.succ - quantileBoundary q j.castSucc) * n

/-- Joint multi-quantile utility score
`u_Q(x, o) = -∑_{j : Fin (m + 1)} |binCount (cand ∘ o) x j - n_j|`
[GillenwaterJosephKulesza2021, §3.1]. -/
@[expose] def jointQuantileUtility [Fintype ι] [LinearOrder α] {m : ℕ} (cand : R → α)
    (q : Fin m → ℝ) (x : ι → α) (o : OrderedCandidates cand m) : ℝ :=
  -∑ j : Fin (m + 1),
    |((binCount (fun k => cand (o.val k)) x j : ℕ) : ℝ) - targetBinMass q (Fintype.card ι) j|

/-- Changing one row changes `binCount o x j` by at most `1`. -/
theorem binCount_le_add_one_of_hammingAdjacent [Fintype ι] [LinearOrder α] {m : ℕ}
    (o : Fin m → α) {x y : ι → α} (hxy : HammingAdjacent x y) (j : Fin (m + 1)) :
    binCount o x j ≤ binCount o y j + 1 :=
  card_filter_le_add_one_of_hammingAdjacent (fun a => intervalIndex o a = j) hxy

/-- **Sensitivity of `jointQuantileUtility`** [GillenwaterJosephKulesza2021, §3.1, Lemma 3]:
under `HammingAdjacent`, `jointQuantileUtility cand q` has pointwise sensitivity at most `2`,
independent of the number of quantiles `m`. -/
theorem pointwiseSensitivity_jointQuantileUtility [Fintype ι] [LinearOrder α] {m : ℕ}
    (cand : R → α) (q : Fin m → ℝ) :
    PointwiseSensitivity (HammingAdjacent (ι := ι)) (jointQuantileUtility cand q) 2 := by
  classical
  intro x y hxy o
  by_cases heq : x = y
  · subst heq
    simp
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp heq
  set f : Fin m → α := fun k => cand (o.val k)
  set jx : Fin (m + 1) := intervalIndex f (x i₀)
  set jy : Fin (m + 1) := intervalIndex f (y i₀)
  have hbin_eq : ∀ j : Fin (m + 1), j ≠ jx → j ≠ jy → binCount f x j = binCount f y j := by
    intro j hjx hjy
    simp only [binCount]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases eq_or_ne i i₀ with rfl | hne
    · exact ⟨fun h => absurd h.symm hjx, fun h => absurd h.symm hjy⟩
    · rw [hxy.eq_of_ne hi₀ hne]
  have hbin_step : ∀ j : Fin (m + 1), |(binCount f x j : ℝ) - (binCount f y j : ℝ)| ≤ 1 := by
    intro j
    have h1 : (binCount f x j : ℝ) ≤ (binCount f y j : ℝ) + 1 := by
      exact_mod_cast binCount_le_add_one_of_hammingAdjacent f hxy j
    have h2 : (binCount f y j : ℝ) ≤ (binCount f x j : ℝ) + 1 := by
      exact_mod_cast binCount_le_add_one_of_hammingAdjacent f hxy.symm j
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  dsimp only [jointQuantileUtility]
  rw [show -(∑ j : Fin (m + 1), |(binCount f x j : ℝ) - targetBinMass q (Fintype.card ι) j|) -
      -(∑ j : Fin (m + 1), |(binCount f y j : ℝ) - targetBinMass q (Fintype.card ι) j|) =
      ∑ j : Fin (m + 1),
        (|(binCount f y j : ℝ) - targetBinMass q (Fintype.card ι) j| -
          |(binCount f x j : ℝ) - targetBinMass q (Fintype.card ι) j|) by
    rw [Finset.sum_sub_distrib]
    ring]
  calc |∑ j : Fin (m + 1),
          (|(binCount f y j : ℝ) - targetBinMass q (Fintype.card ι) j| -
            |(binCount f x j : ℝ) - targetBinMass q (Fintype.card ι) j|)|
      ≤ ∑ j : Fin (m + 1),
          abs (|(binCount f y j : ℝ) - targetBinMass q (Fintype.card ι) j| -
            |(binCount f x j : ℝ) - targetBinMass q (Fintype.card ι) j|) :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (m + 1), |(binCount f x j : ℝ) - (binCount f y j : ℝ)| := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
        simpa only [sub_sub_sub_cancel_right, abs_sub_comm] using le_rfl
    _ = ∑ j ∈ ({jx, jy} : Finset (Fin (m + 1))),
          |(binCount f x j : ℝ) - (binCount f y j : ℝ)| := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        rw [hbin_eq j hj.1 hj.2, sub_self, abs_zero]
    _ ≤ ∑ _j ∈ ({jx, jy} : Finset (Fin (m + 1))), (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => hbin_step j
    _ ≤ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast Finset.card_le_two (a := jx) (b := jy)

/-- The discrete-candidate joint multi-quantile exponential mechanism (discrete-candidate analogue
of `M_Q`, sampled by `JointExp` in [GillenwaterJosephKulesza2021, §3.1]): runs
`exponentialMechanism` over `OrderedCandidates cand m` with utility `jointQuantileUtility cand q`
and sensitivity `2`. -/
noncomputable def jointPrivateQuantile [Fintype ι] [LinearOrder α] [Fintype R] [Nonempty R]
    {m : ℕ} (cand : R → α) (q : Fin m → ℝ) (ε : ℝ)
    (x : ι → α) : PMF (OrderedCandidates cand m) :=
  exponentialMechanism (jointQuantileUtility cand q) 2 ε x

/-- Defining equation for `jointPrivateQuantile` in terms of `exponentialMechanism`. -/
theorem jointPrivateQuantile_eq_exponentialMechanism [Fintype ι] [LinearOrder α] [Fintype R]
    [Nonempty R] {m : ℕ} (cand : R → α) (q : Fin m → ℝ) (ε : ℝ) (x : ι → α) :
    jointPrivateQuantile cand q ε x =
      exponentialMechanism (jointQuantileUtility cand q) 2 ε x := by
  simp only [jointPrivateQuantile]

/-- `jointPrivateQuantile cand q ε` is `ε`-bounded-range under `HammingAdjacent` for `0 ≤ ε`. -/
theorem boundedRange_jointPrivateQuantile [Fintype ι] [LinearOrder α] [Fintype R] [Nonempty R]
    {m : ℕ} (cand : R → α) (q : Fin m → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    BoundedRange (HammingAdjacent (ι := ι)) (jointPrivateQuantile cand q ε) ε :=
  boundedRange_exponentialMechanism zero_lt_two hε
    (pointwiseSensitivity_jointQuantileUtility cand q)

/-- **Pure differential privacy of `jointPrivateQuantile`** (discrete-candidate analogue of
[GillenwaterJosephKulesza2021, §3.1, Lemma 4]): for `0 ≤ ε`, `jointPrivateQuantile cand q ε` is
`(ε, 0)`-DP under `HammingAdjacent`, independent of `m`. -/
theorem differentiallyPrivate_jointPrivateQuantile [Fintype ι] [LinearOrder α] [Fintype R]
    [Nonempty R] {m : ℕ} (cand : R → α) (q : Fin m → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    DifferentiallyPrivate (HammingAdjacent (ι := ι)) (jointPrivateQuantile cand q ε) ε 0 :=
  (boundedRange_jointPrivateQuantile cand q hε).differentiallyPrivate

/-- **`(ε² / 8)`-zCDP of `jointPrivateQuantile`**: for `0 ≤ ε`, `jointPrivateQuantile cand q ε`
satisfies `(ε ^ 2 / 8)`-zCDP under `HammingAdjacent`, independent of `m`. -/
theorem zeroConcentratedDP_jointPrivateQuantile [Fintype ι] [LinearOrder α] [Fintype R]
    [Nonempty R] {m : ℕ} (cand : R → α) (q : Fin m → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ZeroConcentratedDP (HammingAdjacent (ι := ι)) (jointPrivateQuantile cand q ε) (ε ^ 2 / 8) :=
  (boundedRange_jointPrivateQuantile cand q hε).zeroConcentratedDP

/-- **Joint multi-quantile `ℓ₁` bin-error tail bound** ([GillenwaterJosephKulesza2021, §4,
Lemma 6 and discussion]): if some ordered candidate tuple achieves total `ℓ₁` bin error at most
`γ`, then for `0 < ε` and any `t : ℝ`, `jointPrivateQuantile cand q ε x` incurs total `ℓ₁` bin
error at least `γ + (4 / ε) * (m * log |R| + t)` with probability at most `exp (-t)`. -/
theorem jointPrivateQuantile_toOuterMeasure_error_ge_le [Fintype ι] [LinearOrder α] [Fintype R]
    [Nonempty R] {m : ℕ} (cand : R → α) (q : Fin m → ℝ) {ε γ : ℝ} (hε : 0 < ε) (x : ι → α)
    (hγ : ∃ o₀ : OrderedCandidates cand m, -jointQuantileUtility cand q x o₀ ≤ γ) (t : ℝ) :
    (jointPrivateQuantile cand q ε x).toOuterMeasure
        {o : OrderedCandidates cand m |
          γ + 4 / ε * (m * Real.log (Fintype.card R) + t) ≤
            -jointQuantileUtility cand q x o} ≤
      ENNReal.ofReal (Real.exp (-t)) := by
  obtain ⟨o₀, ho₀⟩ := hγ
  have hopt : -γ ≤ optUtility (jointQuantileUtility cand q) x :=
    (neg_le.mp ho₀).trans (le_optUtility (jointQuantileUtility cand q) x o₀)
  have hlog :
      Real.log (Fintype.card (OrderedCandidates cand m)) ≤ m * Real.log (Fintype.card R) := by
    have hcard : (Fintype.card (OrderedCandidates cand m) : ℝ) ≤ (Fintype.card R : ℝ) ^ m := by
      exact_mod_cast card_orderedCandidates_le cand m
    have hpos : (0 : ℝ) < Fintype.card (OrderedCandidates cand m) :=
      Nat.cast_pos.mpr Fintype.card_pos
    exact (Real.log_le_log hpos hcard).trans_eq (Real.log_pow _ m)
  rw [jointPrivateQuantile_eq_exponentialMechanism]
  refine (MeasureTheory.measure_mono fun o ho => ?_).trans
    (exponentialMechanism_toOuterMeasure_utility_le_opt_sub_log_card
      (u := jointQuantileUtility cand q) zero_lt_two hε x t)
  change jointQuantileUtility cand q x o ≤
    optUtility (jointQuantileUtility cand q) x -
      2 * 2 / ε * (Real.log (Fintype.card (OrderedCandidates cand m)) + t)
  change γ + 4 / ε * (m * Real.log (Fintype.card R) + t) ≤ -jointQuantileUtility cand q x o at ho
  have hcoef : 0 ≤ 4 / ε := by positivity
  have hmul : 4 / ε * (Real.log (Fintype.card (OrderedCandidates cand m)) + t) ≤
      4 / ε * (m * Real.log (Fintype.card R) + t) :=
    mul_le_mul_of_nonneg_left (by linarith) hcoef
  have h22 : (2 : ℝ) * 2 / ε = 4 / ε := by ring
  linarith

/-- **Failure-probability `β` form of joint multi-quantile error**: if some ordered candidate tuple
achieves total `ℓ₁` bin error at most `γ`, then for `0 < ε` and `0 < β`,
`jointPrivateQuantile cand q ε x` has total `ℓ₁` bin error strictly below
`γ + (4 / ε) * (m * log |R| + log (1 / β))` except with probability at most `ofReal β`. -/
theorem jointPrivateQuantile_toOuterMeasure_error_ge_le_beta [Fintype ι] [LinearOrder α]
    [Fintype R] [Nonempty R] {m : ℕ} (cand : R → α) (q : Fin m → ℝ) {ε γ β : ℝ} (hε : 0 < ε)
    (hβ : 0 < β) (x : ι → α)
    (hγ : ∃ o₀ : OrderedCandidates cand m, -jointQuantileUtility cand q x o₀ ≤ γ) :
    (jointPrivateQuantile cand q ε x).toOuterMeasure
        {o : OrderedCandidates cand m |
          γ + 4 / ε * (m * Real.log (Fintype.card R) + Real.log (1 / β)) ≤
            -jointQuantileUtility cand q x o} ≤
      ENNReal.ofReal β := by
  have h := jointPrivateQuantile_toOuterMeasure_error_ge_le cand q hε x hγ (Real.log (1 / β))
  refine h.trans_eq ?_
  rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hβ), one_div, inv_inv]

end JointQuantiles

/-! ### Non-vacuous concrete witnesses -/

/-- Concrete single-quantile witness: median (`q = 1 / 2`) on the 4-point dataset `(1, 2, 3, 4)`
over candidates `{1, 2, 3, 4}` at `ε = 8` satisfies `(8, 0)`-DP, `8`-zCDP, and `γ = 0` rank-error
tail `≤ 1 / 2` on a genuinely nonempty failure event (witnessed by candidate index `0` of value `1`,
whose rank error is `1 > 2 / 8 * log 8`). -/
private example :
    let cand : Fin 4 → ℝ := fun r => (r.val : ℝ) + 1
    let x : Fin 4 → ℝ := fun i => (i.val : ℝ) + 1
    let bad : Set (Fin 4) :=
      {r : Fin 4 | 2 / 8 * Real.log (4 / (1 / 2)) ≤ |(rankCount x (cand r) : ℝ) - 1 / 2 * 4|}
    DifferentiallyPrivate HammingAdjacent (privateQuantile (ι := Fin 4) cand (1 / 2) 8) 8 0 ∧
      ZeroConcentratedDP HammingAdjacent (privateQuantile (ι := Fin 4) cand (1 / 2) 8) 8 ∧
      (0 : Fin 4) ∈ bad ∧
      (privateQuantile cand (1 / 2) 8 x).toOuterMeasure bad ≤ ENNReal.ofReal (1 / 2) := by
  intro cand x bad
  refine ⟨differentiallyPrivate_privateQuantile cand (1 / 2) (by norm_num), ?_, ?_, ?_⟩
  · simpa only [show (8 : ℝ) ^ 2 / 8 = 8 by norm_num] using
      zeroConcentratedDP_privateQuantile (ι := Fin 4) cand (1 / 2) (by norm_num : (0 : ℝ) ≤ 8)
  · have hrc0 : rankCount x (cand 0) = 1 := by
      have hset : (Finset.univ.filter fun i : Fin 4 => x i ≤ cand 0) = {0} := by
        ext i
        fin_cases i <;> simp [x, cand]
      simp [rankCount, hset]
    have hlog8 : Real.log 8 ≤ 3 := by
      simpa only [Nat.cast_ofNat] using
        Real.log_le_of_le_two_pow (x := (8 : ℝ)) (k := 3) (by norm_num) (by norm_num)
    change 2 / 8 * Real.log (4 / (1 / 2)) ≤ |(rankCount x (cand 0) : ℝ) - 1 / 2 * 4|
    rw [hrc0, show (4 : ℝ) / (1 / 2) = 8 by norm_num]
    norm_num
    linarith
  · have hγ : ∃ r₀ : Fin 4, |(rankCount x (cand r₀) : ℝ) - 1 / 2 * Fintype.card (Fin 4)| ≤ 0 := by
      refine ⟨1, ?_⟩
      have hrc : rankCount x (cand 1) = 2 := by
        have hset : (Finset.univ.filter fun i : Fin 4 => x i ≤ cand 1) = {0, 1} := by
          ext i
          fin_cases i <;> simp [x, cand]
        simp [rankCount, hset]
      rw [hrc]
      norm_num
    simpa only [bad, zero_add, Fintype.card_fin, Nat.cast_ofNat] using
      privateQuantile_toOuterMeasure_rankError_ge_le_beta cand (1 / 2) (ε := 8) (γ := 0)
        (β := 1 / 2) (by norm_num) (by norm_num) x hγ

/-- Concrete joint 2-quantile witness: tertiles (`q = (1 / 3, 2 / 3)`) on the 3-point dataset
`(0, 1, 2)` over candidates `{0, 1, 2}` at `ε = 10` satisfy `(10, 0)`-DP, `(25 / 2)`-zCDP, and
`γ = 0` joint bin-error tail `≤ 1 / 2` on a genuinely nonempty failure event (witnessed by the
constant tuple `(0, 0)`, whose total `ℓ₁` bin error is `4 > 4 / 10 * (2 * log 3 + log 2)`). -/
private example :
    let cand : Fin 3 → ℝ := fun r => (r.val : ℝ)
    let q : Fin 2 → ℝ := fun j => if j.val = 0 then 1 / 3 else 2 / 3
    let x : Fin 3 → ℝ := fun i => (i.val : ℝ)
    let bad : Set (OrderedCandidates cand 2) :=
      {o : OrderedCandidates cand 2 |
        4 / 10 * (2 * Real.log 3 + Real.log 2) ≤ -jointQuantileUtility cand q x o}
    DifferentiallyPrivate HammingAdjacent (jointPrivateQuantile (ι := Fin 3) cand q 10) 10 0 ∧
      ZeroConcentratedDP HammingAdjacent (jointPrivateQuantile (ι := Fin 3) cand q 10) (25 / 2) ∧
      (⟨fun _ => (0 : Fin 3), fun _ _ _ => le_rfl⟩ : OrderedCandidates cand 2) ∈ bad ∧
      (jointPrivateQuantile cand q 10 x).toOuterMeasure bad ≤ ENNReal.ofReal (1 / 2) := by
  intro cand q x bad
  have hmass : ∀ j : Fin 3, targetBinMass q 3 j = 1 := by
    intro j
    fin_cases j <;> simp [targetBinMass, quantileBoundary, q] <;> norm_num
  refine ⟨differentiallyPrivate_jointPrivateQuantile cand q (by norm_num), ?_, ?_, ?_⟩
  · simpa only [show (10 : ℝ) ^ 2 / 8 = 25 / 2 by norm_num] using
      zeroConcentratedDP_jointPrivateQuantile (ι := Fin 3) cand q (by norm_num : (0 : ℝ) ≤ 10)
  · let obad : OrderedCandidates cand 2 := ⟨fun _ => (0 : Fin 3), fun _ _ _ => le_rfl⟩
    have hidx_bad : ∀ i : Fin 3, intervalIndex (fun k => cand (obad.val k)) (x i) = 2 := by
      intro i
      apply Fin.ext
      have hset : (Finset.univ.filter fun k : Fin 2 => cand (obad.val k) ≤ x i) = Finset.univ := by
        ext k
        fin_cases i <;> fin_cases k <;> simp [cand, obad, x]
      simp [intervalIndex, hset]
    have herr : -jointQuantileUtility cand q x obad = 4 := by
      rw [jointQuantileUtility, neg_neg, Fin.sum_univ_three]
      simp only [Fintype.card_fin, binCount, hidx_bad, hmass]
      norm_num
    have hlog18 : 2 * Real.log 3 + Real.log 2 ≤ 5 := by
      have hsq : (2 : ℝ) * Real.log 3 = Real.log (3 ^ 2) := by
        rw [Real.log_pow]
        norm_num
      have hcomb : 2 * Real.log 3 + Real.log 2 = Real.log 18 := by
        rw [hsq, ← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      rw [hcomb]
      simpa only [Nat.cast_ofNat] using
        Real.log_le_of_le_two_pow (x := (18 : ℝ)) (k := 5) (by norm_num) (by norm_num)
    change 4 / 10 * (2 * Real.log 3 + Real.log 2) ≤ -jointQuantileUtility cand q x obad
    rw [herr]
    linarith
  · let o₀ : OrderedCandidates cand 2 := ⟨fun j => if j.val = 0 then 1 else 2, by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [cand] at hab ⊢⟩
    have hγ : ∃ o : OrderedCandidates cand 2, -jointQuantileUtility cand q x o ≤ 0 := by
      refine ⟨o₀, ?_⟩
      have hidx : ∀ i : Fin 3, intervalIndex (fun k => cand (o₀.val k)) (x i) = i := by
        intro i
        fin_cases i <;> apply Fin.ext
        · have hset : (Finset.univ.filter fun k : Fin 2 => cand (o₀.val k) ≤ x 0) = ∅ := by
            ext k
            fin_cases k <;> simp [cand, o₀, x]
          simp [intervalIndex, hset]
        · have hset : (Finset.univ.filter fun k : Fin 2 => cand (o₀.val k) ≤ x 1) = {0} := by
            ext k
            fin_cases k <;> simp [cand, o₀, x]
          simp [intervalIndex, hset]
        · have hset : (Finset.univ.filter fun k : Fin 2 => cand (o₀.val k) ≤ x 2) = {0, 1} := by
            ext k
            fin_cases k <;> simp [cand, o₀, x]
          simp [intervalIndex, hset]
      have hbin : ∀ j : Fin 3, binCount (fun k => cand (o₀.val k)) x j = 1 := fun j => by
        simp [binCount, hidx, Finset.filter_eq']
      simp [jointQuantileUtility, hbin, hmass]
    simpa only [bad, zero_add, Fintype.card_fin, Nat.cast_ofNat, one_div, inv_inv] using
      jointPrivateQuantile_toOuterMeasure_error_ge_le_beta cand q (ε := 10) (γ := 0) (β := 1 / 2)
        (by norm_num) (by norm_num) x hγ

end Cslib.Privacy
