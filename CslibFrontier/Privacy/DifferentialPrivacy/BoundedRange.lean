/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.ExponentialMechanism
public import CslibFrontier.Privacy.DifferentialPrivacy.ZeroConcentrated
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Probability.HoeffdingStep
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Map

/-!
# Bounded-range differential privacy, `(ε² / 8)`-zCDP conversion, and peeling top-`k` selection

A randomized mechanism `M : D → PMF R` satisfies `ε`-*bounded-range* privacy (`ε`-BR) relative to
an adjacency relation `Adj` when `0 ≤ ε` and, for every adjacent pair `(x, y)` and every pair of
outcomes `r₁, r₂ : R`,
`M x r₁ * M y r₂ ≤ exp ε · (M y r₁ * M x r₂)`
(`BoundedRange`, [DurfeeRogers2019, Definition 4.2; CesarRogers2020, Definition 2.2]).
On strictly positive densities this cross-multiplied `ℝ≥0∞` form is equivalent to the
likelihood-ratio spread inequality `(M x r₁ / M y r₁) ≤ exp ε · (M x r₂ / M y r₂)` while avoiding
division by zero and enforcing equal supports `support (M x) = support (M y)` on arbitrary
(possibly infinite) output types.

Bounded-range privacy sits within a factor of `2` of pure differential privacy: every `ε`-BR
mechanism is pure `(ε, 0)`-DP (`BoundedRange.differentiallyPrivate`), every pure `(ε, 0)`-DP
mechanism for a symmetric adjacency relation is `2ε`-BR
(`DifferentiallyPrivate.boundedRange_of_pure`), and for every adjacent pair `(x, y)` the log
likelihood ratio lies in a shifted interval `[t - ε, t]` for some `t ∈ [0, ε]`
(`BoundedRange.exists_log_ratio_mem_Icc`)
[DurfeeRogers2019, Corollary 4.2; CesarRogers2020, Lemma 2.1]. Because the privacy loss lies in an
interval of width `ε` rather than `2ε`, Hoeffding's lemma gives a `4×` smaller quadratic zCDP
conversion: every `ε`-BR mechanism satisfies `(ε ^ 2 / 8)`-zCDP
(`BoundedRange.zeroConcentratedDP`, via `renyiDiv_le_of_boundedRange`)
[CesarRogers2020, Lemma 3.2 and §3, pp. 9 and 12], compared to `(ε ^ 2 / 2)`-zCDP for generic pure
`ε`-DP (`DifferentiallyPrivate.zeroConcentratedDP_of_pure`). Under `k`-fold adaptive sequential
composition, `εᵢ`-BR rounds compose to `(∑ i < k, εᵢ ^ 2 / 8)`-zCDP
(`BoundedRange.zeroConcentratedDP_adaptiveComposition`) and hence to
`((∑ i < k, εᵢ ^ 2) / 8 + √((∑ i < k, εᵢ ^ 2) * log (1 / δ) / 2), δ)`-DP for `0 < δ`
(`BoundedRange.differentiallyPrivate_adaptiveComposition`), sharpening the drift term of the third
branch of [DurfeeRogers2019, Lemma 4.4] from `∑ εᵢ ^ 2 / 2` to `∑ εᵢ ^ 2 / 8` (the pure `∑ εᵢ`
branch, the `∑ εᵢ (e^{εᵢ} - 1) / (e^{εᵢ} + 1)` branch, and the `min` of Lemma 4.4 are not
formalized).

For a utility score `u : D → R → ℝ`, `RangeSensitivity Adj u Δ` bounds the score-difference spread
`(u x r₁ - u y r₁) - (u x r₂ - u y r₂) ≤ Δ` across pairs of outcomes
[CesarRogers2020, §2, p. 5]. Any score with `PointwiseSensitivity Adj u Δ` has
`RangeSensitivity Adj u (2 * Δ)` (`rangeSensitivity_of_pointwiseSensitivity`), and a score that is
additionally monotone on adjacent pairs has `RangeSensitivity Adj u Δ`
(`rangeSensitivity_of_monotone`). Because the normalizing denominators cancel in likelihood-ratio
spreads, `exponentialMechanism u Δ ε` (which uses the Dwork–Roth `ε / (2 * Δ)` scaling) is `ε`-BR
and `(ε ^ 2 / 8)`-zCDP under `PointwiseSensitivity Adj u Δ` (`boundedRange_exponentialMechanism`,
`zeroConcentratedDP_exponentialMechanism`), and `(ε / 2)`-BR and `(ε ^ 2 / 32)`-zCDP under
`RangeSensitivity Adj u Δ` (`boundedRange_exponentialMechanism_of_rangeSensitivity`,
`zeroConcentratedDP_exponentialMechanism_of_rangeSensitivity`); substituting `2 * ε` for `ε`
recovers the `exp (ε * u x r / Δ)` parameterization of [DurfeeRogers2019, Definition 4.1, Lemma
4.3] and [CesarRogers2020, Definition 2.3].

Iterating the exponential mechanism without replacement over the remaining candidates gives the
known-domain *peeling exponential mechanism* for top-`k` selection (`peelingExponentialMechanism`,
defined via `adaptiveComposition` over `peelingStep`, matching `pEM^k_q` in
[DurfeeRogers2019, §4.1 and Appendix B.1] up to list reversal and Dwork–Roth `2Δ` scaling). For
`k ≤ |R|`, every supported output has length `k` and distinct entries
(`peelingExponentialMechanism_nodup`). It satisfies `(k * ε, 0)`-DP
(`differentiallyPrivate_peelingExponentialMechanism`), `(k * ε ^ 2 / 8)`-zCDP
(`zeroConcentratedDP_peelingExponentialMechanism`), sharpened third-branch approximate DP
(`differentiallyPrivate_peelingExponentialMechanism_approx`), and a union-bound top-`k` utility
guarantee: against any score threshold `τ` met by at least `k` elements, every selected element has
score above `τ - (2 Δ / ε) * (log |R| + t)` except with probability at most `k * exp (-t)`
(`peelingExponentialMechanism_toOuterMeasure_exists_utility_le`, and `≤ β` at
`τ - (2 Δ / ε) * log (k * |R| / β)` in
`peelingExponentialMechanism_toOuterMeasure_utility_le_beta`).

The negative-`ξ` refinement `ξ = α / (e^α - 1) - 1 - ln (α / (e^α - 1)) - α^2 / 8 ≤ 0` of
[CesarRogers2020, §3, p. 12], set-wise adaptive parameter selection and optimal non-adaptive
composition of [CesarRogers2020, §§3–4], Gumbel-max equivalence (`Lemma 4.2`), unknown-domain
`LimitDom`, and pay-what-you-get composition (`Theorem 2`) of [DurfeeRogers2019] are not formalized
here.

## Main definitions

* `Cslib.Privacy.BoundedRange`: `ε`-bounded-range privacy (`0 ≤ ε`) relative to `Adj`
  [DurfeeRogers2019, Definition 4.2; CesarRogers2020, Definition 2.2].
* `Cslib.Privacy.RangeSensitivity`: score-difference spread bound across outcome pairs
  [CesarRogers2020, §2, p. 5].
* `Cslib.Privacy.peelingStep`: one exponential-mechanism selection step over unselected elements.
* `Cslib.Privacy.peelingExponentialMechanism`: `k`-round peeling exponential mechanism for top-`k`
  selection [DurfeeRogers2019, §4.1].

## Main results

* `Cslib.Privacy.BoundedRange.differentiallyPrivate`,
  `Cslib.Privacy.DifferentiallyPrivate.boundedRange_of_pure`,
  `Cslib.Privacy.BoundedRange.exists_log_ratio_mem_Icc`: relation between bounded-range and pure DP
  [DurfeeRogers2019, Corollary 4.2; CesarRogers2020, Lemma 2.1].
* `Cslib.Privacy.renyiDiv_le_of_boundedRange`,
  `Cslib.Privacy.BoundedRange.zeroConcentratedDP`: `ε`-BR implies `(ε ^ 2 / 8)`-zCDP
  [CesarRogers2020, Lemma 3.2 and §3, p. 12].
* `Cslib.Privacy.BoundedRange.zeroConcentratedDP_adaptiveComposition`,
  `Cslib.Privacy.BoundedRange.differentiallyPrivate_adaptiveComposition`: adaptive composition of
  bounded-range mechanisms via zCDP [CesarRogers2020, §3; sharpening the third branch of
  DurfeeRogers2019, Lemma 4.4].
* `Cslib.Privacy.boundedRange_exponentialMechanism`,
  `Cslib.Privacy.boundedRange_exponentialMechanism_of_rangeSensitivity`,
  `Cslib.Privacy.zeroConcentratedDP_exponentialMechanism`,
  `Cslib.Privacy.zeroConcentratedDP_exponentialMechanism_of_rangeSensitivity`: bounded-range and
  `(ε² / 8)` / `(ε² / 32)` zCDP guarantees for `exponentialMechanism` [DurfeeRogers2019, Lemma 4.3;
  CesarRogers2020, §§2–3].
* `Cslib.Privacy.peelingExponentialMechanism_nodup`,
  `Cslib.Privacy.differentiallyPrivate_peelingExponentialMechanism`,
  `Cslib.Privacy.zeroConcentratedDP_peelingExponentialMechanism`,
  `Cslib.Privacy.differentiallyPrivate_peelingExponentialMechanism_approx`,
  `Cslib.Privacy.peelingExponentialMechanism_toOuterMeasure_exists_utility_le`,
  `Cslib.Privacy.peelingExponentialMechanism_toOuterMeasure_utility_le_beta`: support distinctness,
  privacy, and top-`k` accuracy of the peeling exponential mechanism.

## References

* [M. Cesar and R. Rogers, *Bounding, Concentrating, and Truncating: Unifying Privacy Loss
  Composition for Data Analytics*][CesarRogers2020]
* [D. Durfee and R. Rogers, *Practical Differentially Private Top-k Selection with
  Pay-what-you-get Composition*][DurfeeRogers2019]
-/

open scoped ENNReal
open MeasureTheory

public section

namespace Cslib.Privacy

universe u v w

/-- A mechanism `M : D → PMF R` satisfies `ε`-bounded-range privacy (`ε`-BR) relative to `Adj` when
`0 ≤ ε` and `M x r₁ * M y r₂ ≤ exp ε · (M y r₁ * M x r₂)` for all `Adj x y` and all `r₁, r₂ : R`
[DurfeeRogers2019, Definition 4.2; CesarRogers2020, Definition 2.2]. -/
structure BoundedRange {D : Type u} {R : Type v}
    (Adj : D → D → Prop) (M : D → PMF R) (ε : ℝ) : Prop where
  /-- The range parameter `ε` is nonnegative. -/
  nonneg : 0 ≤ ε
  /-- Pointwise likelihood-ratio spread bound on adjacent datasets. -/
  bound : ∀ ⦃x y⦄, Adj x y → ∀ r₁ r₂ : R,
    M x r₁ * M y r₂ ≤ ENNReal.ofReal (Real.exp ε) * (M y r₁ * M x r₂)

section DistributionLevel

variable {R : Type v}

private theorem apply_le_of_boundedRange_pmf {p q : PMF R} {ε : ℝ}
    (hbr : ∀ r₁ r₂ : R, p r₁ * q r₂ ≤ ENNReal.ofReal (Real.exp ε) * (q r₁ * p r₂)) (r : R) :
    p r ≤ ENNReal.ofReal (Real.exp ε) * q r := by
  have hsum : ∑' r₂, p r * q r₂ ≤ ∑' r₂, ENNReal.ofReal (Real.exp ε) * (q r * p r₂) :=
    tsum_le_tsum fun r₂ => hbr r r₂
  simpa only [ENNReal.tsum_mul_left, q.tsum_coe, p.tsum_coe, mul_one] using hsum

private theorem support_eq_of_boundedRange_pmf {p q : PMF R} {ε : ℝ}
    (hbr : ∀ r₁ r₂ : R, p r₁ * q r₂ ≤ ENNReal.ofReal (Real.exp ε) * (q r₁ * p r₂)) :
    p.support = q.support := by
  have hpq := apply_le_of_boundedRange_pmf hbr
  have hqp : ∀ r, q r ≤ ENNReal.ofReal (Real.exp ε) * p r :=
    apply_le_of_boundedRange_pmf fun r₁ r₂ => by
      simpa only [mul_comm (q r₁) (p r₂), mul_comm (p r₁) (q r₂)] using hbr r₂ r₁
  ext r
  simp only [PMF.mem_support_iff]
  constructor
  · intro hp hq
    exact hp (le_antisymm (by simpa [hq] using hpq r) zero_le)
  · intro hq hp
    exact hq (le_antisymm (by simpa [hp] using hqp r) zero_le)

/-- For two discrete distributions `p, q : PMF R` satisfying the `ε`-bounded-range spread inequality
(`0 ≤ ε`), there exists `t ∈ [0, ε]` such that `log ((p r).toReal / (q r).toReal) ∈ [t - ε, t]`
for every `r ∈ p.support` [DurfeeRogers2019, Corollary 4.2; CesarRogers2020, Lemma 2.1]. -/
private theorem exists_log_ratio_mem_Icc_pmf {p q : PMF R} {ε : ℝ}
    (hbr : ∀ r₁ r₂ : R, p r₁ * q r₂ ≤ ENNReal.ofReal (Real.exp ε) * (q r₁ * p r₂)) :
    ∃ t ∈ Set.Icc (0 : ℝ) ε, ∀ r ∈ p.support,
      Real.log ((p r).toReal / (q r).toReal) ∈ Set.Icc (t - ε) t := by
  have hsupp : p.support = q.support := support_eq_of_boundedRange_pmf hbr
  have hpq := apply_le_of_boundedRange_pmf hbr
  let L : R → ℝ := fun r => Real.log ((p r).toReal / (q r).toReal)
  have hpos_p : ∀ r ∈ p.support, 0 < (p r).toReal := fun r hr =>
    ENNReal.toReal_pos hr (p.apply_ne_top r)
  have hpos_q : ∀ r ∈ p.support, 0 < (q r).toReal := fun r hr =>
    ENNReal.toReal_pos ((Set.ext_iff.mp hsupp r).mp hr) (q.apply_ne_top r)
  have hL_le_eps : ∀ r ∈ p.support, L r ≤ ε := fun r hr => by
    have h1 : (p r).toReal ≤ Real.exp ε * (q r).toReal := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (q.apply_ne_top r))
        (hpq r)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos ε).le] at this
    exact (Real.log_le_iff_le_exp (div_pos (hpos_p r hr) (hpos_q r hr))).mpr
      ((div_le_iff₀ (hpos_q r hr)).mpr h1)
  have hdiff : ∀ r₁ ∈ p.support, ∀ r₂ ∈ p.support, L r₁ - L r₂ ≤ ε := fun r₁ hr₁ r₂ hr₂ => by
    have h1 : (p r₁).toReal * (q r₂).toReal ≤ Real.exp ε * ((q r₁).toReal * (p r₂).toReal) := by
      have htop : ENNReal.ofReal (Real.exp ε) * (q r₁ * p r₂) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top (q.apply_ne_top r₁) (p.apply_ne_top r₂))
      have := ENNReal.toReal_mono htop (hbr r₁ r₂)
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos ε).le] using this
    have hdiv : ((p r₁).toReal / (q r₁).toReal) / ((p r₂).toReal / (q r₂).toReal) ≤ Real.exp ε := by
      rw [div_le_iff₀ (div_pos (hpos_p r₂ hr₂) (hpos_q r₂ hr₂)), div_le_iff₀ (hpos_q r₁ hr₁)]
      have hq2 := hpos_q r₂ hr₂
      calc (p r₁).toReal = (p r₁).toReal * (q r₂).toReal / (q r₂).toReal := by
            field_simp [hq2.ne']
        _ ≤ Real.exp ε * ((q r₁).toReal * (p r₂).toReal) / (q r₂).toReal :=
            div_le_div_of_nonneg_right h1 hq2.le
        _ = Real.exp ε * ((p r₂).toReal / (q r₂).toReal) * (q r₁).toReal := by
            field_simp [hq2.ne']
    rw [show L r₁ - L r₂ = Real.log (((p r₁).toReal / (q r₁).toReal) /
      ((p r₂).toReal / (q r₂).toReal)) from
      (Real.log_div (div_pos (hpos_p r₁ hr₁) (hpos_q r₁ hr₁)).ne'
        (div_pos (hpos_p r₂ hr₂) (hpos_q r₂ hr₂)).ne').symm]
    exact (Real.log_le_iff_le_exp
      (div_pos (div_pos (hpos_p r₁ hr₁) (hpos_q r₁ hr₁))
        (div_pos (hpos_p r₂ hr₂) (hpos_q r₂ hr₂)))).mpr hdiv
  have hne : (L '' p.support).Nonempty := p.support_nonempty.image L
  have hbdd : BddAbove (L '' p.support) := ⟨ε, by
    rintro _ ⟨r, hr, rfl⟩
    exact hL_le_eps r hr⟩
  set t := sSup (L '' p.support)
  have ht_le : t ≤ ε := csSup_le hne (by
    rintro _ ⟨r, hr, rfl⟩
    exact hL_le_eps r hr)
  have h0_le_t : 0 ≤ t := nonneg_of_apply_le_exp_mul (p := p) (q := q) fun r => by
    by_cases hr : r ∈ p.support
    · have hLr : L r ≤ t := le_csSup hbdd ⟨r, hr, rfl⟩
      have hpr : (p r).toReal ≤ Real.exp t * (q r).toReal :=
        (div_le_iff₀ (hpos_q r hr)).mp
          ((Real.log_le_iff_le_exp (div_pos (hpos_p r hr) (hpos_q r hr))).mp hLr)
      rw [← ENNReal.ofReal_toReal (p.apply_ne_top r),
        ← ENNReal.ofReal_toReal (q.apply_ne_top r),
        ← ENNReal.ofReal_mul (Real.exp_pos t).le]
      exact ENNReal.ofReal_le_ofReal hpr
    · have hp0 : p r = 0 := not_not.mp hr
      simp [hp0]
  refine ⟨t, ⟨h0_le_t, ht_le⟩, fun r hr => ⟨?_, le_csSup hbdd ⟨r, hr, rfl⟩⟩⟩
  have hts : t ≤ L r + ε := csSup_le hne (by
    rintro _ ⟨r₁, hr₁, rfl⟩
    linarith [hdiff r₁ hr₁ r hr])
  linarith

/-- **Distribution-level bounded-range to Rényi divergence bound**
([CesarRogers2020, Lemma 3.2 and §3, pp. 9 and 12]): for `1 < α`, if two discrete distributions
`p, q : PMF R` satisfy `p r₁ * q r₂ ≤ exp ε · (q r₁ * p r₂)` for all `r₁, r₂ : R`, then
`renyiDiv α p q ≤ ofReal (ε ^ 2 / 8 * α)`. Nonnegativity `0 ≤ ε` is derived from the bound. -/
theorem renyiDiv_le_of_boundedRange {p q : PMF R} {ε α : ℝ} (hα : 1 < α)
    (hbr : ∀ r₁ r₂ : R, p r₁ * q r₂ ≤ ENNReal.ofReal (Real.exp ε) * (q r₁ * p r₂)) :
    Probability.PMF.renyiDiv α p q ≤ ENNReal.ofReal (ε ^ 2 / 8 * α) := by
  have hsupp : p.support = q.support := support_eq_of_boundedRange_pmf hbr
  obtain ⟨t, ht, hL_Icc⟩ := exists_log_ratio_mem_Icc_pmf hbr
  have hε : 0 ≤ ε := ht.1.trans ht.2
  let L : R → ℝ := fun r => Real.log ((p r).toReal / (q r).toReal)
  set μ : ℝ := ∑' r, (p r).toReal * L r
  have hmgf : ∀ s : ℝ,
      ∑' r, p r * ENNReal.ofReal (Real.exp (s * L r)) ≤
        ENNReal.ofReal (Real.exp (s * μ + s ^ 2 * ε ^ 2 / 8)) := fun s => by
    have h1 := Probability.PMF.tsum_mul_exp_sub_mean_le p L hL_Icc s
    have h2 : ENNReal.ofReal (Real.exp (s * μ)) *
        ∑' r, p r * ENNReal.ofReal (Real.exp (s * (L r - μ))) ≤
        ENNReal.ofReal (Real.exp (s * μ)) *
          ENNReal.ofReal (Real.exp (s ^ 2 * (t - (t - ε)) ^ 2 / 8)) := by
      gcongr
    rw [← ENNReal.tsum_mul_left, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add] at h2
    refine le_trans (le_of_eq (tsum_congr fun r => ?_))
      (h2.trans_eq (congrArg ENNReal.ofReal (congrArg Real.exp (by ring))))
    rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    ring
  have hμ_le : μ ≤ ε ^ 2 / 8 := by
    have hsum1 : ∑' r, p r * ENNReal.ofReal (Real.exp (-1 * L r)) = 1 := by
      calc ∑' r, p r * ENNReal.ofReal (Real.exp (-1 * L r))
          = ∑' r, q r := by
              refine tsum_congr fun r => ?_
              by_cases hr : r ∈ p.support
              · have hp : 0 < (p r).toReal := ENNReal.toReal_pos hr (p.apply_ne_top r)
                have hq : 0 < (q r).toReal :=
                  ENNReal.toReal_pos ((Set.ext_iff.mp hsupp r).mp hr) (q.apply_ne_top r)
                rw [neg_one_mul, Real.exp_neg, Real.exp_log (div_pos hp hq), inv_div]
                nth_rw 1 [← ENNReal.ofReal_toReal (p.apply_ne_top r)]
                rw [← ENNReal.ofReal_mul hp.le, mul_div_cancel₀ _ hp.ne',
                  ENNReal.ofReal_toReal (q.apply_ne_top r)]
              · simp [not_not.mp hr, not_not.mp ((Set.ext_iff.mp hsupp r).not.mp hr)]
        _ = 1 := q.tsum_coe
    have h1 : ENNReal.ofReal 1 ≤ ENNReal.ofReal (Real.exp (-1 * μ + (-1) ^ 2 * ε ^ 2 / 8)) := by
      simpa only [ENNReal.ofReal_one, hsum1] using hmgf (-1)
    have h1' : (1 : ℝ) ≤ Real.exp (-1 * μ + (-1) ^ 2 * ε ^ 2 / 8) :=
      (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp h1
    linarith [Real.one_le_exp_iff.mp h1']
  rw [Probability.PMF.renyiDiv_le_ofReal_iff hα p q (by positivity)]
  have hmom_eq : Probability.renyiMoment α p q =
      ∑' r, p r * ENNReal.ofReal (Real.exp ((α - 1) * L r)) := by
    rw [Probability.renyiMoment]
    refine tsum_congr fun r => ?_
    by_cases hr : r ∈ p.support
    · have hp : 0 < (p r).toReal := ENNReal.toReal_pos hr (p.apply_ne_top r)
      have hq : 0 < (q r).toReal :=
        ENNReal.toReal_pos ((Set.ext_iff.mp hsupp r).mp hr) (q.apply_ne_top r)
      have hdiv : 0 < (p r).toReal / (q r).toReal := div_pos hp hq
      rw [mul_comm (α - 1), ← Real.rpow_def_of_pos hdiv, ← ENNReal.ofReal_rpow_of_pos hdiv,
        ENNReal.ofReal_div_of_pos hq, ENNReal.ofReal_toReal (p.apply_ne_top r),
        ENNReal.ofReal_toReal (q.apply_ne_top r)]
    · simp [not_not.mp hr]
  rw [hmom_eq]
  refine (hmgf (α - 1)).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  nlinarith

end DistributionLevel

namespace BoundedRange

section Basic

variable {D : Type u} {R : Type v} {R' : Type w} {Adj : D → D → Prop} {M : D → PMF R} {ε : ℝ}

/-- Bounded-range privacy is monotone in the parameter `ε`. -/
theorem mono {ε' : ℝ} (h : BoundedRange Adj M ε) (hε : ε ≤ ε') : BoundedRange Adj M ε' :=
  ⟨h.nonneg.trans hε, fun _ _ hxy r₁ r₂ =>
    (h.bound hxy r₁ r₂).trans (by gcongr)⟩

/-- Bounded-range privacy is antitone in the adjacency relation. -/
theorem mono_adj {Adj' : D → D → Prop} (h : BoundedRange Adj M ε)
    (hAdj : ∀ ⦃x y⦄, Adj' x y → Adj x y) : BoundedRange Adj' M ε :=
  ⟨h.nonneg, fun _ _ hxy => h.bound (hAdj hxy)⟩

/-- Precomposing with a map preserving adjacency preserves `ε`-bounded-range privacy. -/
theorem comp {D' : Type*} {Adj' : D' → D' → Prop} (h : BoundedRange Adj M ε)
    (f : D' → D) (hf : ∀ ⦃x y⦄, Adj' x y → Adj (f x) (f y)) :
    BoundedRange Adj' (M ∘ f) ε :=
  ⟨h.nonneg, fun _ _ hxy => h.bound (hf hxy)⟩

/-- Every constant mechanism is `0`-bounded-range. -/
theorem const (p : PMF R) : BoundedRange Adj (fun _ => p) 0 :=
  ⟨le_rfl, fun _ _ _ r₁ r₂ => by simp⟩

/-- Adjacent datasets under an `ε`-bounded-range mechanism have identical output supports. -/
theorem support_eq (h : BoundedRange Adj M ε) {x y : D} (hxy : Adj x y) :
    (M x).support = (M y).support :=
  support_eq_of_boundedRange_pmf (h.bound hxy)

/-- **Bounded-range implies pure DP** [DurfeeRogers2019, Corollary 4.2; CesarRogers2020,
Lemma 2.1]: every `ε`-bounded-range mechanism is `(ε, 0)`-differentially private. -/
theorem differentiallyPrivate (h : BoundedRange Adj M ε) :
    DifferentiallyPrivate Adj M ε 0 :=
  DifferentiallyPrivate.of_apply_le fun _ _ hxy => apply_le_of_boundedRange_pmf (h.bound hxy)

/-- **Log likelihood-ratio interval characterization** [DurfeeRogers2019, Corollary 4.2;
CesarRogers2020, Lemma 2.1]: for any `ε`-bounded-range mechanism and adjacent datasets `x, y`,
there exists `t ∈ [0, ε]` such that `log ((M x r).toReal / (M y r).toReal) ∈ [t - ε, t]` for all
`r ∈ (M x).support`. -/
theorem exists_log_ratio_mem_Icc (h : BoundedRange Adj M ε) {x y : D} (hxy : Adj x y) :
    ∃ t ∈ Set.Icc (0 : ℝ) ε, ∀ r ∈ (M x).support,
      Real.log ((M x r).toReal / (M y r).toReal) ∈ Set.Icc (t - ε) t :=
  exists_log_ratio_mem_Icc_pmf (h.bound hxy)

/-- **Post-processing for bounded-range privacy**: applying any Markov kernel `K : R → PMF R'`
preserves `ε`-bounded-range privacy. -/
theorem bind (h : BoundedRange Adj M ε) (K : R → PMF R') :
    BoundedRange Adj (fun x => (M x).bind K) ε := by
  refine ⟨h.nonneg, fun x y hxy s₁ s₂ => ?_⟩
  simp only [PMF.bind_apply]
  rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun r₁ => ?_
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun r₂ => ?_
  calc M x r₁ * K r₁ s₁ * (M y r₂ * K r₂ s₂)
      = M x r₁ * M y r₂ * (K r₁ s₁ * K r₂ s₂) := by ring
    _ ≤ ENNReal.ofReal (Real.exp ε) * (M y r₁ * M x r₂) * (K r₁ s₁ * K r₂ s₂) :=
        mul_le_mul' (h.bound hxy r₁ r₂) le_rfl
    _ = ENNReal.ofReal (Real.exp ε) * (M y r₁ * K r₁ s₁ * (M x r₂ * K r₂ s₂)) := by ring

/-- Deterministic post-processing preserves `ε`-bounded-range privacy. -/
theorem map (h : BoundedRange Adj M ε) (f : R → R') :
    BoundedRange Adj (fun x => (M x).map f) ε := by
  simpa only [← PMF.bind_pure_comp] using h.bind (PMF.pure ∘ f)

/-- Non-adaptive product composition of bounded-range mechanisms: independent `ε₁`-BR and `ε₂`-BR
mechanisms compose to `(ε₁ + ε₂)`-BR. -/
theorem prod {R₁ R₂ : Type v} {M₁ : D → PMF R₁} {M₂ : D → PMF R₂} {ε₁ ε₂ : ℝ}
    (h₁ : BoundedRange Adj M₁ ε₁) (h₂ : BoundedRange Adj M₂ ε₂) :
    BoundedRange Adj
      (fun x => do
        let r₁ ← M₁ x
        let r₂ ← M₂ x
        return (r₁, r₂)) (ε₁ + ε₂) := by
  refine ⟨add_nonneg h₁.nonneg h₂.nonneg, fun x y hxy => ?_⟩
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Cslib.Probability.PMF.monad_bind_eq_bind, Cslib.Probability.PMF.monad_pure_eq_pure,
    Cslib.Probability.PMF.bind_pair_apply]
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  calc M₁ x a₁ * M₂ x b₁ * (M₁ y a₂ * M₂ y b₂)
      = M₁ x a₁ * M₁ y a₂ * (M₂ x b₁ * M₂ y b₂) := by ring
    _ ≤ ENNReal.ofReal (Real.exp ε₁) * (M₁ y a₁ * M₁ x a₂) *
          (ENNReal.ofReal (Real.exp ε₂) * (M₂ y b₁ * M₂ x b₂)) :=
        mul_le_mul' (h₁.bound hxy a₁ a₂) (h₂.bound hxy b₁ b₂)
    _ = ENNReal.ofReal (Real.exp ε₁) * ENNReal.ofReal (Real.exp ε₂) *
          (M₁ y a₁ * M₂ y b₁ * (M₁ x a₂ * M₂ x b₂)) := by ring

/-- **Bounded-range to `(ε² / 8)`-zCDP conversion** [CesarRogers2020, Lemma 3.2 and §3, pp. 9 and
12]: every `ε`-bounded-range mechanism satisfies `(ε ^ 2 / 8)`-zCDP, a `4×` improvement over the
generic pure-DP conversion (`ε ^ 2 / 2`). -/
theorem zeroConcentratedDP (h : BoundedRange Adj M ε) :
    ZeroConcentratedDP Adj M (ε ^ 2 / 8) :=
  ⟨by positivity, fun _ _ hxy _ hα => renyiDiv_le_of_boundedRange hα (h.bound hxy)⟩

/-- **`k`-fold adaptive composition of bounded-range mechanisms in zCDP**
[CesarRogers2020, §3, Lemmas 3.2 and 3.4]: if round `i < k` is `ε i`-bounded-range for every
history of length `i`, the `k`-round adaptive transcript is `(∑ i < k, (ε i) ^ 2 / 8)`-zCDP. -/
theorem zeroConcentratedDP_adaptiveComposition {M : List R → D → PMF R} {ε : ℕ → ℝ} (k : ℕ)
    (h : ∀ history : List R,
      history.length < k → BoundedRange Adj (M history) (ε history.length)) :
    ZeroConcentratedDP Adj (Privacy.adaptiveComposition M k)
      (∑ i ∈ Finset.range k, (ε i) ^ 2 / 8) :=
  ZeroConcentratedDP.adaptiveComposition k (fun _ _ => by positivity)
    fun history hlen => (h history hlen).zeroConcentratedDP

private theorem two_mul_sqrt_div_eight (a b : ℝ) :
    2 * Real.sqrt (a / 8 * b) = Real.sqrt (a * b / 2) := by
  have h2 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  calc 2 * Real.sqrt (a / 8 * b)
      = Real.sqrt 4 * Real.sqrt (a / 8 * b) := by rw [h2]
    _ = Real.sqrt (4 * (a / 8 * b)) := (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) _).symm
    _ = Real.sqrt (a * b / 2) := by
        congr 1
        ring

/-- **Adaptive composition of bounded-range mechanisms in approximate DP**
([CesarRogers2020, §3, Lemmas 3.2 and 3.4]; sharpening the drift term of the third branch of
[DurfeeRogers2019, Lemma 4.4] from `∑ εᵢ ^ 2 / 2` to `∑ εᵢ ^ 2 / 8`): for `0 < δ`, `k` adaptive
`εᵢ`-bounded-range rounds satisfy
`((∑ i < k, (ε i) ^ 2) / 8 + √((∑ i < k, (ε i) ^ 2) * log (1 / δ) / 2), ofReal δ)`-DP.
The pure `∑ εᵢ` branch, the `∑ εᵢ (e^{εᵢ} - 1) / (e^{εᵢ} + 1)` branch, and the `min` of
[DurfeeRogers2019, Lemma 4.4] are not formalized here. -/
theorem differentiallyPrivate_adaptiveComposition {M : List R → D → PMF R} {ε : ℕ → ℝ} (k : ℕ)
    {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ history : List R,
      history.length < k → BoundedRange Adj (M history) (ε history.length)) :
    DifferentiallyPrivate Adj (Privacy.adaptiveComposition M k)
      ((∑ i ∈ Finset.range k, (ε i) ^ 2) / 8 +
        Real.sqrt ((∑ i ∈ Finset.range k, (ε i) ^ 2) * Real.log (1 / δ) / 2))
      (ENNReal.ofReal δ) := by
  have hz := (zeroConcentratedDP_adaptiveComposition k h).differentiallyPrivate hδ
  have hsum_eq : ∑ i ∈ Finset.range k, (ε i) ^ 2 / 8 =
      (∑ i ∈ Finset.range k, (ε i) ^ 2) / 8 := (Finset.sum_div _ _ _).symm
  rwa [hsum_eq, two_mul_sqrt_div_eight] at hz

end Basic

end BoundedRange

/-- **Pure DP implies `2ε`-bounded-range** [DurfeeRogers2019, Corollary 4.2; CesarRogers2020,
Lemma 2.1]: any pure `(ε, 0)`-differentially private mechanism (`0 ≤ ε`) for a symmetric adjacency
relation is `(2 * ε)`-bounded-range. -/
theorem DifferentiallyPrivate.boundedRange_of_pure {D : Type u} {R : Type v}
    {Adj : D → D → Prop} {M : D → PMF R} {ε : ℝ}
    (hAdj : ∀ ⦃x y⦄, Adj x y → Adj y x) (hε : 0 ≤ ε) (h : DifferentiallyPrivate Adj M ε 0) :
    BoundedRange Adj M (2 * ε) := by
  refine ⟨by linarith, fun x y hxy r₁ r₂ => ?_⟩
  have h1 : M x r₁ ≤ ENNReal.ofReal (Real.exp ε) * M y r₁ :=
    DifferentiallyPrivate.iff_apply_le.mp h hxy r₁
  have h2 : M y r₂ ≤ ENNReal.ofReal (Real.exp ε) * M x r₂ :=
    DifferentiallyPrivate.iff_apply_le.mp h (hAdj hxy) r₂
  calc M x r₁ * M y r₂
      ≤ (ENNReal.ofReal (Real.exp ε) * M y r₁) * (ENNReal.ofReal (Real.exp ε) * M x r₂) :=
        mul_le_mul' h1 h2
    _ = ENNReal.ofReal (Real.exp (2 * ε)) * (M y r₁ * M x r₂) := by
        rw [show 2 * ε = ε + ε by ring, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
        ring

section RangeSensitivity

variable {D : Type u} {R : Type v}

/-- The utility score `u` has range sensitivity at most `Δ` relative to `Adj` when for all adjacent
datasets `x`, `y` and all outcome pairs `r₁, r₂ : R`,
`(u x r₁ - u y r₁) - (u x r₂ - u y r₂) ≤ Δ` [CesarRogers2020, §2, p. 5]. -/
@[expose] def RangeSensitivity (Adj : D → D → Prop) (u : D → R → ℝ) (Δ : ℝ) : Prop :=
  ∀ ⦃x y⦄, Adj x y → ∀ r₁ r₂ : R, (u x r₁ - u y r₁) - (u x r₂ - u y r₂) ≤ Δ

theorem RangeSensitivity.mono {Adj : D → D → Prop} {u : D → R → ℝ} {Δ Δ' : ℝ}
    (h : RangeSensitivity Adj u Δ) (hΔ : Δ ≤ Δ') : RangeSensitivity Adj u Δ' :=
  fun _ _ hxy r₁ r₂ => (h hxy r₁ r₂).trans hΔ

/-- Pointwise sensitivity `Δ` implies range sensitivity `2 * Δ`. -/
theorem rangeSensitivity_of_pointwiseSensitivity {Adj : D → D → Prop} {u : D → R → ℝ} {Δ : ℝ}
    (hu : PointwiseSensitivity Adj u Δ) : RangeSensitivity Adj u (2 * Δ) := fun _ _ hxy r₁ r₂ => by
  have h1 := abs_le.mp (hu hxy r₁)
  have h2 := abs_le.mp (hu hxy r₂)
  linarith

/-- A monotone utility score of pointwise sensitivity `Δ` has range sensitivity `Δ` (saving a factor
of `2`) [DurfeeRogers2019, §4.1 and Lemma 4.3]. -/
theorem rangeSensitivity_of_monotone {Adj : D → D → Prop} {u : D → R → ℝ} {Δ : ℝ}
    (hu : PointwiseSensitivity Adj u Δ)
    (hmono : ∀ ⦃x y⦄, Adj x y → (∀ r, u y r ≤ u x r) ∨ (∀ r, u x r ≤ u y r)) :
    RangeSensitivity Adj u Δ := fun _ _ hxy r₁ r₂ => by
  have h1 := abs_le.mp (hu hxy r₁)
  have h2 := abs_le.mp (hu hxy r₂)
  rcases hmono hxy with hge | hle
  · linarith [hge r₂]
  · linarith [hle r₁]

end RangeSensitivity

section ExponentialMechanismBR

variable {D R : Type*} [Fintype R] [Nonempty R]

/-- **Exponential mechanism is bounded-range under range sensitivity**
[DurfeeRogers2019, Lemma 4.3; CesarRogers2020, §2, p. 5]: under `RangeSensitivity Adj u Δ` with
`0 < Δ` and `0 ≤ ε`, `exponentialMechanism u Δ ε` (using Dwork–Roth `2Δ` scaling) is
`(ε / 2)`-bounded-range. Substituting `2 * ε` for `ε` gives `ε`-bounded-range for
`exponentialMechanism u Δ (2 * ε)` (weights proportional to `exp (ε * u x r / Δ)`). -/
theorem boundedRange_exponentialMechanism_of_rangeSensitivity {Adj : D → D → Prop}
    {u : D → R → ℝ} {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 ≤ ε) (hu : RangeSensitivity Adj u Δ) :
    BoundedRange Adj (exponentialMechanism u Δ ε) (ε / 2) := by
  refine ⟨by linarith, fun x y hxy r₁ r₂ => ?_⟩
  rw [exponentialMechanism_apply, exponentialMechanism_apply, exponentialMechanism_apply,
    exponentialMechanism_apply]
  set Zx := ∑ r', Real.exp (ε * u x r' / (2 * Δ))
  set Zy := ∑ r', Real.exp (ε * u y r' / (2 * Δ))
  have hZx : 0 < Zx := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hZy : 0 < Zy := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hZx.le),
    ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hZy.le),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hdiff : (u x r₁ - u y r₁) - (u x r₂ - u y r₂) ≤ Δ := hu hxy r₁ r₂
  have hexp : Real.exp (ε * u x r₁ / (2 * Δ)) * Real.exp (ε * u y r₂ / (2 * Δ)) ≤
      Real.exp (ε / 2) * (Real.exp (ε * u y r₁ / (2 * Δ)) * Real.exp (ε * u x r₂ / (2 * Δ))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hmul : ε * ((u x r₁ - u y r₁) - (u x r₂ - u y r₂)) ≤ ε * Δ :=
      mul_le_mul_of_nonneg_left hdiff hε
    have hdiv : ε * ((u x r₁ - u y r₁) - (u x r₂ - u y r₂)) / (2 * Δ) ≤ ε * Δ / (2 * Δ) :=
      div_le_div_of_nonneg_right hmul (by positivity)
    have h2 : ε * Δ / (2 * Δ) = ε / 2 := by field_simp [hΔ.ne']
    linarith [show ε * u x r₁ / (2 * Δ) + ε * u y r₂ / (2 * Δ) -
      (ε * u y r₁ / (2 * Δ) + ε * u x r₂ / (2 * Δ)) =
      ε * ((u x r₁ - u y r₁) - (u x r₂ - u y r₂)) / (2 * Δ) by ring]
  calc Real.exp (ε * u x r₁ / (2 * Δ)) / Zx * (Real.exp (ε * u y r₂ / (2 * Δ)) / Zy)
      = Real.exp (ε * u x r₁ / (2 * Δ)) * Real.exp (ε * u y r₂ / (2 * Δ)) / (Zx * Zy) := by ring
    _ ≤ Real.exp (ε / 2) * (Real.exp (ε * u y r₁ / (2 * Δ)) * Real.exp (ε * u x r₂ / (2 * Δ))) /
          (Zx * Zy) := div_le_div_of_nonneg_right hexp (mul_pos hZx hZy).le
    _ = Real.exp (ε / 2) *
          (Real.exp (ε * u y r₁ / (2 * Δ)) / Zy * (Real.exp (ε * u x r₂ / (2 * Δ)) / Zx)) := by
        ring

/-- **Exponential mechanism is `ε`-bounded-range** [DurfeeRogers2019, Lemma 4.3; CesarRogers2020,
§2, p. 5]: under `PointwiseSensitivity Adj u Δ` (`0 < Δ`, `0 ≤ ε`), `exponentialMechanism u Δ ε`
is `ε`-bounded-range. -/
theorem boundedRange_exponentialMechanism {Adj : D → D → Prop} {u : D → R → ℝ}
    {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 ≤ ε) (hu : PointwiseSensitivity Adj u Δ) :
    BoundedRange Adj (exponentialMechanism u Δ ε) ε := by
  have h := boundedRange_exponentialMechanism_of_rangeSensitivity (Δ := 2 * Δ) (ε := 2 * ε)
    (by linarith) (by linarith) (rangeSensitivity_of_pointwiseSensitivity hu)
  have heq : exponentialMechanism u (2 * Δ) (2 * ε) = exponentialMechanism u Δ ε := by
    funext x
    ext r
    rw [exponentialMechanism_apply, exponentialMechanism_apply]
    congr 2
    · congr 1
      field_simp [hΔ.ne']
    · refine Finset.sum_congr rfl fun r' _ => ?_
      congr 1
      field_simp [hΔ.ne']
  simpa only [heq, mul_div_cancel_left₀ ε (two_ne_zero : (2 : ℝ) ≠ 0)] using h

/-- **`(ε² / 8)`-zCDP for the exponential mechanism** [CesarRogers2020, §§2–3, pp. 5, 9, and 12]:
under `PointwiseSensitivity Adj u Δ` (`0 < Δ`, `0 ≤ ε`), `exponentialMechanism u Δ ε` satisfies
`(ε ^ 2 / 8)`-zCDP (`4×` smaller than the pure-DP `ε ^ 2 / 2` conversion). -/
theorem zeroConcentratedDP_exponentialMechanism {Adj : D → D → Prop} {u : D → R → ℝ}
    {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 ≤ ε) (hu : PointwiseSensitivity Adj u Δ) :
    ZeroConcentratedDP Adj (exponentialMechanism u Δ ε) (ε ^ 2 / 8) :=
  (boundedRange_exponentialMechanism hΔ hε hu).zeroConcentratedDP

/-- **`(ε² / 32)`-zCDP for the exponential mechanism under range sensitivity**: under
`RangeSensitivity Adj u Δ` (`0 < Δ`, `0 ≤ ε`), `exponentialMechanism u Δ ε` satisfies
`(ε ^ 2 / 32)`-zCDP (substituting `2 * ε` for `ε` gives `(ε ^ 2 / 8)`-zCDP for
`exponentialMechanism u Δ (2 * ε)`). -/
theorem zeroConcentratedDP_exponentialMechanism_of_rangeSensitivity {Adj : D → D → Prop}
    {u : D → R → ℝ} {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 ≤ ε) (hu : RangeSensitivity Adj u Δ) :
    ZeroConcentratedDP Adj (exponentialMechanism u Δ ε) (ε ^ 2 / 32) := by
  simpa only [show (ε / 2) ^ 2 / 8 = ε ^ 2 / 32 by ring] using
    (boundedRange_exponentialMechanism_of_rangeSensitivity hΔ hε hu).zeroConcentratedDP

end ExponentialMechanismBR

section PeelingTopK

variable {D R : Type*} [Fintype R] [DecidableEq R] [Nonempty R]

/-- One step of the peeling exponential mechanism [DurfeeRogers2019, §4.1]: given previously
selected items `history`, sample from the remaining candidates `{r : R // r ∉ history}` via
`exponentialMechanism` (falling back to the full domain `R` when `history` already covers `R`,
which is unreachable for `k ≤ |R|`). -/
noncomputable def peelingStep (u : D → R → ℝ) (Δ ε : ℝ) (history : List R) (x : D) : PMF R :=
  if hrem : ∃ r : R, r ∉ history then
    haveI : Nonempty {r : R // r ∉ history} := ⟨⟨hrem.choose, hrem.choose_spec⟩⟩
    (exponentialMechanism (fun y (r : {r : R // r ∉ history}) => u y r.val) Δ ε x).map Subtype.val
  else
    exponentialMechanism u Δ ε x

/-- Defining equation for `peelingStep` when unselected candidates remain. -/
theorem peelingStep_eq_map_of_exists (u : D → R → ℝ) (Δ ε : ℝ) {history : List R}
    (hrem : ∃ r : R, r ∉ history) (x : D) :
    have : Nonempty {r : R // r ∉ history} := ⟨⟨hrem.choose, hrem.choose_spec⟩⟩
    peelingStep u Δ ε history x =
      (exponentialMechanism (fun y (r : {r : R // r ∉ history}) => u y r.val) Δ ε x).map
        Subtype.val := by
  simp only [peelingStep, hrem, ↓reduceDIte]

/-- Defining equation for `peelingStep` when `history` already covers all of `R`. -/
theorem peelingStep_eq_full_of_not_exists (u : D → R → ℝ) (Δ ε : ℝ) {history : List R}
    (hrem : ¬ ∃ r : R, r ∉ history) (x : D) :
    peelingStep u Δ ε history x = exponentialMechanism u Δ ε x := by
  simp only [peelingStep, hrem, ↓reduceDIte]

/-- Every element in the support of `peelingStep` is absent from `history` whenever an unselected
element exists. -/
theorem notMem_of_mem_support_peelingStep (u : D → R → ℝ) (Δ ε : ℝ) {history : List R}
    (hrem : ∃ r : R, r ∉ history) (x : D) {r : R}
    (hr : r ∈ (peelingStep u Δ ε history x).support) : r ∉ history := by
  rw [peelingStep_eq_map_of_exists u Δ ε hrem x, PMF.mem_support_map_iff] at hr
  obtain ⟨⟨r', hr'⟩, -, rfl⟩ := hr
  exact hr'

/-- Exact probability mass of `peelingStep` on an unselected candidate `r ∉ history`
(matching the per-round factor of [DurfeeRogers2019, Appendix B.1, p. 35]). -/
theorem peelingStep_apply_of_notMem (u : D → R → ℝ) (Δ ε : ℝ) {history : List R}
    (x : D) {r : R} (hr : r ∉ history) :
    peelingStep u Δ ε history x r =
      ENNReal.ofReal (Real.exp (ε * u x r / (2 * Δ)) /
        ∑ r' ∈ Finset.univ.filter (fun s => s ∉ history), Real.exp (ε * u x r' / (2 * Δ))) := by
  have hrem : ∃ s : R, s ∉ history := ⟨r, hr⟩
  have _ : Nonempty {s : R // s ∉ history} := ⟨⟨r, hr⟩⟩
  rw [peelingStep_eq_map_of_exists u Δ ε hrem x]
  change ((exponentialMechanism (fun y (s : {s : R // s ∉ history}) => u y s.val) Δ ε x).map
    Subtype.val) (Subtype.val (⟨r, hr⟩ : {s : R // s ∉ history})) = _
  rw [Cslib.Probability.PMF.map_apply_of_injective _ Subtype.val_injective,
    exponentialMechanism_apply]
  congr 2
  exact (Finset.sum_subtype (Finset.univ.filter (fun s => s ∉ history))
    (fun s => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    (fun s => Real.exp (ε * u x s / (2 * Δ)))).symm

/-- `peelingStep` assigns probability `0` to any already-selected candidate whenever unselected
candidates remain. -/
theorem peelingStep_apply_of_mem (u : D → R → ℝ) (Δ ε : ℝ) {history : List R}
    (hrem : ∃ s : R, s ∉ history) (x : D) {r : R} (hr : r ∈ history) :
    peelingStep u Δ ε history x r = 0 := by
  rw [PMF.apply_eq_zero_iff]
  exact fun hsupp => notMem_of_mem_support_peelingStep u Δ ε hrem x hsupp hr

/-- Each peeling step is `ε`-bounded-range under `PointwiseSensitivity Adj u Δ`. -/
theorem boundedRange_peelingStep {Adj : D → D → Prop} {u : D → R → ℝ} {Δ ε : ℝ}
    (hΔ : 0 < Δ) (hε : 0 ≤ ε) (hu : PointwiseSensitivity Adj u Δ) (history : List R) :
    BoundedRange Adj (peelingStep u Δ ε history) ε := by
  by_cases hrem : ∃ r : R, r ∉ history
  · have _ : Nonempty {r : R // r ∉ history} := ⟨⟨hrem.choose, hrem.choose_spec⟩⟩
    have hsub : PointwiseSensitivity Adj (fun y (r : {r : R // r ∉ history}) => u y r.val) Δ :=
      fun _ _ hxy r => hu hxy r.val
    have heq : peelingStep u Δ ε history =
        fun x => (exponentialMechanism
          (fun y (r : {r : R // r ∉ history}) => u y r.val) Δ ε x).map Subtype.val :=
      funext fun x => peelingStep_eq_map_of_exists u Δ ε hrem x
    rw [heq]
    exact (boundedRange_exponentialMechanism hΔ hε hsub).map Subtype.val
  · have heq : peelingStep u Δ ε history = exponentialMechanism u Δ ε :=
      funext fun x => peelingStep_eq_full_of_not_exists u Δ ε hrem x
    rw [heq]
    exact boundedRange_exponentialMechanism hΔ hε hu

/-- Each peeling step is `(ε / 2)`-bounded-range under `RangeSensitivity Adj u Δ`. -/
theorem boundedRange_peelingStep_of_rangeSensitivity {Adj : D → D → Prop} {u : D → R → ℝ}
    {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 ≤ ε) (hu : RangeSensitivity Adj u Δ) (history : List R) :
    BoundedRange Adj (peelingStep u Δ ε history) (ε / 2) := by
  by_cases hrem : ∃ r : R, r ∉ history
  · have _ : Nonempty {r : R // r ∉ history} := ⟨⟨hrem.choose, hrem.choose_spec⟩⟩
    have hsub : RangeSensitivity Adj (fun y (r : {r : R // r ∉ history}) => u y r.val) Δ :=
      fun _ _ hxy r₁ r₂ => hu hxy r₁.val r₂.val
    have heq : peelingStep u Δ ε history =
        fun x => (exponentialMechanism
          (fun y (r : {r : R // r ∉ history}) => u y r.val) Δ ε x).map Subtype.val :=
      funext fun x => peelingStep_eq_map_of_exists u Δ ε hrem x
    rw [heq]
    exact (boundedRange_exponentialMechanism_of_rangeSensitivity hΔ hε hsub).map Subtype.val
  · have heq : peelingStep u Δ ε history = exponentialMechanism u Δ ε :=
      funext fun x => peelingStep_eq_full_of_not_exists u Δ ε hrem x
    rw [heq]
    exact boundedRange_exponentialMechanism_of_rangeSensitivity hΔ hε hu

/-- The `k`-round *peeling exponential mechanism* for top-`k` selection
[DurfeeRogers2019, §4.1]: iteratively applies `peelingStep` for `k` rounds via
`adaptiveComposition` (returning the `k` selected elements most-recent-first, so `l.reverse` gives
selection order `(o₁, …, oₖ)`). -/
noncomputable def peelingExponentialMechanism (u : D → R → ℝ) (Δ ε : ℝ) (k : ℕ) (x : D) :
    PMF (List R) :=
  adaptiveComposition (peelingStep u Δ ε) k x

/-- Defining equation for `peelingExponentialMechanism` in terms of `adaptiveComposition`. -/
theorem peelingExponentialMechanism_eq_adaptiveComposition (u : D → R → ℝ) (Δ ε : ℝ) (k : ℕ)
    (x : D) :
    peelingExponentialMechanism u Δ ε k x = adaptiveComposition (peelingStep u Δ ε) k x := by
  simp only [peelingExponentialMechanism]

/-- Every output in the support of `peelingExponentialMechanism` has length `k`. -/
theorem peelingExponentialMechanism_length (u : D → R → ℝ) (Δ ε : ℝ) (k : ℕ) (x : D)
    {l : List R} (hl : l ∈ (peelingExponentialMechanism u Δ ε k x).support) :
    l.length = k :=
  length_of_mem_support_adaptiveComposition (peelingStep u Δ ε) k x hl

/-- For `k ≤ |R|`, every output in the support of `peelingExponentialMechanism` consists of `k`
distinct elements (selection without replacement). -/
theorem peelingExponentialMechanism_nodup (u : D → R → ℝ) (Δ ε : ℝ) {k : ℕ}
    (hk : k ≤ Fintype.card R) (x : D) {l : List R}
    (hl : l ∈ (peelingExponentialMechanism u Δ ε k x).support) : l.Nodup := by
  induction k generalizing l with
  | zero =>
    rw [peelingExponentialMechanism_eq_adaptiveComposition, adaptiveComposition_zero] at hl
    obtain rfl : l = [] := by simpa using hl
    exact List.nodup_nil
  | succ k ih =>
    rw [peelingExponentialMechanism_eq_adaptiveComposition, adaptiveComposition_succ] at hl
    simp only [PMF.support_bind, PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
      exists_prop] at hl
    obtain ⟨history, hhist, r, hr, rfl⟩ := hl
    have hlen : history.length = k :=
      peelingExponentialMechanism_length u Δ ε k x hhist
    have hrem : ∃ s : R, s ∉ history := by
      by_contra hall
      push Not at hall
      have hcard : Fintype.card R ≤ history.toFinset.card := by
        rw [← Finset.card_univ]
        exact Finset.card_le_card fun s _ => List.mem_toFinset.mpr (hall s)
      have hle : history.toFinset.card ≤ history.length := List.toFinset_card_le history
      omega
    exact List.nodup_cons.mpr
      ⟨notMem_of_mem_support_peelingStep u Δ ε hrem x hr,
        ih (Nat.le_of_succ_le hk) hhist⟩

/-- **Pure differential privacy of the peeling exponential mechanism**: under
`PointwiseSensitivity Adj u Δ` (`0 < Δ`, `0 ≤ ε`), `peelingExponentialMechanism u Δ ε k` is
`(k * ε, 0)`-DP. -/
theorem differentiallyPrivate_peelingExponentialMechanism {Adj : D → D → Prop} {u : D → R → ℝ}
    {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 ≤ ε) (hu : PointwiseSensitivity Adj u Δ) (k : ℕ) :
    DifferentiallyPrivate Adj (peelingExponentialMechanism u Δ ε k) (k * ε) 0 := by
  have h := DifferentiallyPrivate.adaptiveComposition (Adj := Adj) (M := peelingStep u Δ ε)
    (ε := fun _ => ε) (δ := fun _ => 0)
    (fun history => (boundedRange_peelingStep hΔ hε hu history).differentiallyPrivate) k
  have hfn : peelingExponentialMechanism u Δ ε k = adaptiveComposition (peelingStep u Δ ε) k :=
    funext fun x => peelingExponentialMechanism_eq_adaptiveComposition u Δ ε k x
  rw [hfn]
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_zero] using h

/-- **`(k ε² / 8)`-zCDP of the peeling exponential mechanism**
([CesarRogers2020, §3]; via bounded-range composition): under `PointwiseSensitivity Adj u Δ`
(`0 < Δ`, `0 ≤ ε`), `peelingExponentialMechanism u Δ ε k` is `(k * ε ^ 2 / 8)`-zCDP. -/
theorem zeroConcentratedDP_peelingExponentialMechanism {Adj : D → D → Prop} {u : D → R → ℝ}
    {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 ≤ ε) (hu : PointwiseSensitivity Adj u Δ) (k : ℕ) :
    ZeroConcentratedDP Adj (peelingExponentialMechanism u Δ ε k) (k * ε ^ 2 / 8) := by
  have h := BoundedRange.zeroConcentratedDP_adaptiveComposition (Adj := Adj)
    (M := peelingStep u Δ ε) (ε := fun _ => ε) k
    fun history _ => boundedRange_peelingStep hΔ hε hu history
  have hfn : peelingExponentialMechanism u Δ ε k = adaptiveComposition (peelingStep u Δ ε) k :=
    funext fun x => peelingExponentialMechanism_eq_adaptiveComposition u Δ ε k x
  rw [hfn]
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc] using h

/-- **`(k ε² / 32)`-zCDP of the peeling exponential mechanism under range sensitivity**: under
`RangeSensitivity Adj u Δ` (`0 < Δ`, `0 ≤ ε`), `peelingExponentialMechanism u Δ ε k` is
`(k * ε ^ 2 / 32)`-zCDP (substituting `2 * ε` for `ε` gives `(k * ε ^ 2 / 8)`-zCDP for monotonic
scores in the `exp (ε * u x r / Δ)` parameterization of [DurfeeRogers2019, §4.1]). -/
theorem zeroConcentratedDP_peelingExponentialMechanism_of_rangeSensitivity {Adj : D → D → Prop}
    {u : D → R → ℝ} {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 ≤ ε) (hu : RangeSensitivity Adj u Δ) (k : ℕ) :
    ZeroConcentratedDP Adj (peelingExponentialMechanism u Δ ε k) (k * ε ^ 2 / 32) := by
  have h := BoundedRange.zeroConcentratedDP_adaptiveComposition (Adj := Adj)
    (M := peelingStep u Δ ε) (ε := fun _ => ε / 2) k
    fun history _ => boundedRange_peelingStep_of_rangeSensitivity hΔ hε hu history
  have hfn : peelingExponentialMechanism u Δ ε k = adaptiveComposition (peelingStep u Δ ε) k :=
    funext fun x => peelingExponentialMechanism_eq_adaptiveComposition u Δ ε k x
  rw [hfn]
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    show (k : ℝ) * ((ε / 2) ^ 2 / 8) = k * ε ^ 2 / 32 by ring] using h

/-- **Sharpened third-branch approximate DP of the peeling exponential mechanism**
([CesarRogers2020, §3]; sharpening the drift term of the third branch of
[DurfeeRogers2019, Lemma 4.4 and Corollary 4.1]): under `PointwiseSensitivity Adj u Δ`
(`0 < Δ`, `0 ≤ ε`) and `0 < δ`, `peelingExponentialMechanism u Δ ε k` is
`(k * ε ^ 2 / 8 + ε * √(k * log (1 / δ) / 2), ofReal δ)`-DP. The pure `k * ε` branch, the
`k * ε * (e^ε - 1) / (e^ε + 1)` branch, and the `min` of [DurfeeRogers2019, Lemma 4.4] are not
formalized here. -/
theorem differentiallyPrivate_peelingExponentialMechanism_approx {Adj : D → D → Prop}
    {u : D → R → ℝ} {Δ ε δ : ℝ} (hΔ : 0 < Δ) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hu : PointwiseSensitivity Adj u Δ) (k : ℕ) :
    DifferentiallyPrivate Adj (peelingExponentialMechanism u Δ ε k)
      (k * ε ^ 2 / 8 + ε * Real.sqrt (k * Real.log (1 / δ) / 2)) (ENNReal.ofReal δ) := by
  have h := (zeroConcentratedDP_peelingExponentialMechanism hΔ hε hu k).differentiallyPrivate hδ
  have hsqrt : 2 * Real.sqrt (k * ε ^ 2 / 8 * Real.log (1 / δ)) =
      ε * Real.sqrt (k * Real.log (1 / δ) / 2) := by
    rw [BoundedRange.two_mul_sqrt_div_eight,
      show (k : ℝ) * ε ^ 2 * Real.log (1 / δ) / 2 = ε ^ 2 * (k * Real.log (1 / δ) / 2) by ring,
      Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε]
  rwa [hsqrt] at h

/-- **Top-`k` utility guarantee of the peeling exponential mechanism**: if at least `k` elements of
`R` have utility at least `τ`, then for every `t : ℝ`, the probability that any element selected by
`peelingExponentialMechanism u Δ ε k x` has utility at most `τ - (2 Δ / ε) * (log |R| + t)` is at
most `k * exp (-t)`. -/
theorem peelingExponentialMechanism_toOuterMeasure_exists_utility_le {u : D → R → ℝ}
    {Δ ε τ : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (x : D) {k : ℕ}
    (hτ : k ≤ (Finset.univ.filter fun r : R => τ ≤ u x r).card) (t : ℝ) :
    (peelingExponentialMechanism u Δ ε k x).toOuterMeasure
        {l : List R | ∃ r ∈ l, u x r ≤ τ - 2 * Δ / ε * (Real.log (Fintype.card R) + t)} ≤
      k * ENNReal.ofReal (Real.exp (-t)) := by
  set c := τ - 2 * Δ / ε * (Real.log (Fintype.card R) + t)
  induction k with
  | zero =>
    rw [peelingExponentialMechanism_eq_adaptiveComposition, adaptiveComposition_zero,
      PMF.toOuterMeasure_pure_apply]
    simp
  | succ j ih =>
    have hih := ih (Nat.le_of_succ_le hτ)
    rw [peelingExponentialMechanism_eq_adaptiveComposition] at hih
    rw [peelingExponentialMechanism_eq_adaptiveComposition, adaptiveComposition_succ]
    have hstep := Cslib.Probability.PMF.toOuterMeasure_bind_failure_le
      (adaptiveComposition (peelingStep u Δ ε) j x)
      (fun history => (peelingStep u Δ ε history x).bind fun r => PMF.pure (r :: history))
      {history : List R | ∀ r ∈ history, c < u x r}
      {l : List R | ∃ r ∈ l, u x r ≤ c}
      (ENNReal.ofReal (Real.exp (-t)))
      (fun history hhist hpre => by
        have hlen : history.length = j :=
          length_of_mem_support_adaptiveComposition (peelingStep u Δ ε) j x hhist
        have hex_top : ∃ r₀ : R, τ ≤ u x r₀ ∧ r₀ ∉ history := by
          by_contra hall
          push Not at hall
          have hsub : (Finset.univ.filter fun r : R => τ ≤ u x r) ⊆ history.toFinset :=
            fun r hr => List.mem_toFinset.mpr (hall r (Finset.mem_filter.mp hr).2)
          have h1 := (Finset.card_le_card hsub).trans (List.toFinset_card_le history)
          omega
        obtain ⟨r₀, hr₀τ, hr₀not⟩ := hex_top
        have hrem : ∃ r : R, r ∉ history := ⟨r₀, hr₀not⟩
        have _ : Nonempty {r : R // r ∉ history} := ⟨⟨r₀, hr₀not⟩⟩
        rw [peelingStep_eq_map_of_exists u Δ ε hrem x,
          show (fun r => PMF.pure (r :: history)) = PMF.pure ∘ (· :: history) from rfl,
          PMF.bind_pure_comp, PMF.map_comp, PMF.toOuterMeasure_map_apply]
        have hopt_ge : τ ≤ optUtility (fun y (r : {r : R // r ∉ history}) => u y r.val) x :=
          hr₀τ.trans (le_optUtility (fun y (r : {r : R // r ∉ history}) => u y r.val) x
            ⟨r₀, hr₀not⟩)
        have hcard_le : (Fintype.card {r : R // r ∉ history} : ℝ) ≤ Fintype.card R := by
          exact_mod_cast Fintype.card_subtype_le (fun r : R => r ∉ history)
        have hlog_le : Real.log (Fintype.card {r : R // r ∉ history}) ≤
            Real.log (Fintype.card R) :=
          Real.log_le_log (by exact_mod_cast Fintype.card_pos) hcard_le
        have hc_le : c ≤ optUtility (fun y (r : {r : R // r ∉ history}) => u y r.val) x -
            2 * Δ / ε * (Real.log (Fintype.card {r : R // r ∉ history}) + t) := by
          have hcoef : 0 ≤ 2 * Δ / ε := by positivity
          have := mul_le_mul_of_nonneg_left (add_le_add_right hlog_le t) hcoef
          linarith
        refine (MeasureTheory.measure_mono fun r hr => ?_).trans
          (exponentialMechanism_toOuterMeasure_utility_le_opt_sub_log_card
            (u := fun y (s : {s : R // s ∉ history}) => u y s.val) hΔ hε x t)
        have hr' : ∃ s ∈ r.val :: history, u x s ≤ c := hr
        obtain ⟨s, hsmem, hsle⟩ := hr'
        rcases List.mem_cons.mp hsmem with rfl | hshist
        · exact hsle.trans hc_le
        · exact absurd (hpre s hshist) (not_lt.mpr hsle))
    have hcompl : ({history : List R | ∀ r ∈ history, c < u x r} : Set (List R))ᶜ =
        {l : List R | ∃ r ∈ l, u x r ≤ c} := by
      ext l
      simp [not_lt]
    rw [hcompl] at hstep
    calc _ ≤ (adaptiveComposition (peelingStep u Δ ε) j x).toOuterMeasure
              {l : List R | ∃ r ∈ l, u x r ≤ c} + ENNReal.ofReal (Real.exp (-t)) := hstep
      _ ≤ (j : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-t)) + ENNReal.ofReal (Real.exp (-t)) := by
          gcongr
      _ = ((j + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-t)) := by
          push_cast
          ring

/-- **Failure-probability `β` form of top-`k` peeling utility**: for `0 < β` and any threshold `τ`
met by at least `k` elements, every element selected by `peelingExponentialMechanism u Δ ε k x` has
utility strictly above `τ - (2 Δ / ε) * log (k * |R| / β)` except with probability at most
`ofReal β`. -/
theorem peelingExponentialMechanism_toOuterMeasure_utility_le_beta {u : D → R → ℝ}
    {Δ ε τ β : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (hβ : 0 < β) (x : D) {k : ℕ}
    (hτ : k ≤ (Finset.univ.filter fun r : R => τ ≤ u x r).card) :
    (peelingExponentialMechanism u Δ ε k x).toOuterMeasure
        {l : List R | ∃ r ∈ l,
          u x r ≤ τ - 2 * Δ / ε * Real.log ((k : ℝ) * Fintype.card R / β)} ≤
      ENNReal.ofReal β := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [peelingExponentialMechanism_eq_adaptiveComposition, adaptiveComposition_zero,
      PMF.toOuterMeasure_pure_apply]
    simp
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hRpos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
  have hlog : Real.log (Fintype.card R) + Real.log ((k : ℝ) / β) =
      Real.log ((k : ℝ) * Fintype.card R / β) := by
    rw [← Real.log_mul hRpos.ne' (div_pos hkpos hβ).ne']
    congr 1
    ring
  have hbound := peelingExponentialMechanism_toOuterMeasure_exists_utility_le hΔ hε x hτ
    (Real.log ((k : ℝ) / β))
  rw [hlog] at hbound
  refine hbound.trans_eq ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hkpos.le, Real.exp_neg,
    Real.exp_log (div_pos hkpos hβ), inv_div]
  congr 1
  field_simp [hkpos.ne']

end PeelingTopK

/-! ### Non-vacuous concrete witnesses -/

/-- Concrete witness: a 3-candidate top-2 peeling exponential mechanism with sensitivity `1` at
`ε = 1` satisfies `1`-bounded-range per step, `(1 / 4)`-zCDP, pure `(2, 0)`-DP, distinct 2-item
outputs on its support, and top-2 utility failure probability `≤ 1 / 2` on a genuinely nonempty
failure event (witnessed by `[2, 0]`, which contains candidate `2` of score `0`). -/
private example :
    let u : Bool → Fin 3 → ℝ := fun b r =>
      if r = 0 then (if b then 100 else 99)
      else if r = 1 then (if b then 98 else 99)
      else 0
    let bad : Set (List (Fin 3)) :=
      {l : List (Fin 3) | ∃ r ∈ l, u true r ≤ 98 - 2 * Real.log (2 * 3 / (1 / 2))}
    PointwiseSensitivity (fun _ _ : Bool => True) u 1 ∧
      (∀ h, BoundedRange (fun _ _ : Bool => True) (peelingStep u 1 1 h) 1) ∧
      ZeroConcentratedDP (fun _ _ : Bool => True) (peelingExponentialMechanism u 1 1 2) (1 / 4) ∧
      DifferentiallyPrivate (fun _ _ : Bool => True) (peelingExponentialMechanism u 1 1 2) 2 0 ∧
      (∀ l ∈ (peelingExponentialMechanism u 1 1 2 true).support, l.length = 2 ∧ l.Nodup) ∧
      [(2 : Fin 3), 0] ∈ bad ∧
      (peelingExponentialMechanism u 1 1 2 true).toOuterMeasure bad ≤ ENNReal.ofReal (1 / 2) := by
  intro u bad
  have hu : PointwiseSensitivity (fun _ _ : Bool => True) u 1 := by
    intro x y _ r
    fin_cases r <;> cases x <;> cases y <;> norm_num [u]
  refine ⟨hu, fun h => boundedRange_peelingStep one_pos zero_le_one hu h, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [show ((2 : ℕ) : ℝ) * 1 ^ 2 / 8 = 1 / 4 by norm_num] using
      zeroConcentratedDP_peelingExponentialMechanism (Δ := 1) (ε := 1) one_pos zero_le_one hu 2
  · simpa only [show ((2 : ℕ) : ℝ) * 1 = 2 by norm_num] using
      differentiallyPrivate_peelingExponentialMechanism (Δ := 1) (ε := 1) one_pos zero_le_one hu 2
  · intro l hl
    exact ⟨peelingExponentialMechanism_length u 1 1 2 true hl,
      peelingExponentialMechanism_nodup u 1 1 (by decide : 2 ≤ Fintype.card (Fin 3)) true hl⟩
  · refine ⟨(2 : Fin 3), by simp, ?_⟩
    have hlog12 : Real.log (2 * 3 / (1 / 2)) ≤ 4 := by
      simpa only [Nat.cast_ofNat] using
        Real.log_le_of_le_two_pow (x := (2 : ℝ) * 3 / (1 / 2)) (k := 4) (by norm_num) (by norm_num)
    norm_num [u]
    linarith
  · have hτ : 2 ≤ (Finset.univ.filter fun r : Fin 3 => (98 : ℝ) ≤ u true r).card := by
      have hsub : ({(0 : Fin 3), 1} : Finset (Fin 3)) ⊆
          Finset.univ.filter fun r : Fin 3 => (98 : ℝ) ≤ u true r := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl <;> norm_num [u]
      exact (by decide : 2 ≤ ({(0 : Fin 3), 1} : Finset (Fin 3)).card).trans
        (Finset.card_le_card hsub)
    simpa only [bad, mul_one, div_one, Fintype.card_fin, Nat.cast_ofNat] using
      peelingExponentialMechanism_toOuterMeasure_utility_le_beta
        (u := u) (Δ := 1) (ε := 1) (τ := 98) (β := 1 / 2)
        one_pos one_pos (by norm_num) true hτ

end Cslib.Privacy
