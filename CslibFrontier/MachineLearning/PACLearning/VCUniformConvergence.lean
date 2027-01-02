/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.PACLearning.DoubleSample
public import CslibFrontier.MachineLearning.PACLearning.GrowthFunction
public import CslibFrontier.MachineLearning.PACLearning.Permissible
public import CslibFrontier.MachineLearning.PACLearning.UniformConvergence
public import CslibFrontier.MachineLearning.PACLearning.VCUpperBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Combinatorics.Hoeffding
import CslibFrontier.Tactic.RealLog

/-! # Uniform convergence from the growth function

Let `G` be a class of Boolean functions on a measurable domain `Z` and let `μ` be a probability
measure on `Z`. Under `HasMeasurableDoubleSample G` (`Permissible.lean`), the *uniform convergence
theorem of Vapnik and Chervonenkis* bounds the probability that the relative frequency of some
event `{g = true}`, `g ∈ G`, in `m` i.i.d. samples differs from its probability by at least `ε`:

`μ^m {S | ∃ g ∈ G, ε ≤ |#{i | g (S i)} / m - μ {g = true}|} ≤ 4 Π_G(2m) exp (-m ε² / 8)`,

where `Π_G` is the growth function [VapnikChervonenkis1971; AnthonyBartlett1999, Theorem 4.3].
Applied to the loss class of a binary concept class `C` and a probability measure `D` on labeled
examples, for `0 < m`, `m` i.i.d. examples fail to be `ε`-representative for `C` (where
`IsRepresentative` requires `0 < m` and `IsProbabilityMeasure D`,
[ShalevShwartzBenDavid2014, Definition 4.1]) with probability at most
`4 Π_C(2m) exp (-m ε² / 8)`. The `0 < m` premise is necessary because for an empty class `C = ∅` at
`m = 0`, the failure event has mass `1` while the unguarded RHS is `0`. With Sauer's lemma, the
explicit sample size

`uniformConvergenceSampleSize d ε δ = (16 / ε²) (2 d log (10 / ε) + log (4 / δ))`

brings the failure probability below `δ` when every set shattered by `C` has at most `d` points.

The proof is the double-sample symmetrization argument, with the measure-theoretic steps from
`DoubleSample.lean` and the double-sample event `gapEvent G m ε` from `Permissible.lean`.

* **Ghost sample.** If `g` witnesses a deviation of at least `ε` on `S`, then by Hoeffding's
  inequality (`measure_pi_le_abs_card_filter_div_sub_measure`) an independent sample `T` has
  relative frequency within `ε / 2` of `μ {g = true}` with probability at least `1 / 2`. The bad
  event therefore has at most twice the probability of `gapEvent G m ε`: some `g ∈ G` has counts on
  `S` and `T` that differ by at least `m ε / 2`.
* **Swaps.** For a fixed double sample, the change of `g`'s count difference under the swap `σ` is
  the weighted bit sum `∑ i, w i (σ i - 1 / 2)` with weights `|w i| ≤ 2`. Hoeffding's inequality
  for random bit strings (`Cslib.BitString.card_filter_le_abs_sum_mul_sub_half_le`) bounds the
  number of swaps that make it at least `m ε / 2` by `2 · 2^m exp (-m ε² / 8)`. The weights depend
  only on the labeling of the `2m` points by `g`, and at most `Π_G(2m)` labelings occur.

The ghost-sample step is stated separately, for any bound on the fraction of bad swaps
(`measure_pi_exists_le_abs_card_filter_div_sub_measure_le_of_swap`); `AgnosticVCSharp.lean` bounds
that fraction by chaining instead of the union over labelings. Countable domains with measurable
singletons follow immediately via `hasMeasurableDoubleSample_of_countable_domain`.

The relative-frequency theorem is stated with `≤ |…|` (a deviation of at least `ε`), which is
slightly stronger than the strict form `> ε` in the sources, and holds for all `ε ≥ 0` and `m`;
when `4 Π_G(2m) exp (-m ε² / 8)` is at least `1` it is trivial. The `IsRepresentative` growth-
function tail requires `0 < m` because `IsRepresentative` rejects empty samples (`m = 0`).

## Main definitions

- `uniformConvergenceSampleSize d ε δ`: the sample size
  `(16 / ε²) (2 d log (10 / ε) + log (4 / δ))`.

## Main results

- `measure_pi_exists_le_abs_card_filter_div_sub_measure_le_of_swap`,
  `measure_pi_exists_le_abs_card_filter_div_sub_measure_le_of_card_filter_swapSamples_le`: the
  ghost-sample step, from any bound on the fraction of bad swaps of each double sample.
- `measure_pi_exists_le_abs_card_filter_div_sub_measure_le_of_hasMeasurableDoubleSample`,
  `measure_pi_exists_le_abs_card_filter_div_sub_measure_le`: **uniform convergence of relative
  frequencies** for a Boolean class, with the bound `4 Π_G(2m) exp (-m ε² / 8)`.
- `measure_pi_exists_le_abs_empiricalMiscount_div_sub_error_le_of_hasMeasurableDoubleSample`,
  `measure_pi_exists_le_abs_empiricalMiscount_div_sub_error_le`: the same bound for the empirical
  errors of a binary concept class.
- `measure_pi_not_isRepresentative_le_growthFunction_of_hasMeasurableDoubleSample`,
  `measure_pi_not_isRepresentative_le_growthFunction`: for `0 < m`, `m` i.i.d. examples fail to be
  `ε`-representative with probability at most `4 Π_C(2m) exp (-m ε² / 8)`.
- `uniformConvergenceSampleSize_pos`: `uniformConvergenceSampleSize d ε δ` is positive for
  `0 < ε ≤ 10` and `0 < δ < 1`.
- `four_mul_growthFunction_mul_exp_le_of_uniformConvergenceSampleSize_le`: the explicit sample size
  brings this below `δ`.
- `measure_pi_not_isRepresentative_le_of_uniformConvergenceSampleSize_le_of_measurable`,
  `measure_pi_not_isRepresentative_le_of_uniformConvergenceSampleSize_le`: uniform convergence with
  the explicit sample size.

## References

* [V. N. Vapnik, A. Ya. Chervonenkis, *On the uniform convergence of relative frequencies of events
  to their probabilities*][VapnikChervonenkis1971]
* [M. Anthony, P. L. Bartlett, *Neural Network Learning: Theoretical
  Foundations*][AnthonyBartlett1999]
* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014]
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Finset

namespace Cslib.MachineLearning.PACLearning

/-! ### Counting swaps -/

/-- For weights `|w i| ≤ 2`, at most `2 · 2^m exp (-m ε² / 8)` of the bit strings `σ` make the
weighted sum `∑ i, w i (σ i - 1 / 2)` at least `m ε / 2` in absolute value. -/
private theorem card_filter_le_abs_sum_mul_sub_half_le_of_abs_le {m : ℕ} (w : Fin m → ℝ)
    (hw : ∀ i, |w i| ≤ 2) {ε : ℝ} (hε : 0 ≤ ε) :
    (#{σ : Fin m → Bool | m * ε / 2 ≤ |∑ i, w i * (((σ i).toNat : ℝ) - 1 / 2)|} : ℝ) ≤
      2 * 2 ^ m * Real.exp (-(m * ε ^ 2 / 8)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, zero_mul, pow_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
    exact_mod_cast ((Finset.card_le_univ _).trans_eq (by simp)).trans (by norm_num : 1 ≤ 2)
  have hexp : 2 * ((m : ℝ) * ε / 2) ^ 2 / (m * 2 ^ 2) = m * ε ^ 2 / 8 := by
    field_simp [Nat.cast_ne_zero.mpr hm.ne']
    ring
  simpa only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hexp] using
    Cslib.BitString.card_filter_le_abs_sum_mul_sub_half_le_of_abs_le w (fun _ => 2) hw
      (Finset.sum_pos (fun _ _ => by positivity) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩))
      (t := m * ε / 2) (by positivity)

open Classical in
/-- For a fixed double sample, at most `Π_G(2m) · 2 · 2^m exp (-m ε² / 8)` swaps land in
`gapEvent G m ε`. -/
private theorem card_filter_swapSamples_mem_gapEvent_le {Z : Type*} (G : ConceptClass Z Bool)
    {m : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (z : (Fin m → Z) × (Fin m → Z)) :
    ((Finset.univ.filter fun σ : Fin m → Bool => swapSamples σ z ∈ gapEvent G m ε).card : ℝ) ≤
      growthFunction G (m + m) * (2 * 2 ^ m * Real.exp (-(m * ε ^ 2 / 8))) := by
  set x : Fin (m + m) → Z := Fin.append z.1 z.2
  set R : Finset (Fin (m + m) → Bool) := (Set.toFinite (restriction G x)).toFinset
  let w (v : Fin (m + m) → Bool) (i : Fin m) : ℝ :=
    2 * (((v (Fin.natAdd m i)).toNat : ℝ) - (v (Fin.castAdd m i)).toNat)
  have hkey (g : Z → Bool) (σ : Fin m → Bool) :
      ((Finset.univ.filter fun i => g ((swapSamples σ z).1 i) = true).card : ℝ) -
          (Finset.univ.filter fun i => g ((swapSamples σ z).2 i) = true).card =
        ∑ i, w (fun j => g (x j)) i * (((σ i).toNat : ℝ) - 1 / 2) := by
    simp only [← Finset.sum_boole, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [w, x, Fin.append_left, Fin.append_right, fst_swapSamples_apply,
      snd_swapSamples_apply]
    cases σ i <;> cases h1 : g (z.1 i) <;> cases h2 : g (z.2 i) <;> norm_num [h1, h2]
  have hcover : (Finset.univ.filter fun σ : Fin m → Bool => swapSamples σ z ∈ gapEvent G m ε) ⊆
      R.biUnion fun v => Finset.univ.filter fun σ : Fin m → Bool =>
        m * ε / 2 ≤ |∑ i, w v i * (((σ i).toNat : ℝ) - 1 / 2)| := fun σ hσ => by
    obtain ⟨g, hg, hgap⟩ := mem_gapEvent_iff.1 (Finset.mem_filter.1 hσ).2
    exact Finset.mem_biUnion.2 ⟨fun j => g (x j),
      (Set.Finite.mem_toFinset _).2 (mem_restriction.2 ⟨g, hg, fun _ => rfl⟩),
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [← hkey]⟩⟩
  have hR : (R.card : ℝ) ≤ growthFunction G (m + m) := by
    rw [← Set.ncard_eq_toFinset_card]
    exact_mod_cast ncard_restriction_le_growthFunction G x
  refine (Nat.cast_le.2 ((Finset.card_le_card hcover).trans Finset.card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (Finset.sum_le_card_nsmul _ _ _ fun v _ =>
    card_filter_le_abs_sum_mul_sub_half_le_of_abs_le (w v)
      (fun i => by
        dsimp only [w]
        cases v (Fin.natAdd m i) <;> cases v (Fin.castAdd m i) <;> norm_num) hε).trans ?_
  rw [nsmul_eq_mul]
  gcongr

/-! ### Uniform convergence on arbitrary measurable domains -/

section Measurable

variable {Z : Type*} [MeasurableSpace Z]

open Classical in
/-- **The ghost-sample step** of double-sample symmetrization on an arbitrary measurable domain:
suppose `G` has measurable double-sample events, `4 exp (-m ε² / 2) ≤ 1`, and for every double
sample `z` at most a `β` fraction of the `2 ^ m` swaps `σ` land in `gapEvent G m ε`. Then the
probability that the relative frequency of some `{g = true}`, `g ∈ G`, in `m` i.i.d. samples
deviates from `μ {g = true}` by at least `ε` is at most `2 β`. -/
theorem measure_pi_exists_le_abs_card_filter_div_sub_measure_le_of_swap
    (μ : Measure Z) [IsProbabilityMeasure μ] {G : ConceptClass Z Bool}
    (hG : HasMeasurableDoubleSample G) (m : ℕ) {ε : ℝ}
    (hexp : 4 * Real.exp (-(m * ε ^ 2 / 2)) ≤ 1) {β : ℝ}
    (hβ : ∀ z : (Fin m → Z) × (Fin m → Z),
      (#{σ : Fin m → Bool | swapSamples σ z ∈ gapEvent G m ε} : ℝ) ≤ 2 ^ m * β) :
    Measure.pi (fun _ : Fin m => μ)
        {S | ∃ g ∈ G, ε ≤ |((Finset.univ.filter fun i => g (S i) = true).card : ℝ) / m -
          (μ {z | g z = true}).toReal|} ≤
      ENNReal.ofReal (2 * β) := by
  set ν := Measure.pi (fun _ : Fin m => μ)
  rcases lt_or_ge ε 0 with hε | hε
  · rcases isEmpty_or_nonempty (Fin m → Z) with _ | ⟨⟨S₀⟩⟩
    · simp [Set.eq_empty_of_isEmpty]
    rcases G.eq_empty_or_nonempty with rfl | ⟨g₀, hg₀⟩
    · simp
    have h1β := hβ (S₀, S₀)
    rw [Finset.filter_eq_self.2 fun _ _ => mem_gapEvent_iff.2 ⟨g₀, hg₀,
      le_trans (by nlinarith [Nat.cast_nonneg (α := ℝ) m]) (abs_nonneg _)⟩] at h1β
    have hβ1 : 1 ≤ β := le_of_mul_le_mul_left (a := (2 : ℝ) ^ m)
      (by simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h1β) (by positivity)
    exact prob_le_one.trans (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith))
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 <| Nat.pos_of_ne_zero fun h => by
    subst h
    norm_num at hexp
  have hprod : ν.prod ν (gapEvent G m ε) ≤ ENNReal.ofReal β :=
    measure_prod_le_of_card_filter_swapSamples_mem_le μ (hG.measurableSet_gapEvent m ε) _
      fun z => by
        rw [show (2 : ℝ≥0∞) ^ m * ENNReal.ofReal β = ENNReal.ofReal ((2 : ℝ) ^ m * β) by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
            ENNReal.ofReal_ofNat], ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (hβ z)
  refine (measure_le_two_mul_measure_prod ν ν _ (hG.measurableSet_gapEvent m ε) ?_).trans
      ((mul_le_mul_right hprod 2).trans_eq
        (by rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]))
  rintro S ⟨g, hg, hgS⟩
  let BadT : Set (Fin m → Z) :=
    {T | ε / 2 ≤ |((Finset.univ.filter fun i => g (T i) = true).card : ℝ) / m -
      (μ {z | g z = true}).toReal|}
  have hBadT_meas : MeasurableSet BadT :=
    measurableSet_eval_pi_bool (hG.measurable g hg)
      {b | ε / 2 ≤ |((Finset.univ.filter fun i => b i = true).card : ℝ) / m -
        (μ {z | g z = true}).toReal|}
  have hBadT : ν BadT ≤ 1 / 2 :=
    (measure_pi_le_abs_card_filter_div_sub_measure μ (hG.measurable g hg) m (by positivity)).trans
      ((ENNReal.ofReal_le_ofReal (q := 1 / 2) <| by
        rw [show -2 * (m : ℝ) * (ε / 2) ^ 2 = -(m * ε ^ 2 / 2) by ring]
        linarith).trans_eq (by
        rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]))
  have hcompl_sub : BadTᶜ ⊆ Prod.mk S ⁻¹' gapEvent G m ε := fun T hT => by
    refine mem_gapEvent_iff.2 ⟨g, hg, ?_⟩
    set a := ((Finset.univ.filter fun i => g (S i) = true).card : ℝ)
    set b := ((Finset.univ.filter fun i => g (T i) = true).card : ℝ)
    have htri : ε / 2 ≤ |a - b| / m := by
      rw [← abs_of_pos hmR, ← abs_div, sub_div]
      linarith [abs_sub_le (a / m) (b / m) (μ {z | g z = true}).toReal,
        show |b / m - (μ {z | g z = true}).toReal| < ε / 2 from not_le.1 hT]
    linarith [(le_div_iff₀ hmR).1 htri]
  exact ((by simpa only [one_div, ENNReal.one_sub_inv_two] using tsub_le_tsub_left hBadT 1 :
    (1 / 2 : ℝ≥0∞) ≤ 1 - ν BadT).trans_eq (prob_compl_eq_one_sub hBadT_meas).symm).trans
    (measure_mono hcompl_sub)

/-- **Uniform convergence of relative frequencies** on an arbitrary measurable domain
[VapnikChervonenkis1971; AnthonyBartlett1999, Theorem 4.3]: under `HasMeasurableDoubleSample G`
and `m` i.i.d. samples from `μ`, the probability that the relative frequency of `{g = true}`
deviates from `μ {g = true}` by at least `ε` for some `g ∈ G` is at most
`4 Π_G(2m) exp (-m ε² / 8)`. -/
theorem measure_pi_exists_le_abs_card_filter_div_sub_measure_le_of_hasMeasurableDoubleSample
    (μ : Measure Z) [IsProbabilityMeasure μ] {G : ConceptClass Z Bool}
    (hG : HasMeasurableDoubleSample G) (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    Measure.pi (fun _ : Fin m => μ)
        {S | ∃ g ∈ G, ε ≤ |((Finset.univ.filter fun i => g (S i) = true).card : ℝ) / m -
          (μ {z | g z = true}).toReal|} ≤
      ENNReal.ofReal (4 * growthFunction G (m + m) * Real.exp (-(m * ε ^ 2 / 8))) := by
  classical
  by_cases hbig : 1 ≤ 4 * (growthFunction G (m + m) : ℝ) * Real.exp (-(m * ε ^ 2 / 8))
  · exact prob_le_one.trans (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hbig)
  push Not at hbig
  rcases ({S : Fin m → Z | ∃ g ∈ G, ε ≤ |((Finset.univ.filter fun i => g (S i) = true).card : ℝ) /
      m - (μ {z | g z = true}).toReal|}).eq_empty_or_nonempty with hB | ⟨S₀, g₀, hg₀, -⟩
  · simp [hB]
  have hN : (1 : ℝ) ≤ growthFunction G (m + m) := mod_cast
    (((Set.ncard_pos (Set.toFinite _)).2 ⟨fun i => g₀ (Fin.append S₀ S₀ i),
      mem_restriction.2 ⟨g₀, hg₀, fun _ => rfl⟩⟩).trans_le
      (ncard_restriction_le_growthFunction G (Fin.append S₀ S₀)))
  have hexp : 4 * Real.exp (-(m * ε ^ 2 / 2)) ≤ 1 := by
    have hexp_le : Real.exp (-(m * ε ^ 2 / 2)) ≤ Real.exp (-(m * ε ^ 2 / 8)) :=
      Real.exp_le_exp.2 (by linarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (sq_nonneg ε)])
    linarith [le_mul_of_one_le_left (Real.exp_pos (-(m * ε ^ 2 / 8))).le hN]
  simpa only [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using
    measure_pi_exists_le_abs_card_filter_div_sub_measure_le_of_swap μ hG m hexp
      (β := 2 * growthFunction G (m + m) * Real.exp (-(m * ε ^ 2 / 8))) fun z =>
        (card_filter_swapSamples_mem_gapEvent_le G hε z).trans_eq (by ring)

end Measurable

/-! ### Countable-domain relative-frequency corollaries -/

section Countable

variable {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z] [Countable Z]

open Classical in
/-- **The ghost-sample step** of double-sample symmetrization on a countable domain: suppose that
for every double sample `z`, at most a `β` fraction of the `2 ^ m` swaps `σ` give some `g ∈ G`
counts on the two swapped samples that differ by at least `m ε / 2`, and that
`4 exp (-m ε² / 2) ≤ 1`. Then the probability that the relative frequency of some `{g = true}`,
`g ∈ G`, in `m` i.i.d. samples deviates from `μ {g = true}` by at least `ε` is at most `2 β`. -/
theorem measure_pi_exists_le_abs_card_filter_div_sub_measure_le_of_card_filter_swapSamples_le
    (μ : Measure Z) [IsProbabilityMeasure μ] (G : ConceptClass Z Bool) (m : ℕ) {ε : ℝ}
    (_hε : 0 ≤ ε) (hexp : 4 * Real.exp (-(m * ε ^ 2 / 2)) ≤ 1) {β : ℝ}
    (hβ : ∀ z : (Fin m → Z) × (Fin m → Z),
      (#{σ : Fin m → Bool | ∃ g ∈ G, m * ε / 2 ≤
        |((Finset.univ.filter fun i => g ((swapSamples σ z).1 i) = true).card : ℝ) -
          (Finset.univ.filter fun i => g ((swapSamples σ z).2 i) = true).card|} : ℝ) ≤ 2 ^ m * β) :
    Measure.pi (fun _ : Fin m => μ)
        {S | ∃ g ∈ G, ε ≤ |((Finset.univ.filter fun i => g (S i) = true).card : ℝ) / m -
          (μ {z | g z = true}).toReal|} ≤
      ENNReal.ofReal (2 * β) :=
  measure_pi_exists_le_abs_card_filter_div_sub_measure_le_of_swap μ
    (hasMeasurableDoubleSample_of_countable_domain G) m hexp fun z => by
      simpa only [mem_gapEvent_iff] using hβ z

/-- **Uniform convergence of relative frequencies** on a countable domain [VapnikChervonenkis1971;
AnthonyBartlett1999, Theorem 4.3]: under `m` i.i.d. samples from `μ`, the probability that the
relative frequency of `{g = true}` deviates from `μ {g = true}` by at least `ε` for some `g ∈ G`
is at most `4 Π_G(2m) exp (-m ε² / 8)`. -/
theorem measure_pi_exists_le_abs_card_filter_div_sub_measure_le (μ : Measure Z)
    [IsProbabilityMeasure μ] (G : ConceptClass Z Bool) (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    Measure.pi (fun _ : Fin m => μ)
        {S | ∃ g ∈ G, ε ≤ |((Finset.univ.filter fun i => g (S i) = true).card : ℝ) / m -
          (μ {z | g z = true}).toReal|} ≤
      ENNReal.ofReal (4 * growthFunction G (m + m) * Real.exp (-(m * ε ^ 2 / 8))) :=
  measure_pi_exists_le_abs_card_filter_div_sub_measure_le_of_hasMeasurableDoubleSample μ
    (hasMeasurableDoubleSample_of_countable_domain G) m hε

end Countable

section MeasurableClassification

variable {α : Type*} [MeasurableSpace α]

/-- **Uniform convergence of empirical errors** on an arbitrary measurable domain
[VapnikChervonenkis1971; AnthonyBartlett1999, Theorem 4.3]: under
`HasMeasurableDoubleSample (lossClass C)` and `m` i.i.d. examples from `D`, the probability that
the empirical error of some `h ∈ C` deviates from its error by at least `ε` is at most
`4 Π_C(2m) exp (-m ε² / 8)`. -/
theorem measure_pi_exists_le_abs_empiricalMiscount_div_sub_error_le_of_hasMeasurableDoubleSample
    (D : Measure (α × Bool)) [IsProbabilityMeasure D] {C : ConceptClass α Bool}
    (hCmeas : HasMeasurableDoubleSample (lossClass C)) (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    Measure.pi (fun _ : Fin m => D)
        {S | ∃ h ∈ C, ε ≤ |(empiricalMiscount h S : ℝ) / m - (error D h).toReal|} ≤
      ENNReal.ofReal (4 * growthFunction C (m + m) * Real.exp (-(m * ε ^ 2 / 8))) := by
  refine le_trans (measure_mono fun S hS => ?_)
    ((measure_pi_exists_le_abs_card_filter_div_sub_measure_le_of_hasMeasurableDoubleSample
      D hCmeas m hε).trans <|
      ENNReal.ofReal_le_ofReal <| by
        gcongr
        exact_mod_cast growthFunction_lossClass_le C _)
  obtain ⟨h, hh, hS⟩ := hS
  exact ⟨fun p => decide (h p.1 ≠ p.2), mem_lossClass.2 ⟨h, hh, rfl⟩,
    by simpa only [empiricalMiscount, error, decide_eq_true_eq] using hS⟩

/-- **Uniform convergence for a class with a bounded growth function** on an arbitrary measurable
domain [VapnikChervonenkis1971; AnthonyBartlett1999, Theorem 4.3]: for `0 < m` and
`HasMeasurableDoubleSample (lossClass C)`, `m` i.i.d. examples fail to be `ε`-representative for
`C` with probability at most `4 Π_C(2m) exp (-m ε² / 8)`. The `0 < m` premise is necessary
because for an empty class `C = ∅` at `m = 0`, the failure event has mass `1` while the unguarded
RHS is `0`. -/
theorem measure_pi_not_isRepresentative_le_growthFunction_of_hasMeasurableDoubleSample
    (D : Measure (α × Bool)) [IsProbabilityMeasure D] {C : ConceptClass α Bool}
    (hCmeas : HasMeasurableDoubleSample (lossClass C)) (m : ℕ) (hm : 0 < m) {ε : ℝ}
    (hε : 0 ≤ ε) :
    Measure.pi (fun _ : Fin m => D) {S | ¬ IsRepresentative D C ε S} ≤
      ENNReal.ofReal (4 * growthFunction C (m + m) * Real.exp (-(m * ε ^ 2 / 8))) := by
  refine le_trans (measure_mono fun S hS => ?_)
    (measure_pi_exists_le_abs_empiricalMiscount_div_sub_error_le_of_hasMeasurableDoubleSample
      D hCmeas m hε)
  simp only [IsRepresentative, hm, ‹IsProbabilityMeasure D›, true_and, not_forall, not_le,
    Set.mem_ofPred_eq] at hS
  exact hS.imp fun _ ⟨hh, hlt⟩ => ⟨hh, hlt.le⟩

end MeasurableClassification

section Classification

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]

/-- **Uniform convergence of empirical errors** on a countable domain [VapnikChervonenkis1971;
AnthonyBartlett1999, Theorem 4.3]: under `m` i.i.d. examples from `D`, the probability that the
empirical error of some `h ∈ C` deviates from its error by at least `ε` is at most
`4 Π_C(2m) exp (-m ε² / 8)`. -/
theorem measure_pi_exists_le_abs_empiricalMiscount_div_sub_error_le (D : Measure (α × Bool))
    [IsProbabilityMeasure D] (C : ConceptClass α Bool) (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    Measure.pi (fun _ : Fin m => D)
        {S | ∃ h ∈ C, ε ≤ |(empiricalMiscount h S : ℝ) / m - (error D h).toReal|} ≤
      ENNReal.ofReal (4 * growthFunction C (m + m) * Real.exp (-(m * ε ^ 2 / 8))) :=
  measure_pi_exists_le_abs_empiricalMiscount_div_sub_error_le_of_hasMeasurableDoubleSample D
    (hasMeasurableDoubleSample_lossClass_of_countable_domain C) m hε

/-- **Uniform convergence for a class with a bounded growth function** on a countable domain
[VapnikChervonenkis1971; AnthonyBartlett1999, Theorem 4.3]: for `0 < m`, `m` i.i.d. examples fail
to be `ε`-representative for `C` with probability at most `4 Π_C(2m) exp (-m ε² / 8)`. The `0 < m`
premise is necessary because for an empty class `C = ∅` at `m = 0`, the failure event has mass `1`
while the unguarded RHS is `0`. -/
theorem measure_pi_not_isRepresentative_le_growthFunction (D : Measure (α × Bool))
    [IsProbabilityMeasure D] (C : ConceptClass α Bool) (m : ℕ) (hm : 0 < m) {ε : ℝ} (hε : 0 ≤ ε) :
    Measure.pi (fun _ : Fin m => D) {S | ¬ IsRepresentative D C ε S} ≤
      ENNReal.ofReal (4 * growthFunction C (m + m) * Real.exp (-(m * ε ^ 2 / 8))) :=
  measure_pi_not_isRepresentative_le_growthFunction_of_hasMeasurableDoubleSample D
    (hasMeasurableDoubleSample_lossClass_of_countable_domain C) m hm hε

end Classification

/-! ### The explicit sample size -/

/-- The uniform convergence sample size `(16 / ε²) (2 d log (10 / ε) + log (4 / δ))`. -/
@[expose] noncomputable def uniformConvergenceSampleSize (d : ℕ) (ε δ : ℝ) : ℝ :=
  16 / ε ^ 2 * (2 * d * Real.log (10 / ε) + Real.log (4 / δ))

/-- `uniformConvergenceSampleSize d ε δ` is positive whenever `0 < ε ≤ 10` and `0 < δ < 1`. -/
theorem uniformConvergenceSampleSize_pos (d : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hε10 : ε ≤ 10)
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    0 < uniformConvergenceSampleSize d ε δ := by
  have hlog10 : 0 ≤ Real.log (10 / ε) := Real.log_nonneg ((le_div_iff₀ hε).2 (by linarith))
  have hlog4 : 0 < Real.log (4 / δ) := Real.log_pos ((lt_div_iff₀ hδ).2 (by linarith))
  rw [uniformConvergenceSampleSize]
  positivity

section SampleSize

variable {Z : Type*}

/-- The explicit sample size makes `4 Π_G(2m) exp (-m ε² / 8) ≤ δ` whenever every finite set
shattered by `G` has at most `d` points. The proof applies Sauer's lemma in the form
`Π_G(2m) ≤ exp (2m / T) T ^ d` (`growthFunction_le_exp_mul_pow`) at `T = (10 / ε)²`. -/
theorem four_mul_growthFunction_mul_exp_le_of_uniformConvergenceSampleSize_le
    {G : ConceptClass Z Bool} {d : ℕ} (hG : ∀ W : Finset Z, SetShatters G ↑W → W.card ≤ d)
    {m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hε10 : ε ≤ 10) (hδ : 0 < δ)
    (hm : uniformConvergenceSampleSize d ε δ ≤ m) :
    4 * (growthFunction G (m + m) : ℝ) * Real.exp (-(m * ε ^ 2 / 8)) ≤ δ := by
  have hT : 1 ≤ (10 / ε) ^ 2 := one_le_pow₀ ((le_div_iff₀ hε).2 (by linarith))
  have hexp : ((m + m : ℕ) : ℝ) / (10 / ε) ^ 2 = m * ε ^ 2 / 50 := by
    push_cast
    field_simp
    ring
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (growthFunction_le_exp_mul_pow hG _ hT) (by norm_num))
    (Real.exp_pos _).le).trans ?_
  rw [hexp]
  real_log [uniformConvergenceSampleSize, hm]

end SampleSize

section MeasurableClassification

variable {α : Type*} [MeasurableSpace α]

/-- **Uniform convergence with an explicit sample size** on an arbitrary measurable domain: if
`lossClass C` has measurable double-sample events, every finite set shattered by `C` has at most
`d` points, and `m ≥ (16 / ε²) (2 d log (10 / ε) + log (4 / δ))`, then `m` i.i.d. examples fail to
be `ε`-representative for `C` with probability at most `δ`. -/
theorem measure_pi_not_isRepresentative_le_of_uniformConvergenceSampleSize_le_of_measurable
    (D : Measure (α × Bool)) [IsProbabilityMeasure D] {C : ConceptClass α Bool}
    (hCmeas : HasMeasurableDoubleSample (lossClass C)) {d : ℕ}
    (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d) {m : ℕ} {ε δ : ℝ} (hε : 0 < ε)
    (hε10 : ε ≤ 10) (hδ : 0 < δ) (hm : uniformConvergenceSampleSize d ε δ ≤ m) :
    Measure.pi (fun _ : Fin m => D) {S | ¬ IsRepresentative D C ε S} ≤ ENNReal.ofReal δ := by
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact prob_le_one.trans (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hδ1)
  have hm_pos : 0 < m :=
    Nat.cast_pos.1 ((uniformConvergenceSampleSize_pos d hε hε10 hδ hδ1).trans_le hm)
  exact (measure_pi_not_isRepresentative_le_growthFunction_of_hasMeasurableDoubleSample
      D hCmeas m hm_pos hε.le).trans
    (ENNReal.ofReal_le_ofReal
      (four_mul_growthFunction_mul_exp_le_of_uniformConvergenceSampleSize_le hC hε hε10 hδ hm))

end MeasurableClassification

section Classification

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]

/-- **Uniform convergence with an explicit sample size** on a countable domain: if every finite
set shattered by `C` has at most `d` points and `m ≥ (16 / ε²) (2 d log (10 / ε) + log (4 / δ))`,
then `m` i.i.d. examples fail to be `ε`-representative for `C` with probability at most `δ`. -/
theorem measure_pi_not_isRepresentative_le_of_uniformConvergenceSampleSize_le
    (D : Measure (α × Bool)) [IsProbabilityMeasure D] {C : ConceptClass α Bool} {d : ℕ}
    (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d) {m : ℕ} {ε δ : ℝ} (hε : 0 < ε)
    (hε10 : ε ≤ 10) (hδ : 0 < δ) (hm : uniformConvergenceSampleSize d ε δ ≤ m) :
    Measure.pi (fun _ : Fin m => D) {S | ¬ IsRepresentative D C ε S} ≤ ENNReal.ofReal δ :=
  measure_pi_not_isRepresentative_le_of_uniformConvergenceSampleSize_le_of_measurable D
    (hasMeasurableDoubleSample_lossClass_of_countable_domain C) hC hε hε10 hδ hm

end Classification

end Cslib.MachineLearning.PACLearning
