/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.DifferentialEntropy.Extended
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import CslibFrontier.Probability.Entropy.Infinite
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Order.SuccPred.IntervalSucc

/-!
# A density whose entropy becomes infinite under addition

Put unit density on intervals of lengths given by a discrete law of infinite
entropy. A unit range of translations of each interval stays in a separate block.
Thus the sum of the average output densities over the intervals is finite for
almost every translation. The log inequality then transfers divergence of the
discrete entropy to the entropy of the sum.

For an undefined sum entropy, mix independent sampling with a coupling that
pairs intervals at opposite locations. In the coupling the sum is twice the
position within one interval. Its expected log against the integrable function
`2 / √x` on `(0, 2)` is infinite, forcing divergence of the other entropy part.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 27, warning after Example 2.4.
-/

namespace Cslib.Probability

open MeasureTheory Real Set
open scoped ENNReal

namespace EntropySum

variable (p : PMF ℕ)

private def spike (n : ℕ) : Set ℝ := Ico (2 * n) (2 * n + (p n).toReal)

private lemma width (n : ℕ) : volume (spike p n) = p n := by
  rw [spike, volume_Ico, add_sub_cancel_left, ENNReal.ofReal_toReal (p.apply_ne_top _)]

private lemma narrow (n : ℕ) : (p n).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using p.coe_le_one n)

private def block (b : ℝ) (n : ℕ) := Ico (b + 2 * n) (b + 2 * (↑(n + 1 : ℕ) : ℝ))

private lemma disjoint_blocks (b : ℝ) : Pairwise (Function.onFun Disjoint (block b)) :=
  (show Monotone (fun n : ℕ => b + 2 * (n : ℝ)) from
    fun _ _ h => by dsimp; gcongr).pairwise_disjoint_on_Ico_succ

private lemma disjoint_spikes : Pairwise (Function.onFun Disjoint (spike p)) := by
  have hs (n : ℕ) : spike p n ⊆ block 0 n := by
    intro x hx
    simp only [spike, block, mem_Ico, zero_add, Nat.cast_add, Nat.cast_one] at *
    exact ⟨hx.1, by linarith [hx.2, narrow p n]⟩
  exact fun i j hij => (disjoint_blocks 0 hij).mono (hs i) (hs j)

private lemma spike_mass : volume (⋃ n, spike p n) = 1 := by
  rw [measure_iUnion (disjoint_spikes p) (fun _ => measurableSet_Ico)]
  simp_rw [width, p.tsum_coe]

variable {r : ℝ → ℝ≥0∞}

private lemma avg_le (hr : Measurable r) (b : ℝ) (n : ℕ) :
    (∫⁻ y in Ico b (b + 1), (p n)⁻¹ * ∫⁻ x in spike p n, r (y + x)) ≤
      ∫⁻ z in block b n, r z := by
  have hm : Measurable (fun y => ∫⁻ x in spike p n, r (y + x)) :=
    Measurable.lintegral_prod_right (f := fun y x => r (y + x)) (by fun_prop)
  rw [lintegral_const_mul _ hm, lintegral_lintegral_swap (by fun_prop)]
  have h (x : ℝ) (hx : x ∈ spike p n) :
      (∫⁻ y in Ico b (b + 1), r (y + x)) ≤ ∫⁻ z in block b n, r z := by
    rw [← lintegral_indicator (s := block b n) measurableSet_Ico r,
      ← lintegral_add_right_eq_self ((block b n).indicator r) x]
    rw [← lintegral_indicator measurableSet_Ico]
    apply lintegral_mono
    intro y
    by_cases hy : y ∈ Ico b (b + 1)
    · have hz : y + x ∈ block b n := by
        simp only [spike, block, mem_Ico, Nat.cast_add, Nat.cast_one] at hx hy ⊢
        constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, narrow p n]
      simp [hy, hz]
    · rw [indicator_of_notMem hy]
      exact zero_le
  refine le_trans (mul_le_mul_of_nonneg_left (lintegral_mono_ae
    ((ae_restrict_mem measurableSet_Ico).mono h)) zero_le) ?_
  rw [setLIntegral_const, width, mul_comm _ (p n), ← mul_assoc]
  exact mul_le_of_le_one_left zero_le (by rw [mul_comm]; exact ENNReal.mul_inv_le_one _)

private lemma ae_avg (hr : Measurable r) (hi : (∫⁻ z, r z) ≠ ⊤) :
    ∀ᵐ y : ℝ, (∑' n, (p n)⁻¹ * ∫⁻ x in spike p n, r (y + x)) ≠ ⊤ := by
  let F (n : ℕ) (y : ℝ) := (p n)⁻¹ * ∫⁻ x in spike p n, r (y + x)
  have hm (n : ℕ) : Measurable (F n) := measurable_const.mul
    (Measurable.lintegral_prod_right (f := fun y x => r (y + x)) (by fun_prop))
  have hb (k : ℤ) : ∀ᵐ y ∂volume.restrict (Ico (k : ℝ) (k + 1 : ℝ)),
      (∑' n, F n y) ≠ ⊤ := by
    refine (ae_lt_top (f := fun y => ∑' n, F n y) (Measurable.tsum hm) ?_).mono fun _ h => h.ne
    rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
    apply ne_top_of_le_ne_top hi
    refine (tsum_le_tsum (avg_le p hr k)).trans ?_
    rw [← lintegral_iUnion (s := block k) (fun _ => measurableSet_Ico) (disjoint_blocks k)]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  filter_upwards [ae_all_iff.mpr fun k => (ae_restrict_iff' measurableSet_Ico).mp (hb k)]
    with y hy
  exact hy ⌊y⌋ ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

private lemma pointwise (n : ℕ) (q : ℝ≥0∞) (hq : 0 < q) (ht : q ≠ ⊤) :
    ENNReal.ofReal (PMF.surprisal p n) * ENNReal.ofReal (log 2) ≤
      ENNReal.ofReal (-log q.toReal) + (p n)⁻¹ * q := by
  by_cases hn : p n = 0
  · simp [PMF.surprisal, hn]
  have hp := ENNReal.toReal_pos hn (p.apply_ne_top n)
  have hq' := ENNReal.toReal_pos hq.ne' ht
  rw [← ENNReal.ofReal_mul (PMF.surprisal_nonneg _ _), PMF.surprisal, logb, neg_mul,
    div_mul_cancel₀ _ (log_pos one_lt_two).ne']
  have he : -log (p n).toReal ≤ -log q.toReal + (p n).toReal⁻¹ * q.toReal := by
    have h := log_le_sub_one_of_pos (div_pos hq' hp)
    rw [log_div hq'.ne' hp.ne', div_eq_inv_mul] at h
    linarith
  refine (ENNReal.ofReal_le_ofReal he).trans (ENNReal.ofReal_add_le.trans ?_)
  gcongr
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hp,
    ENNReal.ofReal_toReal (p.apply_ne_top _), ENNReal.ofReal_toReal ht]

private lemma shift_infinite (hp : PMF.extendedEntropy p = ⊤)
    (hr : Measurable r) {y : ℝ}
    (hi : (∑' n, (p n)⁻¹ * ∫⁻ x in spike p n, r (y + x)) ≠ ⊤)
    (hq : ∀ᵐ x ∂volume.restrict (⋃ n, spike p n), 0 < r (y + x) ∧ r (y + x) ≠ ⊤) :
    (∫⁻ x in ⋃ n, spike p n, ENNReal.ofReal (-log (r (y + x)).toReal)) = ⊤ := by
  have hb (n : ℕ) :
      p n * ENNReal.ofReal (PMF.surprisal p n) * ENNReal.ofReal (log 2) ≤
        (∫⁻ x in spike p n, ENNReal.ofReal (-log (r (y + x)).toReal)) +
          (p n)⁻¹ * ∫⁻ x in spike p n, r (y + x) := by
    have hm : Measurable (fun x => r (y + x)) := by fun_prop
    have hq' : ∀ᵐ x ∂volume.restrict (spike p n), 0 < r (y + x) ∧ r (y + x) ≠ ⊤ :=
      (Measure.absolutelyContinuous_of_le
        (Measure.restrict_mono (subset_iUnion _ n) le_rfl)).ae_le hq
    rw [← lintegral_const_mul _ hm,
      ← lintegral_add_right _ (show Measurable (fun x => (p n)⁻¹ * r (y + x)) by fun_prop),
      mul_assoc, mul_comm (p n), ← width p n, ← setLIntegral_const, width]
    exact lintegral_mono_ae (hq'.mono fun x h => pointwise p n _ h.1 h.2)
  have h := tsum_le_tsum hb
  rw [ENNReal.tsum_mul_right, ← PMF.extendedEntropy_eq_tsum, hp,
    ENNReal.top_mul (ENNReal.ofReal_pos.mpr (log_pos one_lt_two)).ne',
    tsum_add] at h
  rw [lintegral_iUnion (s := spike p) (fun _ => measurableSet_Ico) (disjoint_spikes p)]
  exact (ENNReal.add_eq_top.mp (top_unique h)).resolve_right hi

private lemma conv_le (Q P : Measure ℝ) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (hP : P ≤ volume) : Q ∗ P ≤ volume := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [← setLIntegral_one, ← lintegral_indicator hs,
    Measure.lintegral_conv (measurable_const.indicator hs)]
  refine le_trans (lintegral_mono fun y =>
    lintegral_mono' hP (le_refl (fun x => s.indicator (fun _ => 1) (y + x)))) ?_
  simp_rw [lintegral_add_left_eq_self (s.indicator (fun _ => 1))]
  simp [lintegral_indicator hs]

private lemma uniform_zero {S : Set ℝ} (hs : MeasurableSet S) (hv : volume S = 1) :
    extendedDiffEntropy (volume.restrict S) volume = some 0 := by
  let P := volume.restrict S
  have ha : P ≪ volume := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have : IsProbabilityMeasure P := ⟨by simp [P, hv]⟩
  have hr : P.rnDeriv volume =ᵐ[volume] S.indicator 1 := by
    unfold P
    conv_lhs => rw [← withDensity_indicator_one hs]
    exact Measure.rnDeriv_withDensity _ (measurable_const.indicator hs)
  have he : (fun x => negMulLog (P.rnDeriv volume x).toReal) =ᵐ[volume] 0 := by
    filter_upwards [hr] with x hx
    by_cases h : x ∈ S <;> simp [hx, h]
  have hi := (integrable_zero ℝ ℝ volume).congr he.symm
  rw [extendedDiffEntropy_eq_diffEntropy ha hi]
  simp [Cslib.ForMathlib.Analysis.diffEntropy, integral_congr_ae he]

private lemma cross_infinite (hp : PMF.extendedEntropy p = ⊤)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hQ : Q ≪ volume)
    (hr : Measurable r) (hi : (∫⁻ z, r z) ≠ ⊤)
    (hq : ∀ᵐ x ∂Q ∗ volume.restrict (⋃ n, spike p n), 0 < r x ∧ r x ≠ ⊤) :
    (∫⁻ z, ENNReal.ofReal (-log (r z).toReal) ∂Q ∗ volume.restrict (⋃ n, spike p n)) = ⊤ := by
  let P := volume.restrict (⋃ n, spike p n)
  have hg : ∀ᵐ y ∂Q, ∀ᵐ x ∂P, 0 < r (y + x) ∧ r (y + x) ≠ ⊤ :=
    Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_add.aemeasurable hq)
  rw [Measure.lintegral_conv (by fun_prop)]
  have he : (fun y => ∫⁻ x, ENNReal.ofReal (-log (r (y + x)).toReal) ∂P) =ᵐ[Q]
      fun _ => ⊤ := by
    filter_upwards [hg, hQ.ae_le (ae_avg p hr hi)] with y hy hy'
    exact shift_infinite p hp hr hy' hy
  rw [lintegral_congr_ae he, lintegral_const, measure_univ, mul_one]

private lemma entropy_sum_infinite (hp : PMF.extendedEntropy p = ⊤)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hQ : Q ≪ volume)
    [IsProbabilityMeasure (volume.restrict (⋃ n, spike p n))] :
    extendedDiffEntropy (Q ∗ volume.restrict (⋃ n, spike p n)) volume = some ⊤ := by
  let P := volume.restrict (⋃ n, spike p n)
  let R := Q ∗ P
  let r := R.rnDeriv volume
  have hr : Measurable r := Measure.measurable_rnDeriv _ _
  have hR : R ≤ volume := conv_le Q P Measure.restrict_le_self
  have ha := Measure.absolutelyContinuous_of_le hR
  have hq : ∀ᵐ x ∂R, 0 < r x ∧ r x ≤ 1 :=
    (Measure.rnDeriv_pos ha).and (ha.ae_le (Measure.rnDeriv_le_one_of_le hR))
  have hn : (∫⁻ x, ENNReal.ofReal (log (r x).toReal) ∂R) = 0 := by
    apply (lintegral_eq_zero_iff (by fun_prop)).mpr
    filter_upwards [hq] with x hx
    exact ENNReal.ofReal_eq_zero.mpr (log_nonpos ENNReal.toReal_nonneg
      (ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hx.2)))
  have hi : (∫⁻ z, r z) ≠ ⊤ := by
    rw [Measure.lintegral_rnDeriv ha, measure_univ]
    exact ENNReal.one_ne_top
  have ht := cross_infinite p hp Q hQ hr hi
    (hq.mono fun _ h => ⟨h.1, ne_top_of_le_ne_top ENNReal.one_ne_top h.2⟩)
  change extendedDiffEntropy R volume = _
  rw [extendedDiffEntropy_eq_expectation ha]
  change (∫⁻ z, ENNReal.ofReal (-log (r z).toReal) ∂R) = ⊤ at ht
  simp only [r] at ht hn
  simp [ht, hn]

end EntropySum

open EntropySum in
/-- The warning after [PolyanskiyWu2025, Example 2.4]. A law of entropy zero
whose convolution with any absolutely continuous law has entropy positive infinity.
The second law need not have a well-defined entropy. -/
public theorem exists_extendedDiffEntropy_conv_eq_top :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ P ≪ volume ∧
      extendedDiffEntropy P volume = some 0 ∧
      ∀ Q : Measure ℝ, IsProbabilityMeasure Q → Q ≪ volume →
        extendedDiffEntropy (P ∗ Q) volume = some ⊤ := by
  obtain ⟨p, _, _, _, hp⟩ := PMF.exists_logTail_extendedEntropy_eq_top
  let S := ⋃ n, spike p n
  have hs : MeasurableSet S := MeasurableSet.iUnion fun _ => measurableSet_Ico
  have hv : volume S = 1 := spike_mass p
  have : IsProbabilityMeasure (volume.restrict S) := ⟨by simp [hv]⟩
  refine ⟨volume.restrict S, this, Measure.absolutelyContinuous_of_le Measure.restrict_le_self,
    uniform_zero hs hv, fun Q hQ ha => ?_⟩
  rw [Measure.conv_comm]
  exact entropy_sum_infinite p hp Q ha

namespace EntropySum

variable (p : PMF ℕ)

private noncomputable def segment (n : ℕ) : Measure ℝ :=
  volume.restrict (Ico 0 (p n).toReal)

private lemma translate_segment (n : ℕ) (b : ℝ) :
    (segment p n).map (b + ·) = volume.restrict (Ico b (b + (p n).toReal)) := by
  conv_rhs => rw [← map_add_left_eq_self (volume : Measure ℝ) b]
  rw [Measure.restrict_map (by fun_prop) measurableSet_Ico]
  unfold segment
  congr 2
  ext
  simp [mem_Ico]

private noncomputable def paired : Measure (ℝ × ℝ) :=
  Measure.sum fun n => (segment p n).map fun t => (2 * n + t, -(2 * n) + t)

private lemma paired_fst : (paired p).fst = volume.restrict (⋃ n, spike p n) := by
  rw [Measure.fst, paired, Measure.map_sum measurable_fst.aemeasurable,
    Measure.restrict_iUnion (disjoint_spikes p) (fun _ => measurableSet_Ico)]
  congr 1
  funext n
  rw [Measure.map_map measurable_fst (by fun_prop)]
  exact translate_segment p n _

private lemma paired_snd : ∃ S : Set ℝ, MeasurableSet S ∧
    (paired p).snd = volume.restrict S := by
  let I (n : ℕ) := Ico (-(2 * n : ℝ)) (-(2 * n : ℝ) + (p n).toReal)
  have hs (n : ℕ) : I n ⊆ (fun x => 1 - x) ⁻¹' block 0 n := by
    intro x hx
    simp only [I, block, mem_preimage, mem_Ico, zero_add, Nat.cast_add, Nat.cast_one] at *
    constructor <;> linarith [hx.1, hx.2, narrow p n]
  have hd : Pairwise (Function.onFun Disjoint I) := fun i j hij =>
    ((disjoint_blocks 0 hij).preimage (fun x => 1 - x)).mono (hs i) (hs j)
  refine ⟨⋃ n, I n, MeasurableSet.iUnion fun _ => measurableSet_Ico, ?_⟩
  rw [Measure.snd, paired, Measure.map_sum measurable_snd.aemeasurable,
    Measure.restrict_iUnion hd (fun _ => measurableSet_Ico)]
  congr 1
  funext n
  rw [Measure.map_map measurable_snd (by fun_prop)]
  exact translate_segment p n _

private lemma paired_sum :
    (paired p).map (fun z => z.1 + z.2) =
      Measure.sum fun n => (segment p n).map (2 * ·) := by
  rw [paired, Measure.map_sum measurable_add.aemeasurable]
  congr 1
  funext n
  rw [Measure.map_map measurable_add (by fun_prop)]
  congr 1
  funext x
  dsimp
  ring

private lemma paired_ac :
    (paired p).map (fun z => z.1 + z.2) ≪ volume := by
  rw [paired_sum]
  intro s hs
  have hm : Measurable (fun x : ℝ => 2 * x) := by fun_prop
  have hz : (volume.map (fun x : ℝ => 2 * x)) s = 0 := by
    rw [map_volume_mul_left (by norm_num), smul_apply, hs, smul_zero]
  rw [Measure.sum_apply_of_countable]
  exact tsum_eq_zero_iff.mpr fun n =>
    ((Measure.absolutelyContinuous_of_le (show segment p n ≤ volume from
      Measure.restrict_le_self)).map hm) hz

private noncomputable def singularTest (x : ℝ) :=
  (Ioo (0 : ℝ) 2).indicator (fun t => 2 * t ^ (-(1 / 2) : ℝ)) x

private lemma test_measurable : Measurable singularTest :=
  Measurable.indicator (by fun_prop) measurableSet_Ioo

private lemma test_finite : (∫⁻ z, ENNReal.ofReal (singularTest z)) ≠ ⊤ := by
  have hi : Integrable singularTest := by
    apply (integrable_indicator_iff measurableSet_Ioo).mpr
    exact ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := -(1 / 2))
      (show (0 : ℝ) < 2 by norm_num)).mpr (by norm_num)).const_mul 2
  exact ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt hi.hasFiniteIntegral).ne

private lemma test_infinite (hp : PMF.extendedEntropy p = ⊤) :
    (∫⁻ z, ENNReal.ofReal (log (singularTest z)) ∂(paired p).map (fun z => z.1 + z.2)) = ⊤ := by
  let F (n : ℕ) := ∫⁻ z, ENNReal.ofReal (log (singularTest z)) ∂(segment p n).map (2 * ·)
  have hb (n : ℕ) :
      p n * ENNReal.ofReal (PMF.surprisal p n) * ENNReal.ofReal (log 2) ≤ 2 * F n := by
    unfold F
    rw [lintegral_map test_measurable.log.ennreal_ofReal (by fun_prop),
      ← lintegral_const_mul _ (by have := test_measurable; fun_prop)]
    have hvol : segment p n univ = p n := by
      simp [segment, volume_Ico, ENNReal.ofReal_toReal (p.apply_ne_top n)]
    rw [mul_assoc, mul_comm (p n)]
    conv_lhs => rw [← hvol, ← lintegral_const]
    apply lintegral_mono_ae
    unfold segment
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ico,
      (ae_restrict_of_ae (show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff]))] with x hx hx0
    have hx' := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have hm : 2 * x ∈ Ioo (0 : ℝ) 2 := ⟨by positivity, by linarith [hx.2, narrow p n]⟩
    rw [← ENNReal.ofReal_mul (PMF.surprisal_nonneg _ _), PMF.surprisal, logb, neg_mul,
      div_mul_cancel₀ _ (log_pos one_lt_two).ne', singularTest, indicator_of_mem hm, log_mul
        (by norm_num) (by positivity), log_rpow (by positivity), log_mul (by norm_num) hx'.ne']
    refine (ENNReal.ofReal_le_ofReal (q := 2 * (log 2 + -(1 / 2) * (log 2 + log x))) ?_).trans_eq ?_
    · linarith [log_le_log hx' hx.2.le, log_pos one_lt_two]
    · rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have h := tsum_le_tsum hb
  rw [ENNReal.tsum_mul_right, ← PMF.extendedEntropy_eq_tsum, hp,
    ENNReal.top_mul (ENNReal.ofReal_pos.mpr (log_pos one_lt_two)).ne', ENNReal.tsum_mul_left] at h
  rw [paired_sum, lintegral_sum_measure]
  by_contra hn
  exact (ENNReal.mul_ne_top (by simp : (2 : ℝ≥0∞) ≠ ⊤) hn) (top_unique h)

private lemma log_test_bound {R : Measure ℝ} [IsProbabilityMeasure R] (ha : R ≪ volume)
    {g : ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) :
    (∫⁻ z, ENNReal.ofReal (log (g z)) ∂R) ≤
      (∫⁻ z, ENNReal.ofReal (log (R.rnDeriv volume z).toReal) ∂R) +
        ∫⁻ z, ENNReal.ofReal (g z) := by
  let r := R.rnDeriv volume
  let f := fun z => ENNReal.ofReal (g z) / r z
  have hf : Measurable f := hg.ennreal_ofReal.div (Measure.measurable_rnDeriv _ _)
  have h : (∫⁻ z, ENNReal.ofReal (log (g z)) ∂R) ≤
      ∫⁻ z, ENNReal.ofReal (log (r z).toReal) + f z ∂R := by
    apply lintegral_mono_ae
    filter_upwards [Measure.rnDeriv_pos ha, ha.ae_le (Measure.rnDeriv_ne_top R volume)]
      with z hz hz'
    have hpos := ENNReal.toReal_pos hz.ne' hz'
    by_cases hn : g z = 0
    · simp [hn]
    have htest := lt_of_le_of_ne (hg0 z) (Ne.symm hn)
    have he := log_le_sub_one_of_pos (div_pos htest hpos)
    rw [log_div htest.ne' hpos.ne'] at he
    refine (ENNReal.ofReal_le_ofReal (q := log (r z).toReal + g z / (r z).toReal)
      (by change log (g z) - log (r z).toReal ≤ _ at he; linarith)).trans
      (ENNReal.ofReal_add_le.trans ?_)
    unfold f
    rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_toReal hz']
  rw [lintegral_add_right _ hf, ← lintegral_rnDeriv_mul ha hf.aemeasurable] at h
  exact h.trans (add_le_add le_rfl (lintegral_mono fun _ => ENNReal.mul_div_le))

private lemma mixture_undefined (hp : PMF.extendedEntropy p = ⊤)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hQ : Q ≪ volume)
    [IsProbabilityMeasure (volume.restrict (⋃ n, spike p n))]
    {R : Measure ℝ} [IsProbabilityMeasure R]
    (hR : R = (2 : ℝ≥0∞)⁻¹ • (Q ∗ volume.restrict (⋃ n, spike p n) +
      (paired p).map (fun z => z.1 + z.2))) :
    extendedDiffEntropy R volume = none := by
  let P := volume.restrict (⋃ n, spike p n)
  let B := (paired p).map (fun z => z.1 + z.2)
  have ha : R ≪ volume := by
    rw [hR]
    exact Measure.smul_absolutelyContinuous.trans
      ((Measure.absolutelyContinuous_of_le
        (conv_le Q P Measure.restrict_le_self)).add_left (paired_ac p))
  have hd : Q ∗ P ≪ R := by
    rw [hR]
    exact (Measure.AbsolutelyContinuous.rfl.add_right B).trans
      (Measure.absolutelyContinuous_smul (by simp))
  have hx := cross_infinite p hp Q hQ (Measure.measurable_rnDeriv R volume)
    (by rw [Measure.lintegral_rnDeriv ha, measure_univ]; exact ENNReal.one_ne_top)
    (hd.ae_le ((Measure.rnDeriv_pos ha).and (ha.ae_le (Measure.rnDeriv_ne_top _ _))))
  have h₁ : (∫⁻ z, ENNReal.ofReal (-log (R.rnDeriv volume z).toReal) ∂R) = ⊤ := by
    conv_lhs => arg 1; rw [hR]
    rw [lintegral_smul_measure, lintegral_add_measure, hx]
    simp
  have hb := log_test_bound ha test_measurable fun z =>
    indicator_nonneg (s := Ioo (0 : ℝ) 2)
      (fun _ ht => mul_nonneg (by norm_num) (rpow_nonneg ht.1.le _)) z
  conv_lhs at hb => rw [hR, lintegral_smul_measure, lintegral_add_measure, test_infinite p hp]
  simp only [add_top, smul_eq_mul, ENNReal.mul_top (by simp : (2 : ℝ≥0∞)⁻¹ ≠ 0)] at hb
  have h₂ := (ENNReal.add_eq_top.mp (top_unique hb)).resolve_right test_finite
  rw [extendedDiffEntropy_eq_expectation ha]
  simp [h₁, h₂]

end EntropySum

open EntropySum in
/-- Two real variables with densities and finite entropy can have a sum with
undefined differential entropy ([PolyanskiyWu2025], p. 27). The variables
here are dependent. Both marginal entropies are zero. -/
public theorem exists_extendedDiffEntropy_sum_eq_none :
    ∃ J : Measure (ℝ × ℝ), IsProbabilityMeasure J ∧ J ≠ J.fst.prod J.snd ∧
      extendedDiffEntropy J.fst volume = some 0 ∧
      extendedDiffEntropy J.snd volume = some 0 ∧
      extendedDiffEntropy (J.map (fun z => z.1 + z.2)) volume = none := by
  obtain ⟨p, _, _, _, hp⟩ := PMF.exists_logTail_extendedEntropy_eq_top
  let S := ⋃ n, spike p n
  have hs : MeasurableSet S := MeasurableSet.iUnion fun _ => measurableSet_Ico
  have hv : volume S = 1 := spike_mass p
  have : IsProbabilityMeasure (volume.restrict S) := ⟨by simp [hv]⟩
  have : IsProbabilityMeasure (paired p) := by
    constructor
    simpa [Measure.fst, Measure.map_apply measurable_fst] using
      congrArg (fun μ : Measure ℝ => μ univ) (paired_fst p)
  obtain ⟨T, ht, hT⟩ := paired_snd p
  have hu : volume T = 1 := by
    simpa [hT] using measure_univ (μ := (paired p).snd)
  let A := (paired p).fst.prod (paired p).snd
  let J := (2 : ℝ≥0∞)⁻¹ • (A + paired p)
  have : IsProbabilityMeasure J := ⟨by simp [J, smul_eq_mul, ENNReal.inv_two_add_inv_two]⟩
  have hf : J.fst = (paired p).fst := by
    rw [Measure.fst, Measure.map_smul _ (by fun_prop), ← Measure.fst,
      Measure.fst_add, Measure.fst_prod, smul_add, ← add_smul,
      ENNReal.inv_two_add_inv_two, one_smul]
  have hg : J.snd = (paired p).snd := by
    rw [Measure.snd, Measure.map_smul _ (by fun_prop), ← Measure.snd,
      Measure.snd_add, Measure.snd_prod, smul_add, ← add_smul,
      ENNReal.inv_two_add_inv_two, one_smul]
  have hd : (paired p).snd ≪ volume := by
    rw [hT]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hsum : extendedDiffEntropy (J.map (fun z => z.1 + z.2)) volume = none := by
    apply mixture_undefined p hp _ hd
    rw [Measure.map_smul _ measurable_add.aemeasurable, Measure.map_add _ _ measurable_add,
      Measure.conv_comm, ← paired_fst]
    rfl
  refine ⟨J, this, ?_, ?_, ?_, hsum⟩
  · intro heq
    rw [hf, hg, paired_fst] at heq
    rw [heq] at hsum
    change extendedDiffEntropy (volume.restrict S ∗ (paired p).snd) volume = none at hsum
    rw [Measure.conv_comm, entropy_sum_infinite p hp _ hd] at hsum
    contradiction
  · rw [hf, paired_fst]
    exact uniform_zero hs hv
  · rw [hg, hT]
    exact uniform_zero ht hu

open EntropySum in
/-- Independence rules out the undefined sum in the preceding example. A single
summand with defined entropy above negative infinity suffices. -/
public theorem extendedDiffEntropy_conv_ne_none {P : Measure ℝ} [IsProbabilityMeasure P]
    {v : EReal} (hv : v ≠ ⊥) (hp : extendedDiffEntropy P volume = some v)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    extendedDiffEntropy (P ∗ Q) volume ≠ none := by
  have ha : P ≪ volume := by
    by_contra h
    rw [extendedDiffEntropy_of_not_ac h] at hp
    exact hv (Option.some.inj hp.symm)
  have hn : (∫⁻ z, ENNReal.ofReal (log (P.rnDeriv volume z).toReal) ∂P) ≠ ⊤ := by
    intro h
    rw [extendedDiffEntropy_eq_expectation ha] at hp
    simp only [h, EReal.coe_ennreal_top, EReal.sub_top] at hp
    split at hp
    · contradiction
    · exact hv (Option.some.inj hp.symm)
  rw [Measure.conv_comm]
  have hc : Q ∗ P ≪ volume := Measure.conv_absolutelyContinuous ha
  let r := (Q ∗ P).rnDeriv volume
  have hr : Measurable r := Measure.measurable_rnDeriv _ _
  have hi : (∫⁻ z, ENNReal.ofReal (log (r z).toReal) ∂Q ∗ P) ≠ ⊤ := by
    rw [Measure.lintegral_conv (by fun_prop)]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hn, ENNReal.one_ne_top⟩) ?_
    conv_rhs => rw [← mul_one (_ + _), ← measure_univ (μ := Q), ← lintegral_const]
    apply lintegral_mono
    intro y
    refine (log_test_bound ha (g := fun x => (r (y + x)).toReal)
      (by fun_prop) (fun _ => ENNReal.toReal_nonneg)).trans (add_le_add le_rfl ?_)
    refine (lintegral_mono fun x => ENNReal.ofReal_toReal_le).trans ?_
    rw [lintegral_add_left_eq_self r]
    exact Measure.lintegral_rnDeriv_le.trans_eq (by simp)
  rw [extendedDiffEntropy_eq_expectation hc]
  simp [show (∫⁻ z, ENNReal.ofReal (log ((Q ∗ P).rnDeriv volume z).toReal) ∂Q ∗ P) ≠ ⊤ from hi]

end Cslib.Probability
