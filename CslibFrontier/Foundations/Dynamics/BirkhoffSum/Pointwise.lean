/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Dynamics/BirkhoffSum/Pointwise.lean`, via mathlib4#42078)

public import CslibFrontier.Init
public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import CslibFrontier.Foundations.Dynamics.BirkhoffSum.MeanErgodicL1
import Mathlib.Dynamics.BirkhoffSum.Maximal
import Mathlib.Dynamics.BirkhoffSum.QuasiMeasurePreserving
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated

/-!
# Birkhoff's pointwise ergodic theorem

For a measure-preserving map `T` of a finite measure space and an integrable `f`, the Birkhoff
averages `(1/N) ∑_{n<N} f ∘ Tⁿ` converge almost everywhere and in `L¹` to a `T`-invariant
integrable function with the same integral as `f`; if `T` is ergodic on a probability space, the
limit is `∫ f` almost everywhere [Einsiedler and Ward, Theorem 2.30, p. 44][EinsiedlerWard2011].
The source states this for probability spaces.

The proof is the source's first proof (pp. 45–46). For rationals `β < α` the set of points whose
averages are frequently above `α` and frequently below `β` is `T`-invariant; the maximal ergodic
theorem restricted to that set (Theorem 2.24, from Mathlib's `setIntegral_birkhoffSumSup_nonneg`
applied to the restricted measure) gives `α μ(E) ≤ ∫_E f ≤ β μ(E)`, so the set is null. Hence the
averages cannot oscillate, and a subsequence converging almost everywhere to the `L¹` limit of
Corollary 2.22 forces the whole sequence to converge to it.

## Relation to mathlib4#42078

The open Mathlib PR [mathlib4#42078](https://github.com/leanprover-community/mathlib4/pull/42078)
adds the pointwise ergodic theorem to Mathlib's `Dynamics/BirkhoffSum` directory, on probability
spaces and for normed-space-valued functions, with the limit identified as the conditional
expectation onto the invariant σ-algebra, by a different route. This file is not a competing
candidate: upstream should go through that PR. The differences are recorded here. This file follows
Einsiedler and Ward's first proof (rational oscillation sets and the maximal ergodic theorem on an
invariant set), works on a finite measure space with real-valued functions, states the limit as an
existential invariant integrable function together with `L¹` convergence and `∫ f' = ∫ f`, and adds
the ergodic corollary. `L¹` convergence, finite (rather than probability) measures and the ergodic
corollary are what that PR lacks.

## Main results

* `Cslib.ForMathlib.MeasureTheory.MeasurePreserving.ae_tendsto_birkhoffAverage`: Birkhoff's
  pointwise ergodic theorem.
* `Cslib.ForMathlib.Ergodic.ae_tendsto_birkhoffAverage_integral`: for an ergodic map of a
  probability space the limit is the space average.

## References

* [M. Einsiedler, T. Ward, *Ergodic Theory with a view towards Number Theory*][EinsiedlerWard2011],
  GTM 259, §2.6, pp. 38 and 44–46.
-/

public section

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace Cslib.ForMathlib.MeasureTheory.MeasurePreserving

variable {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} {T : X → X}

/-- Points whose Birkhoff averages of `g` are frequently above some rational `q > a`. -/
private def upSet (T : X → X) (g : X → ℝ) (a : ℝ) : Set X :=
  {x | ∃ q : ℚ, a < q ∧ ∃ᶠ n in atTop, (q : ℝ) < birkhoffAverage ℝ T g n x}

private theorem natCast_mul_birkhoffAverage (g : X → ℝ) (n : ℕ) (x : X) :
    (n : ℝ) * birkhoffAverage ℝ T g n x = birkhoffSum T g n x := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [birkhoffAverage, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (by exact_mod_cast hn), one_mul]

/-- The recursion `(n + 1) Aₙ₊₁ g (x) = g x + n Aₙ g (T x)`, equation (2.21) of the source. -/
private theorem succ_mul_birkhoffAverage_succ (g : X → ℝ) (n : ℕ) (x : X) :
    ((n : ℝ) + 1) * birkhoffAverage ℝ T g (n + 1) x =
      g x + n * birkhoffAverage ℝ T g n (T x) := by
  rw [← Nat.cast_succ, natCast_mul_birkhoffAverage, natCast_mul_birkhoffAverage,
    birkhoffSum_succ_apply']

/-- Frequently being above `q'` at `T x` gives frequently being above any `q'' < q'` at `x`. -/
private theorem frequently_lt_of_frequently_lt_comp (g : X → ℝ) (x : X) {q' q'' : ℝ}
    (hq : q'' < q') (h : ∃ᶠ n in atTop, q' < birkhoffAverage ℝ T g n (T x)) :
    ∃ᶠ n in atTop, q'' < birkhoffAverage ℝ T g n x := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((q'' - g x) / (q' - q''))
  have hev : ∀ᶠ n : ℕ in atTop, q'' - g x < n * (q' - q'') := by
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [div_lt_iff₀ (sub_pos.2 hq)] at hN
    nlinarith [(Nat.cast_le (α := ℝ)).2 hn, sub_pos.2 hq]
  refine (tendsto_add_atTop_nat 1).frequently ((h.and_eventually hev).mono ?_)
  rintro n ⟨h1, h2⟩
  have key := succ_mul_birkhoffAverage_succ (T := T) g n x
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have : (n : ℝ) * q' ≤ n * birkhoffAverage ℝ T g n (T x) := by gcongr
  by_contra hle
  push Not at hle
  nlinarith

/-- Frequently being above `q` at `x` gives frequently being above any `q'' < q` at `T x`. -/
private theorem frequently_lt_comp_of_frequently_lt (g : X → ℝ) (x : X) {q q'' : ℝ}
    (hq : q'' < q) (h : ∃ᶠ n in atTop, q < birkhoffAverage ℝ T g n x) :
    ∃ᶠ n in atTop, q'' < birkhoffAverage ℝ T g n (T x) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((g x - q) / (q - q''))
  have hev : ∀ᶠ n : ℕ in atTop, g x - q < n * (q - q'') := by
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [div_lt_iff₀ (sub_pos.2 hq)] at hN
    nlinarith [(Nat.cast_le (α := ℝ)).2 hn, sub_pos.2 hq]
  have h' : ∃ᶠ n in atTop, q < birkhoffAverage ℝ T g (n + 1) x := by
    rw [frequently_atTop] at h ⊢
    intro N
    obtain ⟨m, hm, hq'⟩ := h (N + 1)
    exact ⟨m - 1, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
  refine ((h'.and_eventually (hev.and (eventually_ge_atTop 1))).mono ?_)
  rintro n ⟨h1, h2, hn1⟩
  have key := succ_mul_birkhoffAverage_succ (T := T) g n x
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  by_contra hle
  push Not at hle
  have : (n : ℝ) * birkhoffAverage ℝ T g n (T x) ≤ n * q'' := by gcongr
  nlinarith

/-- The set `upSet T g a` is `T`-invariant, as in (2.22) of the source. -/
private theorem preimage_upSet (g : X → ℝ) (a : ℝ) : T ⁻¹' upSet T g a = upSet T g a := by
  ext x
  simp only [Set.mem_preimage, upSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, hq, h⟩
    obtain ⟨r, har, hrq⟩ := exists_rat_btwn hq
    exact ⟨r, har, frequently_lt_of_frequently_lt_comp g x (by exact_mod_cast hrq) h⟩
  · rintro ⟨q, hq, h⟩
    obtain ⟨r, har, hrq⟩ := exists_rat_btwn hq
    exact ⟨r, har, frequently_lt_comp_of_frequently_lt g x (by exact_mod_cast hrq) h⟩

private theorem measurableSet_upSet (hT : Measurable T) {g : X → ℝ} (hg : Measurable g) (a : ℝ) :
    MeasurableSet (upSet T g a) := by
  have h : upSet T g a = ⋃ q : {q : ℚ // a < q},
      limsup (fun n => {x | ((q : ℚ) : ℝ) < birkhoffAverage ℝ T g n x}) atTop := by
    ext x
    simp [upSet, mem_limsup_iff_frequently_mem]
  rw [h]
  exact MeasurableSet.iUnion fun q => MeasurableSet.measurableSet_limsup fun n =>
    measurableSet_lt measurable_const (measurable_birkhoffAverage hT hg)

/-- **The maximal ergodic theorem on an invariant set** ([EinsiedlerWard2011] Theorem 2.24, the
clause for `T⁻¹ A = A`): if `E` is `T`-invariant and every point of `E` has averages frequently
above some rational `q > a`, then `a μ(E) ≤ ∫_E g`. -/
private theorem mul_measureReal_le_setIntegral [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {g : X → ℝ} (hg : Integrable g μ) {a : ℝ} {E : Set X} (hE : MeasurableSet E)
    (hinv : T ⁻¹' E = E) (hsub : E ⊆ upSet T g a) :
    a * μ.real E ≤ ∫ x in E, g x ∂μ := by
  have hTE : MeasurePreserving T (μ.restrict E) (μ.restrict E) := by
    simpa only [hinv] using hT.restrict_preimage hE
  have hint : Integrable (g - fun _ => a) (μ.restrict E) :=
    hg.integrableOn.sub (integrable_const a)
  have hmax := setIntegral_birkhoffSumSup_nonneg (μ.restrict E) hTE hint
  have hpos : ∀ x ∈ E, 0 < birkhoffSumSup T (g - fun _ => a) x := by
    intro x hx
    obtain ⟨q, haq, hfr⟩ := hsub hx
    obtain ⟨n, hq, hn1⟩ := (hfr.and_eventually (eventually_ge_atTop 1)).exists
    refine lt_of_lt_of_le ?_
      (le_iSup (fun n => ((birkhoffSum T (g - fun _ => a) n x : ℝ) : EReal)) n)
    rw [EReal.coe_pos]
    have hsum : birkhoffSum T (g - fun _ => a) n x = n * (birkhoffAverage ℝ T g n x - a) := by
      rw [mul_sub, natCast_mul_birkhoffAverage]
      simp [birkhoffSum, Finset.sum_sub_distrib]
    rw [hsum]
    have hn : (0 : ℝ) < n := by exact_mod_cast hn1
    have : a < birkhoffAverage ℝ T g n x := haq.trans hq
    positivity
  have hrestr : (μ.restrict E).restrict {x | 0 < birkhoffSumSup T (g - fun _ => a) x} =
      μ.restrict E :=
    Measure.restrict_eq_self_of_ae_mem ((ae_restrict_mem hE).mono hpos)
  rw [hrestr] at hmax
  simp only [Pi.sub_apply] at hmax
  rw [integral_sub hg.integrableOn (integrable_const a), setIntegral_const, smul_eq_mul] at hmax
  linarith

/-- For rationals `β < α`, almost no point has averages frequently above `α` and frequently below
`β` ([EinsiedlerWard2011] (2.23) and (2.24)). -/
private theorem measure_upSet_inter_upSet_neg [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {g : X → ℝ} (hgm : Measurable g) (hg : Integrable g μ) {α β : ℝ} (hβα : β < α) :
    μ (upSet T g α ∩ upSet T (-g) (-β)) = 0 := by
  set E := upSet T g α ∩ upSet T (-g) (-β)
  have hE : MeasurableSet E := (measurableSet_upSet hT.measurable hgm α).inter
    (measurableSet_upSet hT.measurable hgm.neg (-β))
  have hinv : T ⁻¹' E = E := by simp only [E, Set.preimage_inter, preimage_upSet]
  have h1 := mul_measureReal_le_setIntegral hT hg hE hinv Set.inter_subset_left
  have h2 := mul_measureReal_le_setIntegral hT hg.neg hE hinv Set.inter_subset_right
  simp only [Pi.neg_apply, integral_neg] at h2
  have h0 : μ.real E = 0 := le_antisymm (by nlinarith [measureReal_nonneg (μ := μ) (s := E)])
    measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top μ E)).1 h0

/-- If the averages at `x` do not oscillate across any pair of rationals and a subsequence
converges to `c`, the whole sequence converges to `c`. -/
private theorem tendsto_of_notMem_upSet {g : X → ℝ} {x : X} {c : ℝ} {ns : ℕ → ℕ}
    (hns : StrictMono ns)
    (hsub : Tendsto (fun i => birkhoffAverage ℝ T g (ns i) x) atTop (𝓝 c))
    (hosc : ∀ α β : ℚ, β < α → x ∉ upSet T g α ∩ upSet T (-g) (-β)) :
    Tendsto (fun n => birkhoffAverage ℝ T g n x) atTop (𝓝 c) := by
  have hneg : ∀ n, birkhoffAverage ℝ T (-g) n x = -birkhoffAverage ℝ T g n x := fun n => by
    simp only [birkhoffAverage_neg, Pi.neg_apply]
  rw [tendsto_order]
  constructor
  · intro a hac
    by_contra hne
    rw [not_eventually] at hne
    obtain ⟨r1, h1, h1'⟩ := exists_rat_btwn hac
    obtain ⟨r2, h2, h2'⟩ := exists_rat_btwn h1'
    obtain ⟨r3, h3, h3'⟩ := exists_rat_btwn h2'
    obtain ⟨r4, h4, h4'⟩ := exists_rat_btwn h3'
    refine hosc r3 r2 (by exact_mod_cast h3) ⟨⟨r4, by exact_mod_cast h4, ?_⟩, ⟨-r1, ?_, ?_⟩⟩
    · exact hns.tendsto_atTop.frequently (hsub.eventually (lt_mem_nhds h4')).frequently
    · push_cast
      linarith
    · refine hne.mono fun n hn => ?_
      rw [hneg]
      push_cast
      linarith [not_lt.1 hn]
  · intro b hcb
    by_contra hne
    rw [not_eventually] at hne
    obtain ⟨r1, h1, h1'⟩ := exists_rat_btwn hcb
    obtain ⟨r2, h2, h2'⟩ := exists_rat_btwn h1'
    obtain ⟨r3, h3, h3'⟩ := exists_rat_btwn h2'
    obtain ⟨r4, h4, h4'⟩ := exists_rat_btwn h3'
    refine hosc r3 r2 (by exact_mod_cast h3) ⟨⟨r4, by exact_mod_cast h4, ?_⟩, ⟨-r1, ?_, ?_⟩⟩
    · refine hne.mono fun n hn => ?_
      linarith [not_lt.1 hn]
    · push_cast
      linarith
    · refine hns.tendsto_atTop.frequently
        ((hsub.eventually (gt_mem_nhds h1)).mono fun i hi => ?_).frequently
      rw [hneg]
      push_cast
      linarith

private theorem integral_birkhoffAverage (hT : MeasurePreserving T μ μ) {f : X → ℝ}
    (hf : Integrable f μ) {n : ℕ} (hn : n ≠ 0) :
    ∫ x, birkhoffAverage ℝ T f n x ∂μ = ∫ x, f x ∂μ := by
  have hk : ∀ k, ∫ x, f (T^[k] x) ∂μ = ∫ x, f x ∂μ := fun k => by
    rw [← integral_map (hT.iterate k).aemeasurable
      (by rw [(hT.iterate k).map_eq]; exact hf.aestronglyMeasurable), (hT.iterate k).map_eq]
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  rw [integral_const_mul,
    integral_finsetSum (range n) (f := fun k x => f (T^[k] x)) fun k _ =>
      (hT.iterate k).integrable_comp_of_integrable hf]
  simp only [hk, sum_const, card_range, nsmul_eq_mul]
  field_simp

/-- **Birkhoff's pointwise ergodic theorem** ([EinsiedlerWard2011], Theorem 2.30, p. 44): for a
measure-preserving map of a finite measure space and an integrable `f`, the Birkhoff averages
converge almost everywhere and in `L¹` to an almost everywhere `T`-invariant integrable `f'` with
`∫ f' = ∫ f`. The source states this for probability spaces. -/
theorem ae_tendsto_birkhoffAverage [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : X → ℝ} (hf : Integrable f μ) :
    ∃ f' : X → ℝ, Integrable f' μ ∧ f' ∘ T =ᵐ[μ] f' ∧
      (∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T f n x) atTop (𝓝 (f' x))) ∧
      Tendsto (fun n => eLpNorm (birkhoffAverage ℝ T f n - f') 1 μ) atTop (𝓝 0) ∧
      ∫ x, f' x ∂μ = ∫ x, f x ∂μ := by
  obtain ⟨f', hf'i, hf'inv, hL1⟩ := exists_tendsto_birkhoffAverage_L1 hT hf
  refine ⟨f', hf'i, hf'inv, ?_, hL1, ?_⟩
  · -- work with a measurable representative `g` of `f`
    set g := hf.aestronglyMeasurable.mk f
    have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
    have hgm : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hAe : ∀ᵐ x ∂μ, ∀ n, birkhoffAverage ℝ T f n x = birkhoffAverage ℝ T g n x :=
      ae_all_iff.2 fun n =>
        MeasureTheory.QuasiMeasurePreserving.birkhoffAverage_ae_eq_of_ae_eq ℝ
          hT.quasiMeasurePreserving hfg n
    -- a subsequence converges almost everywhere to the `L¹` limit (Corollary A.12)
    obtain ⟨ns, hns, hsub⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hL1).exists_seq_tendsto_ae
    have hosc : ∀ᵐ x ∂μ, ∀ q : ℚ × ℚ, q.2 < q.1 → x ∉ upSet T g q.1 ∩ upSet T (-g) (-q.2) := by
      rw [ae_all_iff]
      intro q
      by_cases hq : q.2 < q.1
      · have h0 := measure_upSet_inter_upSet_neg hT hgm (hf.congr hfg)
          (by exact_mod_cast hq : ((q.2 : ℚ) : ℝ) < q.1)
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx _ using hx
      · exact Eventually.of_forall fun x h => absurd h hq
    filter_upwards [hAe, hsub, hosc] with x hxe hxs hxo
    simp only [hxe] at hxs ⊢
    exact tendsto_of_notMem_upSet hns hxs fun α β h => hxo (α, β) h
  · have hconst : ∀ᶠ n in atTop, ∫ x, birkhoffAverage ℝ T f n x ∂μ = ∫ x, f x ∂μ :=
      (eventually_ge_atTop 1).mono fun n hn => integral_birkhoffAverage hT hf (by omega)
    have hlim : Tendsto (fun n => ∫ x, birkhoffAverage ℝ T f n x ∂μ) atTop
        (𝓝 (∫ x, f' x ∂μ)) :=
      tendsto_integral_of_L1' f'
        (Eventually.of_forall fun n => integrable_birkhoffAverage hT hf) hL1
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hconst.mono fun n h => h.symm))

end Cslib.ForMathlib.MeasureTheory.MeasurePreserving

namespace Cslib.ForMathlib.Ergodic

open Cslib.ForMathlib.MeasureTheory.MeasurePreserving

variable {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} {T : X → X}

/-- **Birkhoff's theorem for ergodic maps** ([EinsiedlerWard2011], Theorem 2.30, p. 44): if `T` is
ergodic on a probability space, the Birkhoff averages of an integrable `f` converge almost
everywhere to `∫ f`. -/
theorem ae_tendsto_birkhoffAverage_integral [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    {f : X → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T f n x) atTop (𝓝 (∫ y, f y ∂μ)) := by
  obtain ⟨f', hf'i, hf'inv, hae, -, hint⟩ := ae_tendsto_birkhoffAverage hT.toMeasurePreserving hf
  obtain ⟨c, hc⟩ :=
    hT.ae_eq_const_of_ae_eq_comp₀ hf'i.aestronglyMeasurable.aemeasurable.nullMeasurable hf'inv
  have hcint : c = ∫ y, f y ∂μ := by
    rw [← hint, integral_congr_ae hc]
    simp
  filter_upwards [hae, hc] with x hx hcx
  rwa [hcx, Function.const_apply, hcint] at hx

end Cslib.ForMathlib.Ergodic
