/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Hypothesis-testing trade-off functions

For two probability measures `P` and `Q` on a measurable space `Ω`, the *trade-off function*
`tradeOff P Q α` is the minimum achievable type II error `1 - ∫ φ dQ` over measurable randomized
rejection rules `φ : Ω → [0, 1]` whose type I error `∫ φ dP` is at most `α`
([DongRothSu2022, Definition 2.1, p. 6]).

This module develops the measure-level theory of trade-off functions independently of differential
privacy so that both continuous laws (such as real Gaussians) and discrete laws (`PMF.toMeasure`)
share one interface:

* **Basic regularity:** `tradeOff` is nonnegative, bounded above by `1 - α`, antitone, convex, and
  equals `1 - α` when `P = Q` (`tradeOff_nonneg`, `tradeOff_le_one_sub`, `tradeOff_antitoneOn`,
  `tradeOff_convexOn`, `tradeOff_self`).
* **Data processing:** deterministic measurable maps and Markov kernels (`Measure.bind`) cannot
  decrease `tradeOff` (`tradeOff_map_ge`, `tradeOff_bind_ge`, [DongRothSu2022, Lemma 2.9, p. 10 &
  p. 35]); measurable equivalences and tensoring with an identical independent factor preserve it
  (`tradeOff_map_equiv`, `tradeOff_prod_self_right`).
* **Neyman–Pearson sufficiency:** any threshold test `ψ` satisfying the likelihood-ratio condition
  with respect to a common dominating measure attains `tradeOff P Q (∫ ψ dP) = 1 - ∫ ψ dQ`
  (`tradeOff_eq_of_neymanPearson`, sufficiency direction of [DongRothSu2022, Theorem A.1, p. 33]).
* **`(ε, δ)`-closeness and primal–dual equivalence:** `approxDPTradeOff ε δ` ([DongRothSu2022,
  eq. (5), p. 7]) characterizes symmetric `(ε, δ)`-event bounds (`approxClose_iff_tradeOff_ge`,
  [DongRothSu2022, Proposition 2.5, p. 8]), and a symmetric trade-off function `f` is equivalent via
  its convex conjugate `tradeOffConj` ([DongRothSu2022, eq. (8), p. 11]) to the family of
  `(ε, 1 + f*(-e^ε))`-event bounds over all `ε ≥ 0` (`tradeOff_ge_iff_forall_approxClose`,
  [DongRothSu2022, Propositions 2.11–2.12, pp. 11 & 36]).
* **Group composition:** chaining `T(P, Q) ≥ f` and `T(Q, R) ≥ g` yields
  `T(P, R) ≥ fun α => g (1 - f α)` (`tradeOff_ge_comp_of_ge`, [DongRothSu2022, Lemma A.5, p. 38]).

## Main definitions

* `Cslib.Probability.tradeOff`: optimal type II error at type I level `α`.
* `Cslib.Probability.IsTradeOffFunction`: takes the Proposition 2.2 characterization (convex,
  continuous, antitone `f : [0, 1] → [0, 1]` with `f α ≤ 1 - α`, [DongRothSu2022, p. 6]) as its
  definition (continuity at `0` of general `tradeOff P Q` and the `[0, 1]` realization construction
  are not formalized).
* `Cslib.Probability.tradeOffInv`: left-continuous inverse `f⁻¹(α) = inf {t ∈ [0, 1] | f t ≤ α}`
  ([DongRothSu2022, eq. (4), p. 7]).
* `Cslib.Probability.IsSymmetricTradeOff`: symmetric trade-off function (`f⁻¹ = f` on `[0, 1]`).
* `Cslib.Probability.approxDPTradeOff`: piecewise-linear `(ε, δ)` trade-off function `f_{ε,δ}`.
* `Cslib.Probability.tradeOffConj`: convex conjugate restricted to `[0, 1]`.
* `Cslib.Probability.tradeOffComp`: group-privacy composition `f ˆ◦ g (α) = f (1 - g α)`.

## References

* [DongRothSu2022]
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Cslib.Probability

/-! ### Core definition and basic properties -/

section Basic

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The **trade-off function** `T(P, Q)(α)` of two probability measures `P` and `Q` at level `α`:
the infimum of type II error `1 - ∫ φ ∂Q` over all measurable randomized tests `φ : Ω → [0, 1]`
with type I error `∫ φ ∂P ≤ α` ([DongRothSu2022, Definition 2.1, p. 6]). -/
@[expose] noncomputable def tradeOff (P Q : Measure Ω) (α : ℝ) : ℝ :=
  sInf {β : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧ (∀ ω, 0 ≤ φ ω) ∧ (∀ ω, φ ω ≤ 1) ∧
    (∫ ω, φ ω ∂P) ≤ α ∧ β = 1 - ∫ ω, φ ω ∂Q}

private theorem integrable_of_bounds {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : Ω → ℝ}
    (hφm : Measurable φ) (hφ0 : ∀ ω, 0 ≤ φ ω) (hφ1 : ∀ ω, φ ω ≤ 1) :
    Integrable φ μ :=
  Integrable.of_mem_Icc 0 1 hφm.aemeasurable (Filter.Eventually.of_forall fun ω => ⟨hφ0 ω, hφ1 ω⟩)

private theorem integral_le_one_of_bounds {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : Ω → ℝ}
    (hφ1 : ∀ ω, φ ω ≤ 1) :
    ∫ ω, φ ω ∂μ ≤ 1 := by
  by_cases hi : Integrable φ μ
  · calc ∫ ω, φ ω ∂μ ≤ ∫ _ω, (1 : ℝ) ∂μ := integral_mono hi (integrable_const 1) hφ1
      _ = 1 := by simp
  · rw [integral_undef hi]
    exact zero_le_one

private theorem tradeOff_eq_zero_of_neg (P Q : Measure Ω) {α : ℝ} (hα : ¬ 0 ≤ α) :
    tradeOff P Q α = 0 := by
  have hemp : {β : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧ (∀ ω, 0 ≤ φ ω) ∧ (∀ ω, φ ω ≤ 1) ∧
      (∫ ω, φ ω ∂P) ≤ α ∧ β = 1 - ∫ ω, φ ω ∂Q} = ∅ := by
    ext β
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro φ _ hφ0 _ hP _
    exact hα ((integral_nonneg hφ0).trans hP)
  simp [tradeOff, hemp]

private theorem tradeOffSet_bddBelow (P Q : Measure Ω) [IsProbabilityMeasure Q] (α : ℝ) :
    BddBelow {β : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧ (∀ ω, 0 ≤ φ ω) ∧ (∀ ω, φ ω ≤ 1) ∧
      (∫ ω, φ ω ∂P) ≤ α ∧ β = 1 - ∫ ω, φ ω ∂Q} := by
  refine ⟨0, ?_⟩
  rintro β ⟨φ, _, _, hφ1, -, rfl⟩
  linarith [integral_le_one_of_bounds (μ := Q) hφ1]

private theorem tradeOffSet_nonempty (P Q : Measure Ω) {α : ℝ} (hα : 0 ≤ α) :
    {β : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧ (∀ ω, 0 ≤ φ ω) ∧ (∀ ω, φ ω ≤ 1) ∧
      (∫ ω, φ ω ∂P) ≤ α ∧ β = 1 - ∫ ω, φ ω ∂Q}.Nonempty :=
  ⟨1, fun _ => 0, measurable_const, fun _ => le_rfl, fun _ => zero_le_one, by simpa using hα,
    by simp⟩

/-- Any admissible randomized test `φ` gives an upper bound on `tradeOff P Q α`. -/
theorem tradeOff_le_of_test (P Q : Measure Ω) [IsProbabilityMeasure Q] {α : ℝ} {φ : Ω → ℝ}
    (hφm : Measurable φ) (hφ0 : ∀ ω, 0 ≤ φ ω) (hφ1 : ∀ ω, φ ω ≤ 1)
    (hα : ∫ ω, φ ω ∂P ≤ α) :
    tradeOff P Q α ≤ 1 - ∫ ω, φ ω ∂Q :=
  csInf_le (tradeOffSet_bddBelow P Q α) ⟨φ, hφm, hφ0, hφ1, hα, rfl⟩

/-- Deterministic event test upper bound: for any measurable set `A`,
`tradeOff P Q (P.real A) ≤ 1 - Q.real A`. -/
theorem tradeOff_le_one_sub_measureReal (P Q : Measure Ω) [IsProbabilityMeasure Q]
    {A : Set Ω} (hA : MeasurableSet A) :
    tradeOff P Q (P.real A) ≤ 1 - Q.real A := by
  have hP : ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω ∂P = P.real A := by
    rw [integral_indicator_const _ hA, smul_eq_mul, mul_one]
  have hQ : ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω ∂Q = Q.real A := by
    rw [integral_indicator_const _ hA, smul_eq_mul, mul_one]
  rw [← hQ]
  exact tradeOff_le_of_test P Q (measurable_const.indicator hA)
    (fun ω => indicator_nonneg (fun _ _ => zero_le_one) ω)
    (fun ω => indicator_le_self' (fun _ _ => zero_le_one) ω) hP.le

/-- Lower-bound characterization of `tradeOff P Q α` for `0 ≤ α`. -/
theorem le_tradeOff_iff (P Q : Measure Ω) [IsProbabilityMeasure Q] {α y : ℝ} (hα : 0 ≤ α) :
    y ≤ tradeOff P Q α ↔
      ∀ φ : Ω → ℝ, Measurable φ → (∀ ω, 0 ≤ φ ω) → (∀ ω, φ ω ≤ 1) →
        (∫ ω, φ ω ∂P) ≤ α → y ≤ 1 - ∫ ω, φ ω ∂Q := by
  constructor
  · intro hy φ hφm hφ0 hφ1 hP
    exact hy.trans (tradeOff_le_of_test P Q hφm hφ0 hφ1 hP)
  · intro h
    refine le_csInf (tradeOffSet_nonempty P Q hα) ?_
    rintro β ⟨φ, hφm, hφ0, hφ1, hP, rfl⟩
    exact h φ hφm hφ0 hφ1 hP

/-- `tradeOff P Q α` is always nonnegative. -/
theorem tradeOff_nonneg (P Q : Measure Ω) [IsProbabilityMeasure Q] (α : ℝ) :
    0 ≤ tradeOff P Q α := by
  by_cases hα : 0 ≤ α
  · exact (le_tradeOff_iff P Q hα).mpr fun φ _ _ hφ1 _ =>
      sub_nonneg.mpr (integral_le_one_of_bounds hφ1)
  · rw [tradeOff_eq_zero_of_neg P Q hα]

/-- `tradeOff P Q α ≤ 1` for every `α : ℝ` (witnessed by `φ = 0` for `0 ≤ α`, and `sInf ∅ = 0`
for `α < 0`). -/
theorem tradeOff_le_one (P Q : Measure Ω) [IsProbabilityMeasure Q] (α : ℝ) :
    tradeOff P Q α ≤ 1 := by
  by_cases hα : 0 ≤ α
  · simpa using tradeOff_le_of_test P Q (φ := fun _ => 0) measurable_const (fun _ => le_rfl)
      (fun _ => zero_le_one) (by simpa using hα)
  · rw [tradeOff_eq_zero_of_neg P Q hα]
    exact zero_le_one

/-- Blindly rejecting with probability `α ∈ [0, 1]` yields `tradeOff P Q α ≤ 1 - α`
([DongRothSu2022, Proposition 2.2, p. 6]). -/
theorem tradeOff_le_one_sub (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOff P Q α ≤ 1 - α := by
  simpa using tradeOff_le_of_test P Q (φ := fun _ => α) measurable_const (fun _ => hα.1)
    (fun _ => hα.2) (by simp)

/-- At level `α = 1`, the always-reject test achieves type II error `0`. -/
theorem tradeOff_one (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tradeOff P Q 1 = 0 :=
  le_antisymm (by simpa using tradeOff_le_one_sub P Q ⟨zero_le_one, le_rfl⟩)
    (tradeOff_nonneg P Q 1)

/-- Identical distributions have trade-off function `Id(α) = 1 - α` on `[0, 1]`. -/
theorem tradeOff_self (P : Measure Ω) [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOff P P α = 1 - α := by
  refine le_antisymm (tradeOff_le_one_sub P P hα) ?_
  exact (le_tradeOff_iff P P hα.1).mpr fun φ _ _ _ hP => by linarith

/-- `tradeOff P Q` is non-increasing on `[0, ∞)` ([DongRothSu2022, Proposition 2.2, p. 6]). -/
theorem tradeOff_antitoneOn (P Q : Measure Ω) [IsProbabilityMeasure Q] :
    AntitoneOn (tradeOff P Q) (Ici (0 : ℝ)) := by
  intro α₁ hα₁ α₂ hα₂ hle
  exact (le_tradeOff_iff P Q hα₁).mpr fun φ hφm hφ0 hφ1 hP =>
    tradeOff_le_of_test P Q hφm hφ0 hφ1 (hP.trans hle)

/-- `tradeOff P Q` is convex on `[0, ∞)` (hence on `[0, 1]`,
[DongRothSu2022, Proposition 2.2, p. 6]). -/
theorem tradeOff_convexOn (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ConvexOn ℝ (Ici (0 : ℝ)) (tradeOff P Q) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro α₁ hα₁ α₂ hα₂ a b ha hb hab
  have hα : 0 ≤ a * α₁ + b * α₂ := by
    have h₁ : 0 ≤ a * α₁ := mul_nonneg ha hα₁
    have h₂ : 0 ≤ b * α₂ := mul_nonneg hb hα₂
    linarith
  have hstep : ∀ φ₁ : Ω → ℝ, Measurable φ₁ → (∀ ω, 0 ≤ φ₁ ω) → (∀ ω, φ₁ ω ≤ 1) →
      (∫ ω, φ₁ ω ∂P) ≤ α₁ →
      ∀ φ₂ : Ω → ℝ, Measurable φ₂ → (∀ ω, 0 ≤ φ₂ ω) → (∀ ω, φ₂ ω ≤ 1) →
      (∫ ω, φ₂ ω ∂P) ≤ α₂ →
      tradeOff P Q (a * α₁ + b * α₂) ≤
        a * (1 - ∫ ω, φ₁ ω ∂Q) + b * (1 - ∫ ω, φ₂ ω ∂Q) := by
    intro φ₁ h₁m h₁0 h₁1 hP₁ φ₂ h₂m h₂0 h₂1 hP₂
    let φ : Ω → ℝ := fun ω => a * φ₁ ω + b * φ₂ ω
    have hφm : Measurable φ := (h₁m.const_mul a).add (h₂m.const_mul b)
    have hφ0 : ∀ ω, 0 ≤ φ ω := fun ω => add_nonneg (mul_nonneg ha (h₁0 ω)) (mul_nonneg hb (h₂0 ω))
    have hφ1 : ∀ ω, φ ω ≤ 1 := fun ω => by
      have : a * φ₁ ω + b * φ₂ ω ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (h₁1 ω) ha) (mul_le_mul_of_nonneg_left (h₂1 ω) hb)
      linarith
    have hP : ∫ ω, φ ω ∂P ≤ a * α₁ + b * α₂ := by
      rw [integral_add ((integrable_of_bounds h₁m h₁0 h₁1).const_mul a)
        ((integrable_of_bounds h₂m h₂0 h₂1).const_mul b),
        integral_const_mul, integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hP₁ ha) (mul_le_mul_of_nonneg_left hP₂ hb)
    have hQ : 1 - ∫ ω, φ ω ∂Q = a * (1 - ∫ ω, φ₁ ω ∂Q) + b * (1 - ∫ ω, φ₂ ω ∂Q) := by
      rw [integral_add ((integrable_of_bounds h₁m h₁0 h₁1).const_mul a)
        ((integrable_of_bounds h₂m h₂0 h₂1).const_mul b),
        integral_const_mul, integral_const_mul]
      linear_combination -hab
    exact (tradeOff_le_of_test P Q hφm hφ0 hφ1 hP).trans_eq hQ
  have h1 : ∀ φ₁ : Ω → ℝ, Measurable φ₁ → (∀ ω, 0 ≤ φ₁ ω) → (∀ ω, φ₁ ω ≤ 1) →
      (∫ ω, φ₁ ω ∂P) ≤ α₁ →
      tradeOff P Q (a * α₁ + b * α₂) - a * (1 - ∫ ω, φ₁ ω ∂Q) ≤ b * tradeOff P Q α₂ := by
    intro φ₁ h₁m h₁0 h₁1 hP₁
    rcases hb.eq_or_lt with rfl | hbpos
    · have ha1 : a = 1 := by linarith
      subst ha1
      simp only [zero_mul, add_zero, one_mul, sub_nonpos]
      exact tradeOff_le_of_test P Q h₁m h₁0 h₁1 hP₁
    · rw [← div_le_iff₀' hbpos, le_tradeOff_iff P Q hα₂]
      intro φ₂ h₂m h₂0 h₂1 hP₂
      rw [div_le_iff₀' hbpos]
      linarith [hstep φ₁ h₁m h₁0 h₁1 hP₁ φ₂ h₂m h₂0 h₂1 hP₂]
  rcases ha.eq_or_lt with rfl | hapos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp only [smul_eq_mul, zero_mul, zero_add, one_mul]
    exact le_rfl
  · simp only [smul_eq_mul]
    have hdiv : (tradeOff P Q (a * α₁ + b * α₂) - b * tradeOff P Q α₂) / a ≤ tradeOff P Q α₁ := by
      rw [le_tradeOff_iff P Q hα₁]
      intro φ₁ h₁m h₁0 h₁1 hP₁
      rw [div_le_iff₀' hapos]
      linarith [h1 φ₁ h₁m h₁0 h₁1 hP₁]
    rw [div_le_iff₀' hapos] at hdiv
    linarith

/-! ### Data processing and invariance -/

/-- **Deterministic data processing**: applying a measurable map `g` cannot make distinguishing
`P` and `Q` easier ([DongRothSu2022, Lemma 2.9, p. 10 & p. 35]). -/
theorem tradeOff_map_ge (P Q : Measure Ω) [IsProbabilityMeasure Q]
    {g : Ω → Ω'} (hg : Measurable g) {α : ℝ} (hα : 0 ≤ α) :
    tradeOff P Q α ≤ tradeOff (P.map g) (Q.map g) α := by
  have : IsProbabilityMeasure (Q.map g) := ⟨by
    rw [Measure.map_apply hg MeasurableSet.univ]
    simp⟩
  rw [le_tradeOff_iff (P.map g) (Q.map g) hα]
  intro φ hφm hφ0 hφ1 hP
  rw [integral_map hg.aemeasurable hφm.aestronglyMeasurable] at hP ⊢
  exact tradeOff_le_of_test P Q (hφm.comp hg) (fun ω => hφ0 (g ω)) (fun ω => hφ1 (g ω)) hP

/-- Measurable equivalences preserve `tradeOff` exactly. -/
theorem tradeOff_map_equiv (P Q : Measure Ω) [IsProbabilityMeasure Q]
    (e : Ω ≃ᵐ Ω') {α : ℝ} (hα : 0 ≤ α) :
    tradeOff (P.map e) (Q.map e) α = tradeOff P Q α := by
  have : IsProbabilityMeasure (Q.map e) := ⟨by
    rw [Measure.map_apply e.measurable MeasurableSet.univ]
    simp⟩
  refine le_antisymm ?_ (tradeOff_map_ge P Q e.measurable hα)
  have h := tradeOff_map_ge (P.map e) (Q.map e) e.symm.measurable hα
  simpa [Measure.map_map e.symm.measurable e.measurable] using h

private theorem measurable_integral_bind {K : Ω → Measure Ω'} (hK : Measurable K)
    {φ : Ω' → ℝ} (hφm : Measurable φ) (hφ0 : ∀ y, 0 ≤ φ y) :
    Measurable fun ω => ∫ y, φ y ∂(K ω) := by
  have heq : (fun ω => ∫ y, φ y ∂(K ω)) =
      fun ω => (∫⁻ y, ENNReal.ofReal (φ y) ∂(K ω)).toReal := by
    funext ω
    exact integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hφ0)
      hφm.aestronglyMeasurable
  rw [heq]
  exact ((Measure.measurable_lintegral hφm.ennreal_ofReal).comp hK).ennreal_toReal

private theorem integral_bind_of_bounds (P : Measure Ω)
    {K : Ω → Measure Ω'} (hK : Measurable K) [∀ ω, IsProbabilityMeasure (K ω)]
    {φ : Ω' → ℝ} (hφm : Measurable φ) (hφ0 : ∀ y, 0 ≤ φ y) (hφ1 : ∀ y, φ y ≤ 1) :
    ∫ y, φ y ∂(P.bind K) = ∫ ω, (∫ y, φ y ∂(K ω)) ∂P := by
  have hψm := measurable_integral_bind hK hφm hφ0
  have hψ0 : ∀ ω, 0 ≤ ∫ y, φ y ∂(K ω) := fun ω => integral_nonneg hφ0
  have hψ_ae : ∀ᵐ ω ∂P, ENNReal.ofReal (∫ y, φ y ∂(K ω)) =
      ∫⁻ y, ENNReal.ofReal (φ y) ∂(K ω) :=
    Filter.Eventually.of_forall fun ω =>
      ofReal_integral_eq_lintegral_ofReal (integrable_of_bounds hφm hφ0 hφ1)
        (Filter.Eventually.of_forall hφ0)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hφ0) hφm.aestronglyMeasurable,
    Measure.lintegral_bind hK.aemeasurable hφm.ennreal_ofReal.aemeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hψ0) hψm.aestronglyMeasurable]
  congr 1
  exact (lintegral_congr_ae hψ_ae).symm

/-- **Data processing inequality for Markov kernels** ([DongRothSu2022, Lemma 2.9, p. 10 & p. 35]):
post-processing `P` and `Q` through a measurable probability kernel `K` cannot decrease their
trade-off function. -/
theorem tradeOff_bind_ge (P Q : Measure Ω) [IsProbabilityMeasure Q]
    {K : Ω → Measure Ω'} (hK : Measurable K) [∀ ω, IsProbabilityMeasure (K ω)]
    {α : ℝ} (hα : 0 ≤ α) :
    tradeOff P Q α ≤ tradeOff (P.bind K) (Q.bind K) α := by
  have : IsProbabilityMeasure (Q.bind K) := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ hK.aemeasurable]
    simp⟩
  rw [le_tradeOff_iff (P.bind K) (Q.bind K) hα]
  intro φ hφm hφ0 hφ1 hP
  rw [integral_bind_of_bounds P hK hφm hφ0 hφ1] at hP
  rw [integral_bind_of_bounds Q hK hφm hφ0 hφ1]
  exact tradeOff_le_of_test P Q (measurable_integral_bind hK hφm hφ0)
    (fun _ => integral_nonneg hφ0) (fun _ => integral_le_one_of_bounds hφ1) hP

/-- Tensoring both distributions with the same independent probability measure `R` leaves the
trade-off function unchanged ([DongRothSu2022, Proposition D.1(3), p. 50]). -/
theorem tradeOff_prod_self_right (P Q : Measure Ω) [IsProbabilityMeasure Q]
    (R : Measure Ω') [IsProbabilityMeasure R]
    {α : ℝ} (hα : 0 ≤ α) :
    tradeOff (P.prod R) (Q.prod R) α = tradeOff P Q α := by
  refine le_antisymm ?_ ?_
  · have h := tradeOff_map_ge (P.prod R) (Q.prod R) measurable_fst hα
    simpa [Measure.map_fst_prod] using h
  · let K : Ω → Measure (Ω × Ω') := fun ω => (Measure.dirac ω).prod R
    have hK : Measurable K := by
      refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
      have heq : (fun ω => K ω s) = fun ω => R (Prod.mk ω ⁻¹' s) := by
        funext ω
        simp only [K, Measure.prod_apply hs]
        exact lintegral_dirac' _ (measurable_measure_prodMk_left hs)
      rw [heq]
      exact measurable_measure_prodMk_left hs
    have hbind : ∀ μ : Measure Ω, μ.bind K = μ.prod R := by
      intro μ
      ext s hs
      rw [Measure.bind_apply hs hK.aemeasurable, Measure.prod_apply hs]
      refine lintegral_congr fun ω => ?_
      simp only [K, Measure.prod_apply hs]
      exact lintegral_dirac' _ (measurable_measure_prodMk_left hs)
    rw [← hbind P, ← hbind Q]
    exact tradeOff_bind_ge P Q hK hα

/-! ### Neyman–Pearson sufficiency -/

/-- **Neyman–Pearson sufficiency** (sufficiency direction of [DongRothSu2022, Theorem A.1, p. 33]):
if `P` and `Q` have densities `p` and `q` with respect to a common measure `ν` and a measurable
test `ψ : Ω → [0, 1]` rejects whenever `q > c · p` and accepts whenever `q < c · p` for some
finite `c ≥ 0`, then `ψ` attains the trade-off function at its type I error `∫ ψ ∂P`.
Note that the manuscript's statement of Theorem A.1 on p. 33 has `p` and `q` swapped (`p > h · q`);
this theorem uses the standard orientation for `H₀ : P` versus `H₁ : Q` and formalizes only the
sufficiency direction for finite thresholds `c ≥ 0`. -/
theorem tradeOff_eq_of_neymanPearson {ν : Measure Ω} {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p q : Ω → ℝ} (hpm : Measurable p) (hqm : Measurable q)
    (hp0 : ∀ ω, 0 ≤ p ω) (hq0 : ∀ ω, 0 ≤ q ω)
    (hP : P = ν.withDensity (fun ω => ENNReal.ofReal (p ω)))
    (hQ : Q = ν.withDensity (fun ω => ENNReal.ofReal (q ω)))
    {c : ℝ} (hc : 0 ≤ c) {ψ : Ω → ℝ}
    (hψm : Measurable ψ) (hψ0 : ∀ ω, 0 ≤ ψ ω) (hψ1 : ∀ ω, ψ ω ≤ 1)
    (hhi : ∀ ω, c * p ω < q ω → ψ ω = 1)
    (hlo : ∀ ω, q ω < c * p ω → ψ ω = 0) :
    tradeOff P Q (∫ ω, ψ ω ∂P) = 1 - ∫ ω, ψ ω ∂Q := by
  have hint : ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (d : Ω → ℝ),
      Measurable d → (∀ ω, 0 ≤ d ω) → μ = ν.withDensity (fun ω => ENNReal.ofReal (d ω)) →
      ∀ φ : Ω → ℝ, Measurable φ → (∀ ω, 0 ≤ φ ω) → (∀ ω, φ ω ≤ 1) →
      Integrable (fun ω => φ ω * d ω) ν ∧ ∫ ω, φ ω ∂μ = ∫ ω, φ ω * d ω ∂ν := by
    intro μ _ d hdm hd0 hμ φ hφm hφ0 hφ1
    have hφμ := integrable_of_bounds (μ := μ) hφm hφ0 hφ1
    rw [hμ] at hφμ
    have hsmul : Integrable (fun ω => (ENNReal.ofReal (d ω)).toReal • φ ω) ν :=
      (integrable_withDensity_iff_integrable_smul₀' hdm.ennreal_ofReal.aemeasurable
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hφμ
    have heq : (fun ω => (ENNReal.ofReal (d ω)).toReal • φ ω) = fun ω => φ ω * d ω := by
      funext ω
      simp [ENNReal.toReal_ofReal (hd0 ω), mul_comm]
    refine ⟨heq ▸ hsmul, ?_⟩
    rw [hμ, integral_withDensity_eq_integral_toReal_smul hdm.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), heq]
  refine le_antisymm (tradeOff_le_of_test P Q hψm hψ0 hψ1 le_rfl) ?_
  rw [le_tradeOff_iff P Q (integral_nonneg hψ0)]
  intro φ hφm hφ0 hφ1 hφP
  obtain ⟨hφp, hφPeq⟩ := hint P p hpm hp0 hP φ hφm hφ0 hφ1
  obtain ⟨hψp, hψPeq⟩ := hint P p hpm hp0 hP ψ hψm hψ0 hψ1
  obtain ⟨hφq, hφQeq⟩ := hint Q q hqm hq0 hQ φ hφm hφ0 hφ1
  obtain ⟨hψq, hψQeq⟩ := hint Q q hqm hq0 hQ ψ hψm hψ0 hψ1
  have hpt : ∀ ω, (φ ω - ψ ω) * (q ω - c * p ω) ≤ 0 := by
    intro ω
    rcases lt_trichotomy (q ω) (c * p ω) with hlt | heq | hgt
    · rw [hlo ω hlt, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hφ0 ω) (sub_nonpos.mpr hlt.le)
    · simp [heq]
    · rw [hhi ω hgt]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hφ1 ω)) (sub_nonneg.mpr hgt.le)
  have hle0 : ∫ ω, (φ ω - ψ ω) * (q ω - c * p ω) ∂ν ≤ 0 :=
    integral_nonpos hpt
  have hexpand : ∫ ω, (φ ω - ψ ω) * (q ω - c * p ω) ∂ν =
      (∫ ω, φ ω ∂Q - ∫ ω, ψ ω ∂Q) - c * (∫ ω, φ ω ∂P - ∫ ω, ψ ω ∂P) := by
    have h1 : Integrable (fun ω => φ ω * q ω - ψ ω * q ω) ν := hφq.sub hψq
    have h2 : Integrable (fun ω => c * (φ ω * p ω) - c * (ψ ω * p ω)) ν :=
      (hφp.const_mul c).sub (hψp.const_mul c)
    have heq : (fun ω => (φ ω - ψ ω) * (q ω - c * p ω)) =
        fun ω => (φ ω * q ω - ψ ω * q ω) - (c * (φ ω * p ω) - c * (ψ ω * p ω)) := by
      funext ω
      ring
    rw [heq, integral_sub h1 h2, integral_sub hφq hψq,
      integral_sub (hφp.const_mul c) (hψp.const_mul c),
      integral_const_mul, integral_const_mul, ← hφPeq, ← hψPeq, ← hφQeq, ← hψQeq]
    ring
  rw [hexpand] at hle0
  have hmul : c * (∫ ω, φ ω ∂P - ∫ ω, ψ ω ∂P) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr hφP)
  linarith

end Basic

/-! ### Abstract trade-off functions, inverses, and symmetry -/

section Abstract

/-- Abstract trade-off function predicate taking the characterization of
[DongRothSu2022, Proposition 2.2, p. 6] as its definition: `f : ℝ → ℝ` is convex, continuous,
non-increasing, nonnegative, and satisfies `f α ≤ 1 - α` on `[0, 1]`.
Unlike the paper's realizability definition ("equals `T(P, Q)` for some `P, Q`"), general
`tradeOff P Q` is not shown to satisfy `IsTradeOffFunction` here (continuity at `0` of general
`tradeOff P Q` and the `[0, 1]` realization construction of Proposition 2.2 are not formalized). -/
@[expose] def IsTradeOffFunction (f : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Icc (0 : ℝ) 1) f ∧ ContinuousOn f (Icc (0 : ℝ) 1) ∧
    AntitoneOn f (Icc (0 : ℝ) 1) ∧ ∀ α ∈ Icc (0 : ℝ) 1, 0 ≤ f α ∧ f α ≤ 1 - α

/-- Every trade-off function satisfies `f 1 = 0`. -/
theorem IsTradeOffFunction.apply_one {f : ℝ → ℝ} (hf : IsTradeOffFunction f) : f 1 = 0 := by
  have h := hf.2.2.2 1 ⟨zero_le_one, le_rfl⟩
  linarith

/-- Every trade-off function maps `[0, 1]` into `[0, 1]`. -/
theorem IsTradeOffFunction.mapsTo_Icc {f : ℝ → ℝ} (hf : IsTradeOffFunction f) :
    MapsTo f (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun α hα =>
  ⟨(hf.2.2.2 α hα).1, (hf.2.2.2 α hα).2.trans (by linarith [hα.1])⟩

/-- The **left-continuous inverse** of a trade-off function `f` ([DongRothSu2022, eq. (4), p. 7]):
`f⁻¹(α) = inf {t ∈ [0, 1] | f t ≤ α}`. -/
@[expose] noncomputable def tradeOffInv (f : ℝ → ℝ) (α : ℝ) : ℝ :=
  sInf {t ∈ Icc (0 : ℝ) 1 | f t ≤ α}

/-- Galois connection for `tradeOffInv` of a trade-off function: for `α, t ∈ [0, 1]`,
`tradeOffInv f α ≤ t ↔ f t ≤ α` ([DongRothSu2022, Proof of Lemma A.2, p. 35]). -/
theorem tradeOffInv_le_iff {f : ℝ → ℝ} (hf : IsTradeOffFunction f) {α t : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    tradeOffInv f α ≤ t ↔ f t ≤ α := by
  have hne : {u ∈ Icc (0 : ℝ) 1 | f u ≤ α}.Nonempty :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, hf.apply_one.symm ▸ hα.1⟩
  have hbdd : BddBelow {u ∈ Icc (0 : ℝ) 1 | f u ≤ α} := ⟨0, fun u hu => hu.1.1⟩
  constructor
  · intro hle
    have hcl : IsClosed {u ∈ Icc (0 : ℝ) 1 | f u ≤ α} :=
      hf.2.1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hmem : tradeOffInv f α ∈ {u ∈ Icc (0 : ℝ) 1 | f u ≤ α} :=
      hcl.csInf_mem hne hbdd
    exact (hf.2.2.1 hmem.1 ht hle).trans hmem.2
  · intro hft
    exact csInf_le hbdd ⟨ht, hft⟩

/-- A trade-off function `f` is **symmetric** if `f⁻¹ = f` on `[0, 1]`
([DongRothSu2022, §2.1, p. 7]). -/
@[expose] def IsSymmetricTradeOff (f : ℝ → ℝ) : Prop :=
  IsTradeOffFunction f ∧ ∀ α ∈ Icc (0 : ℝ) 1, tradeOffInv f α = f α

/-- For a symmetric trade-off function, `f t ≤ α ↔ f α ≤ t` on `[0, 1]`. -/
theorem IsSymmetricTradeOff.le_iff {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f) {α t : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    f t ≤ α ↔ f α ≤ t := by
  rw [← tradeOffInv_le_iff hf.1 hα ht, hf.2 α hα]

/-- Every symmetric trade-off function satisfies `f (f α) ≤ α` for `α ∈ [0, 1]`. -/
theorem IsSymmetricTradeOff.apply_apply_le {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f) {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) : f (f α) ≤ α :=
  (hf.le_iff hα (hf.1.mapsTo_Icc hα)).mpr le_rfl

/-- An involutive trade-off function (`f (f α) = α` on `[0, 1]`) is symmetric. -/
theorem IsTradeOffFunction.isSymmetric_of_involutive {f : ℝ → ℝ} (hf : IsTradeOffFunction f)
    (hinv : ∀ α ∈ Icc (0 : ℝ) 1, f (f α) = α) : IsSymmetricTradeOff f := by
  refine ⟨hf, fun α hα => ?_⟩
  refine le_antisymm ?_ ?_
  · exact (tradeOffInv_le_iff hf hα (hf.mapsTo_Icc hα)).mpr (hinv α hα).le
  · have hne : {u ∈ Icc (0 : ℝ) 1 | f u ≤ α}.Nonempty :=
      ⟨1, ⟨zero_le_one, le_rfl⟩, hf.apply_one.symm ▸ hα.1⟩
    refine le_csInf hne fun t ht => ?_
    have h1 := hf.2.2.1 (hf.mapsTo_Icc ht.1) hα ht.2
    rwa [hinv t ht.1] at h1

/-- Swapping `P` and `Q`: if `T(Q, P) ≥ f` on `[0, 1]` for a trade-off function `f`, then
`T(P, Q) ≥ f⁻¹` on `[0, 1]` ([DongRothSu2022, Lemma A.2 & Proposition 2.4, pp. 34–35]). -/
theorem tradeOffInv_le_tradeOff_swap {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : ℝ → ℝ} (hf : IsTradeOffFunction f)
    (hQP : ∀ α ∈ Icc (0 : ℝ) 1, f α ≤ tradeOff Q P α)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOffInv f α ≤ tradeOff P Q α := by
  rw [le_tradeOff_iff P Q hα.1]
  intro φ hφm hφ0 hφ1 hP
  have hQ0 : 0 ≤ 1 - ∫ ω, φ ω ∂Q := sub_nonneg.mpr (integral_le_one_of_bounds hφ1)
  have hQ1 : 1 - ∫ ω, φ ω ∂Q ≤ 1 := by
    have hQ0 : 0 ≤ ∫ ω, φ ω ∂Q := integral_nonneg hφ0
    linarith
  rw [tradeOffInv_le_iff hf hα ⟨hQ0, hQ1⟩]
  have hψm : Measurable fun ω => 1 - φ ω := measurable_const.sub hφm
  have hψ0 : ∀ ω, 0 ≤ 1 - φ ω := fun ω => sub_nonneg.mpr (hφ1 ω)
  have hψ1 : ∀ ω, 1 - φ ω ≤ 1 := fun ω => by linarith [hφ0 ω]
  have hQint : ∫ ω, (1 - φ ω) ∂Q = 1 - ∫ ω, φ ω ∂Q := by
    rw [integral_sub (integrable_const 1) (integrable_of_bounds hφm hφ0 hφ1)]
    simp
  have hPint : 1 - ∫ ω, (1 - φ ω) ∂P = ∫ ω, φ ω ∂P := by
    rw [integral_sub (integrable_const 1) (integrable_of_bounds hφm hφ0 hφ1)]
    simp
  have hstep := (hQP (1 - ∫ ω, φ ω ∂Q) ⟨hQ0, hQ1⟩).trans
    (tradeOff_le_of_test Q P hψm hψ0 hψ1 hQint.le)
  linarith [hPint]

end Abstract

/-! ### `(ε, δ)`-DP trade-off function and primal–dual equivalence -/

section PrimalDual

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The piecewise-linear `(ε, δ)`-DP trade-off function
`f_{ε,δ}(α) = max {0, 1 - δ - e^ε α, e^{-ε}(1 - δ - α)}` ([DongRothSu2022, eq. (5), p. 7]). -/
@[expose] noncomputable def approxDPTradeOff (ε δ α : ℝ) : ℝ :=
  max 0 (max (1 - δ - Real.exp ε * α) (Real.exp (-ε) * (1 - δ - α)))

/-- `approxDPTradeOff ε δ` is a symmetric trade-off function for `0 ≤ ε` and `0 ≤ δ`
([DongRothSu2022, §2.1, p. 7]). -/
theorem isSymmetricTradeOff_approxDPTradeOff {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) :
    IsSymmetricTradeOff (approxDPTradeOff ε δ) := by
  have he1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hem1 : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε)
  have htf : IsTradeOffFunction (approxDPTradeOff ε δ) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun α => 1 - δ - Real.exp ε * α) := by
        refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => ?_⟩
        simp only [smul_eq_mul]
        nlinarith
      have h2 : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun α => Real.exp (-ε) * (1 - δ - α)) := by
        refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => ?_⟩
        simp only [smul_eq_mul]
        exact le_of_eq (by linear_combination -Real.exp (-ε) * (1 - δ) * hab)
      exact (convexOn_const 0 (convex_Icc 0 1)).sup (h1.sup h2)
    · unfold approxDPTradeOff
      fun_prop
    · intro x _ y _ hxy
      refine max_le_max le_rfl (max_le_max ?_ ?_)
      · linarith [mul_le_mul_of_nonneg_left hxy (Real.exp_pos ε).le]
      · exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos (-ε)).le
    · intro α hα
      refine ⟨le_max_left _ _, max_le (by linarith [hα.2]) (max_le ?_ ?_)⟩
      · nlinarith [hα.1]
      · nlinarith [Real.exp_pos (-ε), hα.2]
  refine ⟨htf, fun α hα => le_antisymm ?_ ?_⟩
  · rw [tradeOffInv_le_iff htf hα (htf.mapsTo_Icc hα)]
    refine max_le hα.1 (max_le ?_ ?_)
    · have hle : Real.exp (-ε) * (1 - δ - α) ≤ approxDPTradeOff ε δ α :=
        le_max_of_le_right (le_max_right _ _)
      have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos ε).le
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
      linarith
    · have hle : 1 - δ - Real.exp ε * α ≤ approxDPTradeOff ε δ α :=
        le_max_of_le_right (le_max_left _ _)
      have hmul := mul_le_mul_of_nonneg_left (show 1 - δ - approxDPTradeOff ε δ α ≤ Real.exp ε * α
        by linarith) (Real.exp_pos (-ε)).le
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
      exact hmul
  · have hne : {t ∈ Icc (0 : ℝ) 1 | approxDPTradeOff ε δ t ≤ α}.Nonempty :=
      ⟨1, ⟨zero_le_one, le_rfl⟩, htf.apply_one.symm ▸ hα.1⟩
    refine le_csInf hne fun t ht => max_le ht.1.1 (max_le ?_ ?_)
    · have h2 : Real.exp (-ε) * (1 - δ - t) ≤ α :=
        (le_max_of_le_right (le_max_right _ _)).trans ht.2
      have hmul := mul_le_mul_of_nonneg_left h2 (Real.exp_pos ε).le
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
      linarith
    · have h1 : 1 - δ - Real.exp ε * t ≤ α :=
        (le_max_of_le_right (le_max_left _ _)).trans ht.2
      have hmul := mul_le_mul_of_nonneg_left (show 1 - δ - α ≤ Real.exp ε * t by linarith)
        (Real.exp_pos (-ε)).le
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
      exact hmul

private theorem integral_le_exp_mul_add_of_measureReal_le {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε δ : ℝ}
    (hPQ : ∀ A : Set Ω, MeasurableSet A → P.real A ≤ Real.exp ε * Q.real A + δ)
    {φ : Ω → ℝ} (hφm : Measurable φ) (hφ0 : ∀ ω, 0 ≤ φ ω) (hφ1 : ∀ ω, φ ω ≤ 1) :
    ∫ ω, φ ω ∂P ≤ Real.exp ε * ∫ ω, φ ω ∂Q + δ := by
  have hδ : 0 ≤ δ := by simpa using hPQ ∅ MeasurableSet.empty
  have hIoc : ∀ μ : Measure Ω,
      ∫⁻ ω, ENNReal.ofReal (φ ω) ∂μ = ∫⁻ t in Ioc (0 : ℝ) 1, μ {ω | t ≤ φ ω} := fun μ => by
    rw [lintegral_eq_lintegral_meas_le μ (Filter.Eventually.of_forall hφ0) hφm.aemeasurable,
      ← Ioc_union_Ioi_eq_Ioi zero_le_one, lintegral_union measurableSet_Ioi
        (Set.disjoint_left.mpr fun _ (ht1 : _ ∈ Ioc (0 : ℝ) 1) (ht2 : _ ∈ Ioi (1 : ℝ)) =>
          not_lt_of_ge ht1.2 ht2)]
    have hzero : ∫⁻ t in Ioi (1 : ℝ), μ {ω | t ≤ φ ω} = 0 :=
      setLIntegral_eq_zero measurableSet_Ioi fun t ht => by
        have hemp : {ω | t ≤ φ ω} = ∅ := eq_empty_of_forall_notMem fun ω h =>
          not_le_of_gt ((hφ1 ω).trans_lt ht) h
        simp [hemp]
    rw [hzero, add_zero]
  have hlin : ∫⁻ ω, ENNReal.ofReal (φ ω) ∂P ≤
      ENNReal.ofReal (Real.exp ε) * ∫⁻ ω, ENNReal.ofReal (φ ω) ∂Q + ENNReal.ofReal δ := by
    rw [hIoc P, hIoc Q]
    calc ∫⁻ t in Ioc (0 : ℝ) 1, P {ω | t ≤ φ ω}
        ≤ ∫⁻ t in Ioc (0 : ℝ) 1,
            (ENNReal.ofReal (Real.exp ε) * Q {ω | t ≤ φ ω} + ENNReal.ofReal δ) := by
          refine setLIntegral_mono' measurableSet_Ioc fun t _ => ?_
          rw [← ofReal_measureReal (μ := P), ← ofReal_measureReal (μ := Q),
            ← ENNReal.ofReal_mul (Real.exp_pos ε).le,
            ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos ε).le measureReal_nonneg) hδ]
          exact ENNReal.ofReal_le_ofReal (hPQ _ (measurableSet_le measurable_const hφm))
      _ = ENNReal.ofReal (Real.exp ε) * (∫⁻ t in Ioc (0 : ℝ) 1, Q {ω | t ≤ φ ω}) +
            ENNReal.ofReal δ := by
          rw [lintegral_add_right _ measurable_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const]
          simp [Real.volume_Ioc]
  rw [← ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (mul_nonneg (Real.exp_pos ε).le (integral_nonneg hφ0)) hδ),
    ENNReal.ofReal_add (mul_nonneg (Real.exp_pos ε).le (integral_nonneg hφ0)) hδ,
    ENNReal.ofReal_mul (Real.exp_pos ε).le,
    ofReal_integral_eq_lintegral_ofReal (integrable_of_bounds hφm hφ0 hφ1)
      (Filter.Eventually.of_forall hφ0),
    ofReal_integral_eq_lintegral_ofReal (integrable_of_bounds hφm hφ0 hφ1)
      (Filter.Eventually.of_forall hφ0)]
  exact hlin

/-- **Equivalence of symmetric `(ε, δ)`-event bounds and `f_{ε,δ}` trade-off lower bounds**
(measure-level core of [DongRothSu2022, Proposition 2.5, p. 8]). -/
theorem approxClose_iff_tradeOff_ge (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (ε δ : ℝ) :
    (∀ A : Set Ω, MeasurableSet A →
      P.real A ≤ Real.exp ε * Q.real A + δ ∧ Q.real A ≤ Real.exp ε * P.real A + δ) ↔
      ∀ α ∈ Icc (0 : ℝ) 1, approxDPTradeOff ε δ α ≤ tradeOff P Q α := by
  constructor
  · intro h α hα
    rw [le_tradeOff_iff P Q hα.1]
    intro φ hφm hφ0 hφ1 hP
    have hQ1 : 1 - ∫ ω, φ ω ∂Q ≥ 0 := sub_nonneg.mpr (integral_le_one_of_bounds hφ1)
    have hQP := integral_le_exp_mul_add_of_measureReal_le (fun A hA => (h A hA).2) hφm hφ0 hφ1
    have h1m := integral_le_exp_mul_add_of_measureReal_le (fun A hA => (h A hA).1)
      (φ := fun ω => 1 - φ ω) (measurable_const.sub hφm) (fun ω => sub_nonneg.mpr (hφ1 ω))
      (fun ω => by linarith [hφ0 ω])
    rw [integral_sub (integrable_const 1) (integrable_of_bounds hφm hφ0 hφ1),
      integral_sub (integrable_const 1) (integrable_of_bounds hφm hφ0 hφ1)] at h1m
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1m
    refine max_le hQ1 (max_le ?_ ?_)
    · linarith [mul_le_mul_of_nonneg_left hP (Real.exp_pos ε).le]
    · have hmul := mul_le_mul_of_nonneg_left
        (show 1 - δ - α ≤ Real.exp ε * (1 - ∫ ω, φ ω ∂Q) by linarith) (Real.exp_pos (-ε)).le
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
      exact hmul
  · intro h A hA
    have hPA1 : P.real A ≤ 1 := (measureReal_mono (subset_univ A)).trans_eq probReal_univ
    constructor
    · have hmem : 1 - P.real A ∈ Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr hPA1, by linarith [measureReal_nonneg (μ := P) (s := A)]⟩
      have hstep : Real.exp (-ε) * (1 - δ - (1 - P.real A)) ≤ Q.real A := by
        have htr := (le_max_of_le_right (le_max_right _ _)).trans
          ((h _ hmem).trans (by
            simpa only [probReal_compl_eq_one_sub hA, sub_sub_cancel] using
              tradeOff_le_one_sub_measureReal P Q hA.compl))
        exact htr
      have hmul := mul_le_mul_of_nonneg_left hstep (Real.exp_pos ε).le
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
      linarith
    · have htr := (le_max_of_le_right (le_max_left _ _)).trans
        ((h _ ⟨measureReal_nonneg, hPA1⟩).trans (tradeOff_le_one_sub_measureReal P Q hA))
      linarith

/-- The **convex conjugate** of a function `f` restricted to `[0, 1]`
([DongRothSu2022, eq. (8), p. 11]): `f*(y) = sup_{α ∈ [0, 1]} (y · α - f α)`. -/
@[expose] noncomputable def tradeOffConj (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  sSup ((fun α => y * α - f α) '' Icc (0 : ℝ) 1)

private theorem bddAbove_tradeOffConj_image {f : ℝ → ℝ} (hf : IsTradeOffFunction f) (y : ℝ) :
    BddAbove ((fun α => y * α - f α) '' Icc (0 : ℝ) 1) := by
  refine ⟨max y 0, ?_⟩
  rintro _ ⟨α, hα, rfl⟩
  have h1 : y * α ≤ max y 0 := by
    rcases le_total y 0 with hy | hy
    · have : y * α ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hy hα.1
      exact this.trans (le_max_right _ _)
    · exact (mul_le_of_le_one_right hy hα.2).trans (le_max_left _ _)
  linarith [(hf.2.2.2 α hα).1]

/-- Lower bound for `tradeOffConj`: `y · α - f α ≤ tradeOffConj f y` for all `α ∈ [0, 1]`. -/
theorem le_tradeOffConj {f : ℝ → ℝ} (hf : IsTradeOffFunction f) (y : ℝ)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    y * α - f α ≤ tradeOffConj f y :=
  le_csSup (bddAbove_tradeOffConj_image hf y) ⟨α, hα, rfl⟩

/-- Upper bound characterization for `tradeOffConj`. -/
theorem tradeOffConj_le_iff {f : ℝ → ℝ} (hf : IsTradeOffFunction f) (y b : ℝ) :
    tradeOffConj f y ≤ b ↔ ∀ α ∈ Icc (0 : ℝ) 1, y * α - f α ≤ b := by
  constructor
  · intro h α hα
    exact (le_tradeOffConj hf y hα).trans h
  · intro h
    refine csSup_le ⟨y * 0 - f 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
    rintro _ ⟨α, hα, rfl⟩
    exact h α hα

/-- For any symmetric trade-off function `f` and any `ε : ℝ`, `f_{ε, 1 + f*(-e^ε)} ≤ f` on
`[0, 1]`. -/
theorem approxDPTradeOff_tradeOffConj_le {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f)
    (ε : ℝ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    approxDPTradeOff ε (1 + tradeOffConj f (-Real.exp ε)) α ≤ f α := by
  refine max_le (hf.1.2.2.2 α hα).1 (max_le ?_ ?_)
  · have h := le_tradeOffConj hf.1 (-Real.exp ε) hα
    linarith
  · have h := le_tradeOffConj hf.1 (-Real.exp ε) (hf.1.mapsTo_Icc hα)
    have hff := hf.apply_apply_le hα
    have hmul := mul_le_mul_of_nonneg_left
      (show 1 - (1 + tradeOffConj f (-Real.exp ε)) - α ≤ Real.exp ε * f α by linarith)
      (Real.exp_pos (-ε)).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
    exact hmul

/-- A convex non-increasing function `f` on `[0, 1]` admits a supporting slope `s ≤ 0` at every
interior point `α ∈ (0, 1)`. -/
private theorem exists_supporting_slope {f : ℝ → ℝ} (hf : IsTradeOffFunction f)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ s ≤ (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1, f α + s * (x - α) ≤ f x := by
  let S : Set ℝ := {m : ℝ | ∃ x ∈ Ico (0 : ℝ) α, m = (f α - f x) / (α - x)}
  have hSne : S.Nonempty := ⟨(f α - f 0) / (α - 0), 0, ⟨le_rfl, hα.1⟩, rfl⟩
  have hSub : ∀ z ∈ Ioc α (1 : ℝ), ∀ m ∈ S, m ≤ (f z - f α) / (z - α) := by
    rintro z hz m ⟨x, hx, rfl⟩
    exact hf.1.slope_mono_adjacent ⟨hx.1, hx.2.le.trans hα.2.le⟩
      ⟨hα.1.le.trans hz.1.le, hz.2⟩ hx.2 hz.1
  have hSbdd : BddAbove S := ⟨(f 1 - f α) / (1 - α), hSub 1 ⟨hα.2, le_rfl⟩⟩
  refine ⟨sSup S, ?_, ?_⟩
  · refine csSup_le hSne ?_
    rintro m ⟨x, hx, rfl⟩
    have hnum : f α - f x ≤ 0 :=
      sub_nonpos.mpr (hf.2.2.1 ⟨hx.1, hx.2.le.trans hα.2.le⟩ ⟨hα.1.le, hα.2.le⟩ hx.2.le)
    exact div_nonpos_of_nonpos_of_nonneg hnum (sub_pos.mpr hx.2).le
  · intro x hx
    rcases lt_trichotomy x α with hlt | rfl | hgt
    · have hle : (f α - f x) / (α - x) ≤ sSup S := le_csSup hSbdd ⟨x, ⟨hx.1, hlt⟩, rfl⟩
      have hpos : 0 < α - x := sub_pos.mpr hlt
      have hmul := (div_le_iff₀ hpos).mp hle
      linarith
    · simp
    · have hle : sSup S ≤ (f x - f α) / (x - α) := csSup_le hSne (hSub x ⟨hgt, hx.2⟩)
      have hpos : 0 < x - α := sub_pos.mpr hgt
      have hmul := (le_div_iff₀ hpos).mp hle
      linarith

/-- For a symmetric trade-off function `f`, the family `{f_{ε, 1 + f*(-e^ε)} : ε ≥ 0}` envelopes
`f` on `(0, 1]`. -/
theorem exists_eps_le_approxDPTradeOff {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f)
    {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) :
    ∃ ε ≥ (0 : ℝ), f α ≤ approxDPTradeOff ε (1 + tradeOffConj f (-Real.exp ε)) α := by
  rcases hα.2.eq_or_lt with rfl | hα1
  · refine ⟨0, le_rfl, ?_⟩
    rw [hf.1.apply_one]
    exact le_max_left _ _
  obtain ⟨s, hs0, hsupp⟩ := exists_supporting_slope hf.1 ⟨hα.1, hα1⟩
  rcases hs0.eq_or_lt with rfl | hsneg
  · have h1 := hsupp 1 ⟨zero_le_one, le_rfl⟩
    rw [hf.1.apply_one, zero_mul, add_zero] at h1
    exact ⟨0, le_rfl, h1.trans (le_max_left _ _)⟩
  · by_cases hs1 : s ≤ -1
    · let ε := Real.log (-s)
      have hε : 0 ≤ ε := Real.log_nonneg (by linarith)
      have hexp : Real.exp ε = -s := Real.exp_log (by linarith)
      have hconj : tradeOffConj f (-Real.exp ε) ≤ -Real.exp ε * α - f α := by
        rw [tradeOffConj_le_iff hf.1]
        intro x hx
        have := hsupp x hx
        rw [hexp]
        linarith
      refine ⟨ε, hε, le_max_of_le_right (le_max_of_le_left ?_)⟩
      linarith
    · push Not at hs1
      let ε := Real.log ((-s)⁻¹)
      have hpos : 0 < -s := by linarith
      have hinv_ge : 1 ≤ (-s)⁻¹ := by
        rw [← one_div]
        exact (one_le_div hpos).mpr (by linarith)
      have hε : 0 ≤ ε := Real.log_nonneg hinv_ge
      have hexp : Real.exp ε = (-s)⁻¹ := Real.exp_log (lt_of_lt_of_le zero_lt_one hinv_ge)
      have hexp_neg : Real.exp (-ε) = -s := by
        rw [Real.exp_neg, hexp, inv_inv]
      have hconj : tradeOffConj f (-Real.exp ε) ≤ -α - Real.exp ε * f α := by
        rw [tradeOffConj_le_iff hf.1]
        intro u hu
        have hsup := hsupp (f u) (hf.1.mapsTo_Icc hu)
        have hff := hf.apply_apply_le hu
        have h1 : f α - Real.exp (-ε) * (f u - α) ≤ u := by
          rw [hexp_neg]
          linarith
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos ε).le
        rw [mul_sub, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
        linarith
      refine ⟨ε, hε, le_max_of_le_right (le_max_of_le_right ?_)⟩
      have hmul := mul_le_mul_of_nonneg_left
        (show Real.exp ε * f α ≤ 1 - (1 + tradeOffConj f (-Real.exp ε)) - α by linarith)
        (Real.exp_pos (-ε)).le
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
      exact hmul

/-- **Primal–dual equivalence at the measure level** (core of [DongRothSu2022, Proposition 2.12,
pp. 11 & 36]): for a symmetric trade-off function `f`, `T(P, Q) ≥ f` on `[0, 1]` holds if and only
if `(P, Q)` satisfies the symmetric `(ε, 1 + f*(-e^ε))`-event bounds for every `ε ≥ 0`. -/
theorem tradeOff_ge_iff_forall_approxClose (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f) :
    (∀ α ∈ Icc (0 : ℝ) 1, f α ≤ tradeOff P Q α) ↔
      ∀ ε ≥ (0 : ℝ), ∀ A : Set Ω, MeasurableSet A →
        P.real A ≤ Real.exp ε * Q.real A + (1 + tradeOffConj f (-Real.exp ε)) ∧
        Q.real A ≤ Real.exp ε * P.real A + (1 + tradeOffConj f (-Real.exp ε)) := by
  constructor
  · intro h ε _
    rw [approxClose_iff_tradeOff_ge]
    intro α hα
    exact (approxDPTradeOff_tradeOffConj_le hf ε hα).trans (h α hα)
  · intro h α hα
    have hgt : ∀ β ∈ Ioc (0 : ℝ) 1, f β ≤ tradeOff P Q β := by
      intro β hβ
      obtain ⟨ε, hε, hle⟩ := exists_eps_le_approxDPTradeOff hf hβ
      exact hle.trans ((approxClose_iff_tradeOff_ge P Q ε _).mp (h ε hε) β ⟨hβ.1.le, hβ.2⟩)
    rcases hα.1.eq_or_lt with rfl | hαpos
    · have htend : Filter.Tendsto f (nhdsWithin 0 (Ioc 0 1)) (nhds (f 0)) :=
        (hf.1.2.1 0 ⟨le_rfl, zero_le_one⟩).mono_left (nhdsWithin_mono 0 Ioc_subset_Icc_self)
      have hev : ∀ᶠ β in nhdsWithin (0 : ℝ) (Ioc 0 1), f β ≤ tradeOff P Q 0 := by
        refine eventually_nhdsWithin_of_forall fun β hβ => ?_
        exact (hgt β hβ).trans (tradeOff_antitoneOn P Q le_rfl hβ.1.le hβ.1.le)
      have : (nhdsWithin (0 : ℝ) (Ioc 0 1)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by
          rw [closure_Ioc zero_ne_one]
          exact ⟨le_rfl, zero_le_one⟩)
      exact le_of_tendsto htend hev
    · exact hgt α ⟨hαpos, hα.2⟩

end PrimalDual

/-! ### Group-privacy trade-off composition -/

section GroupComp

/-- Group-privacy composition `f ˆ◦ g (α) = f (1 - g α)` ([DongRothSu2022, Appendix A, p. 37]).
Note `f ˆ◦ g = 1 - (1 - f) ∘ (1 - g)`. -/
@[expose] def tradeOffComp (f g : ℝ → ℝ) (α : ℝ) : ℝ :=
  f (1 - g α)

/-- Iterative `k`-fold group-privacy composition `1 - (1 - f)^{◦k}`
([DongRothSu2022, Theorem 2.14, p. 12]). -/
@[expose] def tradeOffGroup (f : ℝ → ℝ) (k : ℕ) (α : ℝ) : ℝ :=
  1 - (fun x => 1 - f x)^[k] α

theorem tradeOffGroup_zero (f : ℝ → ℝ) (α : ℝ) : tradeOffGroup f 0 α = 1 - α := rfl

theorem tradeOffGroup_succ (f : ℝ → ℝ) (k : ℕ) (α : ℝ) :
    tradeOffGroup f (k + 1) α = tradeOffComp f (tradeOffGroup f k) α := by
  simp only [tradeOffGroup, tradeOffComp, Function.iterate_succ_apply', sub_sub_cancel]

/-- **Triangle step for trade-off functions** ([DongRothSu2022, Lemma A.5, p. 38]): if
`T(P, Q) ≥ f` and `T(Q, R) ≥ g` on `[0, 1]` with `g` non-increasing on `[0, 1]`, then
`T(P, R) ≥ g ˆ◦ f` on `[0, 1]`. -/
theorem tradeOff_ge_comp_of_ge {Ω : Type*} [MeasurableSpace Ω]
    {P Q R : Measure Ω} [IsProbabilityMeasure Q] [IsProbabilityMeasure R] {f g : ℝ → ℝ}
    (hf : ∀ α ∈ Icc (0 : ℝ) 1, f α ≤ tradeOff P Q α)
    (hf0 : ∀ α ∈ Icc (0 : ℝ) 1, 0 ≤ f α)
    (hg : ∀ α ∈ Icc (0 : ℝ) 1, g α ≤ tradeOff Q R α)
    (hg_anti : AntitoneOn g (Icc (0 : ℝ) 1))
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOffComp g f α ≤ tradeOff P R α := by
  rw [le_tradeOff_iff P R hα.1]
  intro φ hφm hφ0 hφ1 hP
  have hQ0 : 0 ≤ ∫ ω, φ ω ∂Q := integral_nonneg hφ0
  have hQ1 : ∫ ω, φ ω ∂Q ≤ 1 := integral_le_one_of_bounds hφ1
  have hf_le : f α ≤ 1 - ∫ ω, φ ω ∂Q := (hf α hα).trans (tradeOff_le_of_test P Q hφm hφ0 hφ1 hP)
  have hf_nonneg : 0 ≤ 1 - f α := by linarith [hQ0]
  have hf_le_one : 1 - f α ≤ 1 := by linarith [hf0 α hα]
  have h1 : g (1 - f α) ≤ g (∫ ω, φ ω ∂Q) :=
    hg_anti ⟨hQ0, hQ1⟩ ⟨hf_nonneg, hf_le_one⟩ (by linarith)
  exact h1.trans ((hg _ ⟨hQ0, hQ1⟩).trans (tradeOff_le_of_test Q R hφm hφ0 hφ1 le_rfl))

end GroupComp

end Cslib.Probability

