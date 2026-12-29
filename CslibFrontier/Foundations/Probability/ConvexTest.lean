/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Real
import CslibFrontier.Foundations.Analysis.Convex.CompactConvexHull
import CslibFrontier.Foundations.MeasureTheory.Measure.Regular
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith

/-!
# Finite tests for convex-set probability bounds

A uniform probability comparison on finite intersections of closed halfspaces
extends with the same constant to all measurable convex sets. Both laws may charge
the boundary. For each direction of the comparison, approximate the event and its
complement from within by compact sets for the two different laws. Separate these
compact sets by finitely many inequalities after taking the convex hull on the event side.
-/

public section

open MeasureTheory Set

namespace Cslib.ForMathlib.Probability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- If one compact set misses the convex hull of another, a finite intersection
of closed halfspaces contains the latter set and misses the former. -/
theorem exists_finset_halfspaces_of_isCompact {K L : Set E} (hK : IsCompact K) (hL : IsCompact L)
    (hd : L ⊆ (convexHull ℝ K)ᶜ) :
    ∃ t : Finset ((E →L[ℝ] ℝ) × ℝ),
      K ⊆ {x | ∀ a ∈ t, a.1 x ≤ a.2} ∧ L ⊆ {x | ∀ a ∈ t, a.1 x ≤ a.2}ᶜ := by
  classical
  have h (y : L) := geometric_hahn_banach_closed_point (convex_convexHull ℝ K)
    (isCompact_convexHull hK).isClosed (hd y.property)
  choose f b hf hb using h
  obtain ⟨s, hs⟩ := hL.elim_finite_subcover (fun y : L => {x | b y < f y x})
    (fun y => isOpen_lt continuous_const (f y).continuous)
    (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hb ⟨y, hy⟩⟩)
  refine ⟨s.image (fun y => (f y, b y)), ?_, ?_⟩
  · intro x hx a ha
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ha
    exact (hf y x (subset_convexHull ℝ K hx)).le
  · intro x hx ht
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs hx)
    exact not_lt.mpr (ht _ (Finset.mem_image_of_mem _ hy)) hxy

variable [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] {U : Set E} {δ : ℝ}

private theorem measureReal_le_of_halfspaces (hc : Convex ℝ U) (hU : MeasurableSet U)
    (h : ∀ t : Finset ((E →L[ℝ] ℝ) × ℝ),
      μ.real {x | ∀ a ∈ t, a.1 x ≤ a.2} ≤ ν.real {x | ∀ a ∈ t, a.1 x ≤ a.2} + δ) :
    μ.real U ≤ ν.real U + δ := by
  by_contra! hlt
  let ε := (μ.real U - ν.real U - δ) / 2
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨K, hKU, hK, hk⟩ :=
    MeasureTheory.exists_isCompact_lt_measureReal hU (sub_lt_self (μ.real U) hε)
  obtain ⟨L, hLU, hL, hl⟩ :=
    MeasureTheory.exists_isCompact_lt_measureReal hU.compl (sub_lt_self (ν.real Uᶜ) hε)
  obtain ⟨t, ht, ht'⟩ := exists_finset_halfspaces_of_isCompact hK hL
    (hLU.trans (compl_subset_compl.mpr (convexHull_min hKU hc)))
  have hm : MeasurableSet {x | ∀ a ∈ t, a.1 x ≤ a.2} := by
    simp only [ofPred_forall]
    exact MeasurableSet.biInter t.countable_toSet fun a _ =>
      (isClosed_le a.1.continuous continuous_const).measurableSet
  have h₁ := (measureReal_mono (μ := μ) ht).trans (h t)
  have h₂ := measureReal_mono (μ := ν) ht'
  rw [measureReal_compl hU] at hl
  rw [measureReal_compl hm] at h₂
  unfold ε at hk hl
  linarith

/-- To compare finite Borel measures on all measurable convex sets it suffices to
test finite systems of weak linear inequalities, with no loss in the bound.
Neither measure needs to give zero mass to hyperplanes or convex boundaries. -/
theorem abs_measureReal_sub_le_of_halfspaces (hc : Convex ℝ U) (hU : MeasurableSet U)
    (h : ∀ t : Finset ((E →L[ℝ] ℝ) × ℝ),
      |μ.real {x | ∀ a ∈ t, a.1 x ≤ a.2} - ν.real {x | ∀ a ∈ t, a.1 x ≤ a.2}| ≤ δ) :
    |μ.real U - ν.real U| ≤ δ := by
  rw [abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr (measureReal_le_of_halfspaces hc hU fun t =>
      sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (h t)).1),
    sub_le_iff_le_add'.mpr (measureReal_le_of_halfspaces hc hU fun t =>
      sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (h t)).2)⟩

end Cslib.ForMathlib.Probability
