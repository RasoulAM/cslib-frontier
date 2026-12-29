/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Compact approximation for real-valued measures

Inner regularity transfers strict lower bounds to compact subsets.
-/

public section

open MeasureTheory Set

namespace Cslib.ForMathlib.MeasureTheory

/-- A strict lower bound on the real mass of a measurable set also holds for
a compact subset. This includes negative lower bounds and the empty set. -/
theorem exists_isCompact_lt_measureReal {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] {P : Measure Ω} [Measure.InnerRegularCompactLTTop P]
    {T : Set Ω} (hU : MeasurableSet T) {r : ℝ} (hr : r < P.real T) :
    ∃ K, K ⊆ T ∧ IsCompact K ∧ r < P.real K := by
  by_cases h : 0 ≤ r
  · have hT : P T ≠ ⊤ := by
      intro ht
      exact h.not_gt (by simpa [measureReal_def, ht] using hr)
    obtain ⟨K, hK, hc, hl⟩ := hU.exists_lt_isCompact_of_ne_top hT
      ((ENNReal.ofReal_lt_iff_lt_toReal h hT).mpr hr)
    have hk := (measure_mono hK).trans_lt (lt_top_iff_ne_top.mpr hT)
    exact ⟨K, hK, hc, (ENNReal.ofReal_lt_iff_lt_toReal h hk.ne).mp hl⟩
  exact ⟨∅, empty_subset _, isCompact_empty, (not_le.mp h).trans_le measureReal_nonneg⟩

end Cslib.ForMathlib.MeasureTheory
