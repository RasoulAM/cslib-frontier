/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Absolute continuity with respect to counting measure

Counting measure provides a common reference law for discrete density calculations.
-/

open MeasureTheory

namespace Cslib.ForMathlib.Measure

/-- Counting measure dominates every measure. -/
public theorem absolutelyContinuous_count {α : Type*} [MeasurableSpace α]
    (μ : Measure α) : μ ≪ Measure.count := by
  intro s hs
  rw [Measure.count_eq_zero_iff.mp hs, measure_empty]

end Cslib.ForMathlib.Measure
