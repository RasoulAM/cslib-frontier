/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.BinaryKL
public import CslibFrontier.Probability.PMF.Coin
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Binary divergence including singular reference laws

The real expression `binaryKL` gives the divergence in nats when the reference coin
covers the data support. Otherwise the extended divergence is infinite.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Example 2.1, pp. 22–23, (2.6),
  and Corollary 2.19, p. 35.
-/

public section

namespace Cslib.Probability.PMF

open InformationTheory
open scoped unitInterval ENNReal

/-- Binary divergence in nats, infinite for a deterministic reference and unequal laws. -/
theorem klDiv_coin (p q : I) :
    klDiv (coin p).toMeasure (coin q).toMeasure =
      if p = q ∨ 0 < (q : ℝ) ∧ (q : ℝ) < 1 then ENNReal.ofReal (binaryKL p q) else ⊤ := by
  split
  · next h =>
      rcases h with rfl | ⟨h₀, h₁⟩
      · simp [binaryKL_self]
      · rw [klDiv_toMeasure_eq_ofReal (fun b _ => mem_support_coin_of_Ioo h₀ h₁ b),
          binaryKL_eq_mul_log h₀ h₁]
        simp [coin_apply_toReal]
  · next h =>
      by_contra hfin
      have hs := klDiv_toMeasure_ne_top_iff.mp hfin
      have ht := @hs true
      have hf := @hs false
      simp only [PMF.mem_support_iff, coin_apply, ↓reduceIte, Bool.false_eq_true,
        ne_eq, ENNReal.ofReal_eq_zero, not_le] at ht hf
      have hp := p.property
      have hq := q.property
      simp only [Set.mem_Icc] at hp hq
      exact h (or_iff_not_imp_left.mpr fun hne => by
        rw [Subtype.ext_iff] at hne
        grind)

/-- Pinsker's lower bound for arbitrary Bernoulli laws, in nats. -/
theorem ofReal_two_mul_sub_sq_le_klDiv_coin (p q : I) :
    ENNReal.ofReal (2 * ((p : ℝ) - q) ^ 2) ≤ klDiv (coin p).toMeasure (coin q).toMeasure := by
  simpa [dist_bool, coin_apply_toReal, sq_abs] using
    ofReal_two_mul_dist_sq_le_klDiv (coin p) (coin q)

open MeasureTheory ProbabilityTheory

/-- The divergence of the two coins with success probabilities given by an event
is bounded by the divergence of the original laws, even at the endpoints. -/
theorem klDiv_coin_measureReal_le {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : Set α} (hs : MeasurableSet s) :
    klDiv (coin ⟨μ.real s, by simp⟩).toMeasure (coin ⟨ν.real s, by simp⟩).toMeasure ≤
      klDiv μ ν := by
  let : Zero Bool := ⟨false⟩
  rw [toMeasure_coin, toMeasure_coin, show false = (0 : Bool) from rfl,
    ← (hasLaw_indicator_bernoulliMeasure true
    (hs.nullMeasurableSet (μ := μ))).map_eq, ← (hasLaw_indicator_bernoulliMeasure true
    (hs.nullMeasurableSet (μ := ν))).map_eq]
  exact klDiv_map_le μ ν (measurable_const.indicator hs)

end Cslib.Probability.PMF
