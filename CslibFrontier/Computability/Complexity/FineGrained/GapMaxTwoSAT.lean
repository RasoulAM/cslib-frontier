/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.GapETH
public import CslibFrontier.Computability.Complexity.FineGrained.GapSatisfiabilityHypothesis
import CslibFrontier.Computability.PCP.Approximation.MaxTwoSAT

/-!
# Fixed-power lower bounds for gap Max-2SAT

Padding to exact width three and then applying the ten-clause gadget of
[GareyJohnsonStockmeyer1976, Theorem 1.1] transfers the wrapped de Bruijn gap to width two with
linear clause growth. The completeness threshold becomes `7 / 10`, and the shortfall from that
threshold is one tenth of the original Max-3SAT gap.

## Main results

* `Cslib.Complexity.gapMaxTwoSAT_power_lower_bounds`: deterministic and bounded-error
  lower bounds for the resulting promise problem under the respective satisfiability hypotheses.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

/-- The clause-count bounds for the wrapped de Bruijn Max-3SAT gap transfer to Max-2SAT and to
larger widths. A deterministic solver would contradict SH, and a bounded-error solver would
contradict randomized SH, for every power strictly between zero and one. -/
theorem gapMaxTwoSAT_power_lower_bounds {P : GapKSATSpec} (hw : 2 ≤ P.width)
    (hc : P.completeness ≤ 7 / 10) (hs : 7 / 10 - 1 / (30 * 2 ^ 77) ≤ P.soundness)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime (GapKSAT P)
      encCNF ErrorModel.deterministic List.length p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (GapKSAT P)
      encCNF ErrorModel.bounded List.length p) := by
  let s : ℝ := 1 - 1 / (3 * 2 ^ 77)
  have hs' : (6 + s) / 10 ≤ P.soundness := by
    calc
      (6 + s) / 10 = 7 / 10 - 1 / (30 * 2 ^ 77) := by norm_num [s]
      _ ≤ P.soundness := hs
  obtain ⟨f, hf, hfy, hfn, hlenf⟩ :=
    exists_linear_clause_reduction_GapThreeSAT_GapExactThreeSAT (s := s)
      (by norm_num [s]) (by norm_num [s])
  obtain ⟨g, hg, hgy, hgn, hleng⟩ :=
    exists_linear_clause_reduction_GapExactThreeSAT_GapKSAT hw hc hs'
  have hsize (φ : CNF ℕ) :
      ((g (f φ)).length + 1 : ℝ) ≤ (↑(21 : ℕ) + 1 : ℝ) * (φ.length + 1 : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact_mod_cast (show (g (f φ)).length + 1 ≤ (21 + 1) * (φ.length + 1) by
      have h₁ := hlenf φ
      have h₂ := hleng (f φ)
      omega)
  have pullback {E : ErrorModel} (h : SolvesWithErrorInPowerExpTime (GapKSAT P)
      encCNF E List.length p) :
      SolvesWithErrorInPowerExpTime (GapThreeSAT s) encCNF E List.length p := by
    simpa only [one_mul] using h.of_polyTime_promiseReduction (hg.comp hf)
      (hgy.comp hfy) (hgn.comp hfn) hsize zero_le_one hp.le
  obtain ⟨hdet, hrand⟩ := gapThreeSAT_power_lower_bounds hp hp'
  exact ⟨fun h hsolver => hdet h (pullback hsolver), fun h hsolver => hrand h (pullback hsolver)⟩

private example (h : rSH) :
    let P : GapKSATSpec := ⟨2, 7 / 10, 7 / 10 - 1 / (30 * 2 ^ 77),
      by norm_num, by norm_num, by norm_num⟩
    ¬SolvesWithErrorInPowerExpTime (GapKSAT P) encCNF ErrorModel.bounded List.length (1 / 2) := by
  intro P
  exact (gapMaxTwoSAT_power_lower_bounds (P := P) le_rfl le_rfl le_rfl
    (by norm_num) (by norm_num)).2 h

end Cslib.Complexity
