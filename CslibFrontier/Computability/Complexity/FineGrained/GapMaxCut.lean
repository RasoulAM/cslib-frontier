/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSearchPowerTime
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.Complexity.Problems.MaxCut.SimpleGap
import CslibFrontier.Computability.Complexity.FineGrained.GapMaxTwoSAT
import CslibFrontier.Computability.PCP.Approximation.MaxCut

/-!
# Fixed-power lower bounds for gap Max-Cut

The Max-2SAT graph compiler produces `21` simple edges per clause and maps a formula value `v`
to the cut fraction `(18 + 2 * v) / 21`. Thus the Max-2SAT gap bounds under SH and randomized SH
give lower bounds in the number of simple edges and in the number of declared vertices for
unweighted Max-Cut.

## Main definitions

* `Cslib.Complexity.ApproximatesMaxCutInPowerExpTime`: search for a cut with a guaranteed
  fraction of the optimum, with the clock measured in simple edges.
* `Cslib.Complexity.ApproximatesMaxCutInPowerExpTimeWithMeasure`: search with a specified clock
  measure.

## Main results

* `Cslib.Complexity.gapSimpleMaxCut_power_lower_bounds`: deterministic and bounded-error lower
  bounds for distinguishing cut fractions above and below the two thresholds.
* `Cslib.Complexity.gapSimpleMaxCut_vertexCount_power_lower_bounds`: the corresponding decision
  bounds in the number of distinct declared vertices.
* `Cslib.Complexity.maxCut_approximation_power_lower_bounds`: the bounds for returning a cut.
* `Cslib.Complexity.maxCut_vertexCount_approximation_power_lower_bounds`: the corresponding search
  bounds in the number of distinct declared vertices.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM SimpleMaxCut

private theorem gapSimpleMaxCut_power_lower_bounds_of_measure {c s p : ℝ}
    {μ : Graph → ℕ} {K : ℕ} (hsize : ∀ φ, μ (twoSATGraph φ) ≤ K * φ.length)
    (hc : c ≤ 97 / 105) (hs : 97 / 105 - 1 / (315 * 2 ^ 77) ≤ s)
    (hsc : s < c) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime (GapSimpleMaxCut c s)
      encGraph ErrorModel.deterministic μ p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (GapSimpleMaxCut c s)
      encGraph ErrorModel.bounded μ p) := by
  let P : GapKSATSpec := ⟨2, 7 / 10, 7 / 10 - 1 / (30 * 2 ^ 77),
    by norm_num, by norm_num, by norm_num⟩
  obtain ⟨hy, hn⟩ := mapsTo_twoSATGraph_gap (P := P) le_rfl
    (by simpa only [show (18 + 2 * P.completeness) / 21 = 97 / 105 by norm_num [P]] using hc)
    (by simpa only [show (18 + 2 * P.soundness) / 21 =
      97 / 105 - 1 / (315 * 2 ^ 77) by norm_num [P]] using hs) hsc
  have pullback {E : ErrorModel} (h : SolvesWithErrorInPowerExpTime (GapSimpleMaxCut c s)
      encGraph E μ p) :
      SolvesWithErrorInPowerExpTime (GapKSAT P) encCNF E List.length p :=
    h.of_polyTime_linear_promiseReduction computableInPolyTime_twoSATGraph hy hn
      (K := K) (fun φ => (hsize φ).trans (Nat.le_add_right _ K)) hp.le
  obtain ⟨hdet, hrand⟩ := gapMaxTwoSAT_power_lower_bounds (P := P) le_rfl le_rfl le_rfl hp hp'
  exact ⟨fun h hsolver => hdet h (pullback hsolver), fun h hsolver => hrand h (pullback hsolver)⟩

/-- A gap Max-Cut solver would contradict SH in the deterministic case or randomized SH in the
bounded-error case, at every positive exponent power below one in the number of simple edges.
The reduction gives completeness `97 / 105` and soundness `97 / 105 - 1 / (315 * 2 ^ 77)`.
Relaxing either threshold preserves the bound as long as the gap stays positive. -/
theorem gapSimpleMaxCut_power_lower_bounds {c s p : ℝ} (hc : c ≤ 97 / 105)
    (hs : 97 / 105 - 1 / (315 * 2 ^ 77) ≤ s) (hsc : s < c) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime (GapSimpleMaxCut c s)
      encGraph ErrorModel.deterministic (fun G => G.induced.edgeFinset.card) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (GapSimpleMaxCut c s)
      encGraph ErrorModel.bounded (fun G => G.induced.edgeFinset.card) p) :=
  gapSimpleMaxCut_power_lower_bounds_of_measure (K := 21)
    (fun φ => (card_edgeFinset_twoSATGraph φ).le) hc hs hsc hp hp'

/-- The fixed-power gap Max-Cut bounds at completeness `97 / 105` and soundness
`97 / 105 - 1 / (315 * 2 ^ 77)` also hold in the number of distinct declared vertices.
Relaxing the thresholds preserves the bound when the gap stays positive. -/
theorem gapSimpleMaxCut_vertexCount_power_lower_bounds {c s p : ℝ} (hc : c ≤ 97 / 105)
    (hs : 97 / 105 - 1 / (315 * 2 ^ 77) ≤ s) (hsc : s < c) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime (GapSimpleMaxCut c s)
      encGraph ErrorModel.deterministic (fun G => G.vertices.toFinset.card) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (GapSimpleMaxCut c s)
      encGraph ErrorModel.bounded (fun G => G.vertices.toFinset.card) p) :=
  gapSimpleMaxCut_power_lower_bounds_of_measure card_vertices_twoSATGraph_le hc hs hsc hp hp'

private example (h : rSH) :
    ¬SolvesWithErrorInPowerExpTime (GapSimpleMaxCut (97 / 105) (97 / 105 - 1 / (315 * 2 ^ 77)))
      encGraph ErrorModel.bounded (fun G => G.induced.edgeFinset.card) (1 / 2) :=
  (gapSimpleMaxCut_power_lower_bounds le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)).2 h

/-- Return one side of a cut with at least the fraction `ρ` of the optimum, with failure
probability at most `ε`. The cut side is the set of listed vertices that the graph declares.
The time is exponential in the `p`-th power of the input measure `μ` with polynomial encoding
overhead. -/
@[expose] def ApproximatesMaxCutInPowerExpTimeWithMeasure (μ : Graph → ℕ) (ρ ε p : ℝ) : Prop :=
  SearchesWithErrorInPowerExpTime Set.univ
    (fun (G : Graph) (l : List ℕ) => ρ * maxCut G ≤
      (G.induced.interedges (l.toFinset.subtype (· ∈ G.vertices))
        (l.toFinset.subtype (· ∈ G.vertices))ᶜ).card)
    encGraph (encList encNat) ε μ p

/-- Return an approximate cut with the number of simple edges as the input measure. -/
@[expose] def ApproximatesMaxCutInPowerExpTime (ρ ε p : ℝ) : Prop :=
  ApproximatesMaxCutInPowerExpTimeWithMeasure (fun G => G.induced.edgeFinset.card) ρ ε p

/-- Score the returned cut to solve any gap with soundness less than `ρ` times completeness. -/
theorem ApproximatesMaxCutInPowerExpTimeWithMeasure.solves_gap {c s ρ p : ℝ} {E : ErrorModel}
    {μ : Graph → ℕ} (h : ApproximatesMaxCutInPowerExpTimeWithMeasure μ ρ E.yesErr p)
    (hgap : s < ρ * c) :
    SolvesWithErrorInPowerExpTime (GapSimpleMaxCut c s) encGraph E μ p := by
  obtain ⟨test, ht, hy, hn⟩ := GapSimpleMaxCut.exists_polyTime_scoreTest hgap
    (ComputableInPolyTime.fst encGraph (encList encNat)) computableInPolyTime_card_interedges
    (fun _ => le_maxCut_iff.2 ⟨_, le_rfl⟩)
  exact SearchesWithErrorInPowerExpTime.solvesWithError h (fun _ _ => Set.mem_univ _) ht
    (fun G hG l hgood => hy (G, l) hG hgood) (fun G hG l => hn (G, l) hG)

private theorem maxCut_approximation_power_lower_bounds_of_gap {ρ p : ℝ} {μ : Graph → ℕ}
    (hρ : 1 - 1 / (291 * 2 ^ 77) < ρ)
    (hDecision :
      let Q := GapSimpleMaxCut (97 / 105) (97 / 105 - 1 / (315 * 2 ^ 77))
      (SH → ¬SolvesWithErrorInPowerExpTime Q encGraph ErrorModel.deterministic μ p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime Q encGraph ErrorModel.bounded μ p)) :
    (SH → ¬ApproximatesMaxCutInPowerExpTimeWithMeasure μ ρ 0 p) ∧
    (rSH → ¬ApproximatesMaxCutInPowerExpTimeWithMeasure μ ρ (1 / 3) p) := by
  have hgap : (97 / 105 - 1 / (315 * 2 ^ 77) : ℝ) < ρ * (97 / 105) := calc
    _ = (1 - 1 / (291 * 2 ^ 77)) * (97 / 105) := by norm_num
    _ < _ := mul_lt_mul_of_pos_right hρ (by norm_num)
  obtain ⟨hdet, hrand⟩ := hDecision
  exact ⟨fun hSH h => hdet hSH (h.solves_gap (E := ErrorModel.deterministic) hgap),
    fun hSH h => hrand hSH (h.solves_gap (E := ErrorModel.bounded) hgap)⟩

/-- Under SH or randomized SH, a cut retaining more than `1 - 1 / (291 * 2 ^ 77)` of the optimum
cannot be found at every input in deterministic or bounded-error time, respectively, at any
positive exponent power below one in the simple edge count. -/
theorem maxCut_approximation_power_lower_bounds {ρ p : ℝ}
    (hρ : 1 - 1 / (291 * 2 ^ 77) < ρ) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬ApproximatesMaxCutInPowerExpTime ρ 0 p) ∧
    (rSH → ¬ApproximatesMaxCutInPowerExpTime ρ (1 / 3) p) :=
  maxCut_approximation_power_lower_bounds_of_gap hρ
    (gapSimpleMaxCut_power_lower_bounds le_rfl le_rfl (by norm_num) hp hp')

/-- The Max-Cut search bounds also hold at every positive exponent power below one in the
number of distinct declared vertices, for a retained fraction above `1 - 1 / (291 * 2 ^ 77)`. -/
theorem maxCut_vertexCount_approximation_power_lower_bounds {ρ p : ℝ}
    (hρ : 1 - 1 / (291 * 2 ^ 77) < ρ) (hp : 0 < p) (hp' : p < 1) :
    let μ : Graph → ℕ := fun G => G.vertices.toFinset.card
    (SH → ¬ApproximatesMaxCutInPowerExpTimeWithMeasure μ ρ 0 p) ∧
    (rSH → ¬ApproximatesMaxCutInPowerExpTimeWithMeasure μ ρ (1 / 3) p) :=
  maxCut_approximation_power_lower_bounds_of_gap hρ
    (gapSimpleMaxCut_vertexCount_power_lower_bounds le_rfl le_rfl (by norm_num) hp hp')

private example (h : rSH) : ¬ApproximatesMaxCutInPowerExpTime 1 (1 / 3) (1 / 2) :=
  (maxCut_approximation_power_lower_bounds (by norm_num) (by norm_num) (by norm_num)).2 h

end Cslib.Complexity
