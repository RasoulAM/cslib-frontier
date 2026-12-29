/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.GapTwoCSP
public import CslibFrontier.Computability.PCP.Encoded.RegularDegree
import CslibFrontier.Computability.Complexity.FineGrained.GapTwoCSPAmplified
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.Family
import CslibFrontier.Foundations.Combinatorics.Expander.AffineFamily

/-!
# Lower bounds for regular gap 2-CSP and Max 2-CSP

Split vertices into clouds of their incident half-edges, with equality constraints along the
arithmetic expander on each cloud. The fixed degree bounds edge growth linearly. The expander gap
estimate preserves a constant fraction of the input violation fraction, and tabulation retains
the regular edge list and its 128-label constraint values.

## Main results

* `Cslib.Complexity.gapTwoCSP_regular_power_lower_bounds` gives lower bounds in the number of
  stored edge occurrences under SH and randomized SH, respectively.
* `Cslib.Complexity.gapTwoCSP_regular_vertexCount_power_lower_bounds` gives decision lower
  bounds in the declared vertex count.
* `Cslib.Complexity.maxTwoCSP_regular_approximation_power_lower_bounds` and
  `Cslib.Complexity.maxTwoCSP_regular_vertexCount_approximation_power_lower_bounds` give the
  corresponding approximation search lower bounds.
-/

public section

namespace Cslib.Complexity

open Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM

private abbrev DegreeLabel := RotationMap.AffinePlaneFamilyLabel (ZMod 257) 257

/-- Enumerate the fixed arithmetic field in `ZMod.finEquiv` order. -/
private local instance instFinEnumZMod257 : FinEnum (ZMod 257) :=
  FinEnum.ofEquiv (Fin 257) (ZMod.finEquiv 257).toEquiv.symm

private example : (⟨1, [⟨0, 0, ()⟩, ⟨0, 0, ()⟩]⟩ : Graph Unit).IsRegular 2 := by
  let e : Fin 2 ≃ Fin 1 × Fin 2 := (@finProdFinEquiv 1 2).symm
  exact ⟨e, e, fun i => by fin_cases i <;> decide⟩

private theorem gapTwoCSP_regular_power_lower_bounds_of_measure {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {measure : Graph (SelectedAlphabet → SelectedAlphabet → Bool) → ℕ}
    (hle : ∀ g, measure g ≤ g.vertices + g.edges.length) :
    (SH → ¬SolvesWithErrorInPowerExpTime
      ((GapTwoCSP (Bool × (Fin 6 → Bool)) (1 - 1 / (2 * (1 + 2 * 257 ^ 12) * 2 ^ 61))).restrict
        {g | g.IsRegular (1 + 2 * 257 ^ 12)})
      (Graph.encoding encConstraintTable) ErrorModel.deterministic measure p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime
      ((GapTwoCSP (Bool × (Fin 6 → Bool)) (1 - 1 / (2 * (1 + 2 * 257 ^ 12) * 2 ^ 61))).restrict
        {g | g.IsRegular (1 + 2 * 257 ^ 12)})
      (Graph.encoding encConstraintTable) ErrorModel.bounded measure p) := by
  let labels := FinEnum.toList DegreeLabel
  let fallback := fun (_ _ : SelectedAlphabet) => true
  let reduce := Graph.degreeReduce fallback RotationMap.arithmeticExpanderRotate labels
  let r := fun g => (reduce g).mapConstraints (Graph.degreeReduceEval id)
  have hpoly : ComputableInPolyTime r (Graph.encoding encConstraintTable)
      (Graph.encoding encConstraintTable) :=
    (Graph.isPolyTime_tabulateConstraints (Graph.isPolyTime_degreeReduceEval
      (Graph.isPolyTime_constraintTableEval (encProd encBool (encPi encBool))))).comp
      (Graph.isPolyTime_degreeReduce _ labels RotationMap.arithmeticExpanderRotate
        (RotationMap.polytime_arithmeticExpanderRotate (encFinEnum DegreeLabel)))
  have hcard : Fintype.card DegreeLabel = 2 * 257 ^ 12 :=
    RotationMap.card_affinePlaneFamilyLabel (ZMod.finEquiv 257).toEquiv.symm
  have hregular (g : Graph (SelectedAlphabet → SelectedAlphabet → Bool)) :
      (r g).IsRegular (1 + 2 * 257 ^ 12) := by
    rw [← hcard]
    change ((reduce g).mapConstraints (Graph.degreeReduceEval id)).IsRegular
      (1 + Fintype.card DegreeLabel)
    apply Graph.IsRegular.mapConstraints
    exact g.isRegular_degreeReduce (D := DegreeLabel) fallback RotationMap.arithmeticExpander
      RotationMap.arithmeticExpanderRotate RotationMap.arithmeticExpanderRotate_eq labels
      FinEnum.nodup_toList FinEnum.mem_toList
  have pullback {E : ErrorModel}
      (h : SolvesWithErrorInPowerExpTime
        ((GapTwoCSP SelectedAlphabet (1 - 1 / (2 * (1 + 2 * 257 ^ 12) * 2 ^ 61))).restrict
          {g | g.IsRegular (1 + 2 * 257 ^ 12)})
        (Graph.encoding encConstraintTable) E measure p) :
      SolvesWithErrorInPowerExpTime
        ((GapTwoCSP SelectedAlphabet (1 - 1 / 2 ^ 61)).restrict {g | g.WellFormed})
        (Graph.encoding encConstraintTable) E (fun g => g.edges.length) p := by
    refine h.of_polyTime_linear_promiseReduction (r := r) (K := 2 * (2 + labels.length))
      hpoly ?_ ?_ ?_ hp.le
    · intro g hg
      refine ⟨mem_yes_GapTwoCSP.mpr ?_, hregular g⟩
      rw [show r g = (reduce g).mapConstraints (Graph.degreeReduceEval id) from rfl,
        Graph.satisfiable_mapConstraints_iff]
      exact (g.satisfiable_degreeReduce_iff id fallback RotationMap.arithmeticExpander
        RotationMap.arithmeticExpanderRotate RotationMap.arithmeticExpanderRotate_eq labels
        FinEnum.nodup_toList FinEnum.mem_toList).mpr
        ((g.toGraph id).satisfiable_degreeReduce _ (mem_yes_GapTwoCSP.mp hg.1))
    · intro g hg
      refine ⟨(mem_no_GapTwoCSP (by norm_num)).mpr ?_, hregular g⟩
      rw [show r g = (reduce g).mapConstraints (Graph.degreeReduceEval id) from rfl,
        Graph.unsatVal_mapConstraints]
      have hgap := g.le_unsatVal_degreeReduce id fallback RotationMap.arithmeticExpander
        RotationMap.arithmeticExpanderRotate RotationMap.arithmeticExpanderRotate_eq labels
        FinEnum.nodup_toList FinEnum.mem_toList _
        RotationMap.spectralExpansion_arithmeticExpander_le
      rw [hcard] at hgap
      have hs := (mem_no_GapTwoCSP (by norm_num : (1 - 1 / 2 ^ 61 : ℝ) < 1)).mp hg.1
      norm_num at hs hgap ⊢
      linarith
    · intro g
      refine (hle (r g)).trans (Nat.le_add_right_of_le ?_)
      rw [show r g = (reduce g).mapConstraints (Graph.degreeReduceEval id) from rfl,
        Graph.vertices_mapConstraints, Graph.length_edges_mapConstraints,
        show (reduce g).vertices = 2 * g.edges.length from rfl,
        show (reduce g).edges.length = 2 * g.edges.length * (1 + labels.length)
          from Graph.length_edges_degreeReduce _ _ _ _]
      exact (by ring : 2 * g.edges.length + 2 * g.edges.length * (1 + labels.length) =
        2 * (2 + labels.length) * g.edges.length).le
  obtain ⟨hdet, hrand⟩ := gapTwoCSP_amplified_power_lower_bounds hp hp'
  exact ⟨fun hSH h => hdet hSH (pullback h), fun hrSH h => hrand hrSH (pullback h)⟩

/-- The regular 128-label gap problem inherits the amplified 2-CSP lower bound. Each vertex
has `1 + 2 * 257 ^ 12` incoming and outgoing edge occurrences. The reduction preserves perfect
completeness and loses a factor of `2 * (1 + 2 * 257 ^ 12)` in the violation gap. -/
theorem gapTwoCSP_regular_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime
      ((GapTwoCSP (Bool × (Fin 6 → Bool)) (1 - 1 / (2 * (1 + 2 * 257 ^ 12) * 2 ^ 61))).restrict
        {g | g.IsRegular (1 + 2 * 257 ^ 12)})
      (Graph.encoding encConstraintTable) ErrorModel.deterministic (fun g => g.edges.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime
      ((GapTwoCSP (Bool × (Fin 6 → Bool)) (1 - 1 / (2 * (1 + 2 * 257 ^ 12) * 2 ^ 61))).restrict
        {g | g.IsRegular (1 + 2 * 257 ^ 12)})
      (Graph.encoding encConstraintTable) ErrorModel.bounded (fun g => g.edges.length) p) :=
  gapTwoCSP_regular_power_lower_bounds_of_measure hp hp' (fun _ => Nat.le_add_left _ _)

/-- The regular 128-label decision bound also holds with the number of declared vertices as
the exponent parameter. The encoding length still contributes a polynomial factor. -/
theorem gapTwoCSP_regular_vertexCount_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime
      ((GapTwoCSP (Bool × (Fin 6 → Bool)) (1 - 1 / (2 * (1 + 2 * 257 ^ 12) * 2 ^ 61))).restrict
        {g | g.IsRegular (1 + 2 * 257 ^ 12)})
      (Graph.encoding encConstraintTable) ErrorModel.deterministic Graph.vertices p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime
      ((GapTwoCSP (Bool × (Fin 6 → Bool)) (1 - 1 / (2 * (1 + 2 * 257 ^ 12) * 2 ^ 61))).restrict
        {g | g.IsRegular (1 + 2 * 257 ^ 12)})
      (Graph.encoding encConstraintTable) ErrorModel.bounded Graph.vertices p) :=
  gapTwoCSP_regular_power_lower_bounds_of_measure hp hp' (fun _ => Nat.le_add_right _ _)

/-- The regular 128-label edge-count bound rules out finding a labelling that retains a
fraction `ρ` above the soundness threshold of the optimum. -/
theorem maxTwoCSP_regular_approximation_power_lower_bounds {ρ p : ℝ}
    (hρ : 1 - 1 / (2 * (1 + 2 * 257 ^ 12) * 2 ^ 61) < ρ) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬ApproximatesMaxTwoCSPOverInPowerExpTime
      (encProd encBool (encPi encBool) : (Bool × (Fin 6 → Bool)) ↪ List Bool) ρ 0 p
      (domain := {g | g.IsRegular (1 + 2 * 257 ^ 12)})) ∧
    (rSH → ¬ApproximatesMaxTwoCSPOverInPowerExpTime
      (encProd encBool (encPi encBool) : (Bool × (Fin 6 → Bool)) ↪ List Bool) ρ (1 / 3) p
      (domain := {g | g.IsRegular (1 + 2 * 257 ^ 12)})) := by
  have hs : (1 - 1 / (2 * (1 + 2 * 257 ^ 12) * 2 ^ 61) : ℝ) < 1 := by norm_num
  obtain ⟨hdet, hrand⟩ := gapTwoCSP_regular_power_lower_bounds hp hp'
  exact ⟨fun hSH h => hdet hSH (h.solves_gap (E := ErrorModel.deterministic) hs hρ),
    fun hrSH h => hrand hrSH (h.solves_gap (E := ErrorModel.bounded) hs hρ)⟩

/-- The regular 128-label approximation search bound also holds in the declared vertex count. -/
theorem maxTwoCSP_regular_vertexCount_approximation_power_lower_bounds {ρ p : ℝ}
    (hρ : 1 - 1 / (2 * (1 + 2 * 257 ^ 12) * 2 ^ 61) < ρ) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬ApproximatesMaxTwoCSPOverInPowerExpTime
      (encProd encBool (encPi encBool) : (Bool × (Fin 6 → Bool)) ↪ List Bool) ρ 0 p Graph.vertices
      {g | g.IsRegular (1 + 2 * 257 ^ 12)}) ∧
    (rSH → ¬ApproximatesMaxTwoCSPOverInPowerExpTime
      (encProd encBool (encPi encBool) : (Bool × (Fin 6 → Bool)) ↪ List Bool) ρ (1 / 3) p
      Graph.vertices {g | g.IsRegular (1 + 2 * 257 ^ 12)}) := by
  have hs : (1 - 1 / (2 * (1 + 2 * 257 ^ 12) * 2 ^ 61) : ℝ) < 1 := by norm_num
  obtain ⟨hdet, hrand⟩ := gapTwoCSP_regular_vertexCount_power_lower_bounds hp hp'
  exact ⟨fun hSH h => hdet hSH (h.solves_gap (E := ErrorModel.deterministic) hs hρ),
    fun hrSH h => hrand hrSH (h.solves_gap (E := ErrorModel.bounded) hs hρ)⟩

end Cslib.Complexity
