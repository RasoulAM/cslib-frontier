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
public import CslibFrontier.Computability.Complexity.Problems.ChromaticNumber
import CslibFrontier.Computability.Complexity.FineGrained.GraphProblems
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup

/-!
# Vertex-count lower bounds for chromatic-number approximation

A proper coloring using fewer than four colors certifies 3-colorability. A search algorithm
with approximation factor below `4/3` must return such a coloring on a 3-colorable input
whenever it succeeds. Renumbering the distinct colors used on declared vertices gives a
bounded list for the existing three-color check. The resulting 3-coloring decider has the same
power in the running time.

## Main definitions

* `Cslib.Complexity.ApproximatesChromaticNumberInPowerExpTime`: a time bound for returning an
  approximate coloring as a list of colors.

## Main results

* `Cslib.Complexity.chromaticNumber_approximation_power_lower_bounds`: the deterministic and
  bounded-error lower bounds at factors below `4/3`.
-/

public section

namespace Cslib.Complexity

open PromiseProblem Turing.MultiTapeTM

/-- An approximate coloring uses at most `ρ` times the chromatic number many distinct colors
on the declared vertices, with different colors on adjacent vertices. Color labels are read
from the output list at their vertex's first occurrence, defaulting to zero for a missing entry.
The clock counts declared vertex entries and bounds seed preparation and every run. -/
@[expose] def ApproximatesChromaticNumberInPowerExpTime (ρ ε p : ℝ) : Prop :=
  SearchesWithErrorInPowerExpTime Set.univ
    (fun (G : Graph) (cs : List ℕ) =>
      (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v →
        colorOf G cs u ≠ colorOf G cs v) ∧
      ((G.vertices.map (colorOf G cs)).toFinset.card : ℝ) ≤ ρ * G.induced.chromaticNumber.toNat)
    encGraph (encList encNat) ε (fun G => G.vertices.length) p

private def usedColors (x : Graph × List ℕ) : List ℕ :=
  (x.1.vertices.map (colorOf x.1 x.2)).dedup

private def compactColors (x : Graph × List ℕ) : List ℕ :=
  x.1.vertices.map fun v => (usedColors x).idxOf (colorOf x.1 x.2 v)

private theorem computableInPolyTime_compactColors :
    ComputableInPolyTime compactColors encColoredGraph (encList encNat) := by
  have hpalette : ComputableInPolyTime usedColors encColoredGraph (encList encNat) := by
    unfold usedColors
    exact ComputableInPolyTime.dedup (by fun_prop)
  unfold compactColors
  apply ComputableInPolyTime.mapWithInput (by fun_prop)
  exact ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.idxOfWithInput_beq (hpalette.comp (ComputableInPolyTime.fst _ _))
      (by fun_prop))

private def checkThreeColors (x : Graph × List ℕ) : Bool :=
  ChromaticNumber.checkColoring (⟨x.1, 3⟩, compactColors x)

private theorem computableInPolyTime_checkThreeColors :
    ComputableInPolyTime checkThreeColors encColoredGraph encBool := by
  unfold checkThreeColors
  exact ChromaticNumber.computableInPolyTime_checkColoring.comp
    (ComputableInPolyTime.prod (by fun_prop) computableInPolyTime_compactColors)

-- Arbitrary labels on the endpoints of a single edge still need just two colors.
private example : checkThreeColors (⟨[0, 1], [(0, 1)]⟩, [8, 11]) = true := by decide

private theorem solvesThreeColoring_of_approximatesChromaticNumber {ρ p : ℝ} {E : ErrorModel}
    (hρ : ρ < 4 / 3) (h : ApproximatesChromaticNumberInPowerExpTime ρ E.yesErr p) :
    SolvesWithErrorInPowerExpTime (ofSet ThreeColoring) encGraph E
      (fun G => G.vertices.length) p := by
  refine SearchesWithErrorInPowerExpTime.solvesWithError h (Set.subset_univ _)
    computableInPolyTime_checkThreeColors ?_ ?_
  · intro G hG cs hcs
    obtain ⟨hproper, hbound⟩ := hcs
    have hχ : G.induced.chromaticNumber ≤ (3 : ℕ) :=
      mem_ChromaticNumber_iff_chromaticNumber_le.1 hG
    have hχ' : G.induced.chromaticNumber.toNat ≤ 3 := ENat.toNat_le_toNat hχ (by simp)
    have hk : ((usedColors (G, cs)).length : ℝ) < 4 := calc
      ((usedColors (G, cs)).length : ℝ) ≤ ρ * G.induced.chromaticNumber.toNat := by
        simpa only [usedColors, List.card_toFinset] using hbound
      _ ≤ max ρ 0 * 3 := mul_le_mul (le_max_left _ _) (by exact_mod_cast hχ')
        (Nat.cast_nonneg _) (le_max_right _ _)
      _ < 4 := by linarith [max_lt hρ (by norm_num : (0 : ℝ) < 4 / 3)]
    have hk' : (usedColors (G, cs)).length ≤ 3 := by
      have : (usedColors (G, cs)).length < 4 := by exact_mod_cast hk
      omega
    have hmem {v} (hv : v ∈ G.vertices) : colorOf G cs v ∈ usedColors (G, cs) :=
      List.mem_dedup.2 (List.mem_map_of_mem hv)
    refine (ChromaticNumber.checkColoring_iff (⟨G, 3⟩, compactColors (G, cs))).2 ⟨?_, ?_⟩
    · intro v hv
      simp only [compactColors, colorOf_map hv]
      exact (List.idxOf_lt_length_iff.2 (hmem hv)).trans_le hk'
    · intro u hu v hv hadj
      simp only [compactColors, colorOf_map hu, colorOf_map hv]
      exact fun heq => hproper u hu v hv hadj ((List.idxOf_inj (hmem hu)).1 heq)
  · intro G hG cs
    cases hcheck : checkThreeColors (G, cs)
    · rfl
    · obtain ⟨hlt, hadj⟩ :=
        (ChromaticNumber.checkColoring_iff (⟨G, 3⟩, compactColors (G, cs))).1 hcheck
      exact (hG (mem_KColoring_iff.2 ⟨colorOf G (compactColors (G, cs)), hlt, hadj⟩)).elim

/-- Under SH and randomized SH, deterministic and bounded-error algorithms, respectively, cannot
return a coloring with approximation factor `ρ < 4/3` at any positive power below one in the
declared vertex count, with polynomial overhead in the graph encoding length. -/
theorem chromaticNumber_approximation_power_lower_bounds {ρ p : ℝ}
    (hρ : ρ < 4 / 3) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬ApproximatesChromaticNumberInPowerExpTime ρ 0 p) ∧
    (rSH → ¬ApproximatesChromaticNumberInPowerExpTime ρ (1 / 3) p) := by
  constructor
  · intro hSH happrox
    exact hSH.not_decidableInPowerExpTime_ThreeColoring_vertices hp hp'
      (solvesWithErrorInPowerExpTime_deterministic_iff.1
        (solvesThreeColoring_of_approximatesChromaticNumber (E := ErrorModel.deterministic) hρ
          happrox))
  · intro hrSH happrox
    exact hrSH.not_solvesWithErrorInPowerExpTime_ThreeColoring_vertices hp hp'
      (solvesThreeColoring_of_approximatesChromaticNumber (E := ErrorModel.bounded) hρ happrox)

end Cslib.Complexity
