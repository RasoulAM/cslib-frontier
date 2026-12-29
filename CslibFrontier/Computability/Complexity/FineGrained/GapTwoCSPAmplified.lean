/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.GapTwoCSP
import CslibFrontier.Computability.Complexity.FineGrained.GapSatisfiabilityHypothesis
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.PCP.Encoded.GapTheorem

/-!
# Edge-count lower bounds for amplified gap 2-CSP

The compact 3-CNF graph and the alphabet reduction retain constant fractions of the source
gap. Since the source gap is already constant, a fixed budget in the arithmetic amplifier
suffices to reach the final gap. On width-three formulas, both the number of output edges and
the number of declared vertices are linear in the source clause count.

## Main results

* `Cslib.Complexity.gapTwoCSP_amplified_power_lower_bounds` gives edge-count lower bounds
  for well-formed 128-label constraint graphs under SH and randomized SH.
* `Cslib.Complexity.gapTwoCSP_amplified_vertexCount_power_lower_bounds` gives decision lower
  bounds in the declared vertex count.
* `Cslib.Complexity.maxTwoCSP_amplified_approximation_power_lower_bounds` gives the corresponding
  edge-count approximation search bounds.
* `Cslib.Complexity.maxTwoCSP_amplified_vertexCount_approximation_power_lower_bounds` gives
  approximation search bounds in the declared vertex count.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM
open ConstraintGraph.Amplification.Arithmetic

attribute [local instance] HadamardTester.instFinEnumBool

private theorem gapTwoCSP_amplified_power_lower_bounds_of_measure {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {measure : Graph (SelectedAlphabet → SelectedAlphabet → Bool) → ℕ}
    (hle : ∀ g, measure g ≤ g.vertices + g.edges.length) :
    (SH → ¬SolvesWithErrorInPowerExpTime
      ((GapTwoCSP (Bool × (Fin 6 → Bool)) (1 - 1 / 2 ^ 61)).restrict {g | g.WellFormed})
      (Graph.encoding encConstraintTable) ErrorModel.deterministic measure p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime
      ((GapTwoCSP (Bool × (Fin 6 → Bool)) (1 - 1 / 2 ^ 61)).restrict {g | g.WellFormed})
      (Graph.encoding encConstraintTable) ErrorModel.bounded measure p) := by
  let guard (φ : CNF ℕ) := if φ.all (fun c => decide (c.length ≤ 3)) then φ else []
  have hguard : ComputableInPolyTime guard encCNF encCNF :=
    ComputableInPolyTime.ite' (computableInPolyTime_all_length_le 3) .id' (.const [])
  have hagree (φ : CNF ℕ) (hw : ∀ c ∈ φ, c.length ≤ 3) : guard φ = φ :=
    ite_eq_left (by simpa using hw)
  let start (φ : CNF ℕ) := (Graph.ofCompactCNF (guard φ)).composeSelectedEnumerated
  have hstart_eq (φ : CNF ℕ) (hw : ∀ c ∈ φ, c.length ≤ 3) :
      start φ = (Graph.ofCompactCNF φ).composeSelectedEnumerated := by
    dsimp only [start]
    rw [hagree φ hw]
  let budget : ℕ := 2 ^ 29
  have hstart : ComputableInPolyTime start encCNF (Graph.encoding encConstraintTable) :=
    Graph.isPolyTime_composeSelectedEnumerated
      (Graph.isPolyTime_ofCompactCNF hguard)
  obtain ⟨f, factor, hf, hsat, hgap, hwf, -, hsize⟩ :=
    Graph.exists_arithmeticAmplification_of_gap_budget hstart
      (fun φ => (Graph.wellFormed_ofCompactCNF (guard φ)).composeSelectedEnumerated)
      (budget := fun _ => budget) (ComputableInPolyTime.const _)
  let A := Nat.card (Graph.SelectedComposeSlot (Fin 3 → Bool))
  let B := Nat.card (Fin 5 × HadamardTester.Rand (Fin 3 → Bool))
  let K := factor ^ Nat.clog 2 budget * (11 * A + 18 * B)
  refine gapThreeSAT_power_lower_bounds_of_polyTime_linear_reduction (K := K) hf ?_ ?_ ?_ hp hp'
  · intro φ hφ
    have hyes := yes_GapThreeSAT ▸ hφ
    refine ⟨mem_yes_GapTwoCSP.mpr ((hsat φ).mpr ?_), hwf φ⟩
    rw [hstart_eq φ hyes.1, Graph.satisfiable_composeSelectedEnumerated_iff,
      Graph.satisfiable_ofCompactCNF_iff φ hyes.1]
    exact hyes.2
  · intro φ hφ
    have hno := (mem_no_GapThreeSAT (by norm_num)).mp hφ
    have hcompact := Graph.le_unsatVal_ofCompactCNF φ ((CNF.le_unsatVal_iff φ).mp hno.2)
    have hcompose := (div_le_div_of_nonneg_right hcompact (by norm_num : (0 : ℝ) ≤ 840)).trans
      (Graph.le_unsatVal_composeSelectedEnumerated (Graph.ofCompactCNF φ))
    refine ⟨(mem_no_GapTwoCSP (by norm_num)).mpr ?_, hwf φ⟩
    have hamplified := hgap φ (calc
      gap ≤ (budget : ℝ) * ((1 - (1 - 1 / (3 * 2 ^ 77))) / 3 / 840) := by
        norm_num [gap, budget]
      _ ≤ (budget : ℝ) * ((start φ).toGraph id).unsatVal := by
        rw [hstart_eq φ hno.1]
        exact mul_le_mul_of_nonneg_left hcompose (Nat.cast_nonneg budget))
    simpa only [gap, sub_sub_cancel] using hamplified
  · intro φ
    have hwidth : ∀ c ∈ guard φ, c.length ≤ 3 := by
      dsimp only [guard]
      split_ifs with hw
      · simpa using hw
      · simp
    have hlength : (guard φ).length ≤ φ.length := by
      dsimp only [guard]
      split_ifs <;> simp
    have hcompactSize := CNF.length_vars_le_mul_length hwidth
    have hstartSize :
        (start φ).vertices + (start φ).edges.length ≤ (11 * A + 18 * B) * φ.length := by
      simp only [start, Graph.vertices_composeSelectedEnumerated, Graph.vertices_ofCompactCNF,
        Graph.length_edges_composeSelectedEnumerated, Graph.length_edges_ofCompactCNF,
        Fintype.card_eq_nat_card]
      change (2 * ((guard φ).vars.length + (guard φ).length) + (guard φ).length * 3) * A +
        (guard φ).length * 3 * B * 6 ≤ (11 * A + 18 * B) * φ.length
      nlinarith [Nat.mul_le_mul_right A (show 2 * ((guard φ).vars.length + (guard φ).length) +
        (guard φ).length * 3 ≤ 11 * φ.length by omega), Nat.mul_le_mul_right B hlength]
    calc measure (f φ) ≤ (f φ).vertices + (f φ).edges.length := hle _
      _ ≤ factor ^ Nat.clog 2 budget * ((start φ).vertices + (start φ).edges.length) := hsize φ
      _ ≤ K * φ.length := by
        dsimp only [K]
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ hstartSize
      _ ≤ K * (φ.length + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

/-- At soundness `1 - 1 / 2 ^ 61`, SH and randomized SH respectively rule out deterministic
and bounded-error solvers for well-formed 128-label gap 2-CSP. The time bound is exponential
in any positive power below one of the edge count, with polynomial overhead in the encoding
length. The reduction uses a fixed amplification budget and has linear edge growth. -/
theorem gapTwoCSP_amplified_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime
      ((GapTwoCSP (Bool × (Fin 6 → Bool)) (1 - 1 / 2 ^ 61)).restrict {g | g.WellFormed})
      (Graph.encoding encConstraintTable) ErrorModel.deterministic (fun g => g.edges.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime
      ((GapTwoCSP (Bool × (Fin 6 → Bool)) (1 - 1 / 2 ^ 61)).restrict {g | g.WellFormed})
      (Graph.encoding encConstraintTable) ErrorModel.bounded (fun g => g.edges.length) p) :=
  gapTwoCSP_amplified_power_lower_bounds_of_measure hp hp' (fun _ => Nat.le_add_left _ _)

/-- At the amplified soundness, the same gap decision bound holds with the declared vertex
count as the exponent parameter. The encoding length still contributes a polynomial factor. -/
theorem gapTwoCSP_amplified_vertexCount_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime
      ((GapTwoCSP (Bool × (Fin 6 → Bool)) (1 - 1 / 2 ^ 61)).restrict {g | g.WellFormed})
      (Graph.encoding encConstraintTable) ErrorModel.deterministic Graph.vertices p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime
      ((GapTwoCSP (Bool × (Fin 6 → Bool)) (1 - 1 / 2 ^ 61)).restrict {g | g.WellFormed})
      (Graph.encoding encConstraintTable) ErrorModel.bounded Graph.vertices p) :=
  gapTwoCSP_amplified_power_lower_bounds_of_measure hp hp' (fun _ => Nat.le_add_right _ _)

/-- On well-formed 128-label graphs, a labelling retaining more than `1 - 1 / 2 ^ 61` of the
optimum cannot be found under SH in the deterministic edge-count time bound or under randomized
SH in the corresponding bounded-error time bound. -/
theorem maxTwoCSP_amplified_approximation_power_lower_bounds {ρ p : ℝ}
    (hρ : 1 - 1 / 2 ^ 61 < ρ) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬ApproximatesMaxTwoCSPOverInPowerExpTime
      (encProd encBool (encPi encBool) : (Bool × (Fin 6 → Bool)) ↪ List Bool) ρ 0 p) ∧
    (rSH → ¬ApproximatesMaxTwoCSPOverInPowerExpTime
      (encProd encBool (encPi encBool) : (Bool × (Fin 6 → Bool)) ↪ List Bool) ρ (1 / 3) p) := by
  have hs : (1 - 1 / 2 ^ 61 : ℝ) < 1 := by norm_num
  obtain ⟨hdet, hrand⟩ := gapTwoCSP_amplified_power_lower_bounds hp hp'
  exact ⟨fun hSH h => hdet hSH (h.solves_gap (E := ErrorModel.deterministic) hs hρ),
    fun hrSH h => hrand hrSH (h.solves_gap (E := ErrorModel.bounded) hs hρ)⟩

/-- The amplified approximation search bound also holds with the declared vertex count as the
exponent parameter. -/
theorem maxTwoCSP_amplified_vertexCount_approximation_power_lower_bounds {ρ p : ℝ}
    (hρ : 1 - 1 / 2 ^ 61 < ρ) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬ApproximatesMaxTwoCSPOverInPowerExpTime
      (encProd encBool (encPi encBool) : (Bool × (Fin 6 → Bool)) ↪ List Bool) ρ 0 p
      Graph.vertices) ∧
    (rSH → ¬ApproximatesMaxTwoCSPOverInPowerExpTime
      (encProd encBool (encPi encBool) : (Bool × (Fin 6 → Bool)) ↪ List Bool) ρ (1 / 3) p
      Graph.vertices) := by
  have hs : (1 - 1 / 2 ^ 61 : ℝ) < 1 := by norm_num
  obtain ⟨hdet, hrand⟩ := gapTwoCSP_amplified_vertexCount_power_lower_bounds hp hp'
  exact ⟨fun hSH h => hdet hSH (h.solves_gap (E := ErrorModel.deterministic) hs hρ),
    fun hrSH h => hrand hrSH (h.solves_gap (E := ErrorModel.bounded) hs hρ)⟩

end Cslib.Complexity
