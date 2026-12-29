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
import CslibFrontier.Computability.PCP.Encoded.GapTheorem

/-!
# Edge-count lower bounds for amplified gap 2-CSP

The compact 3-CNF graph and the alphabet reduction retain constant fractions of the source
gap. Since the source gap is already constant, a fixed budget in the arithmetic amplifier
suffices to reach the final gap and bounds the number of output edges by a constant times the
source clause count.

## Main results

* `Cslib.Complexity.gapTwoCSP_amplified_power_lower_bounds` gives edge-count lower bounds
  for well-formed 128-label constraint graphs under SH and randomized SH.
* `Cslib.Complexity.maxTwoCSP_amplified_approximation_power_lower_bounds` gives the corresponding
  approximation search bounds.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM
open ConstraintGraph.Amplification.Arithmetic

attribute [local instance] HadamardTester.instFinEnumBool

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
      (Graph.encoding encConstraintTable) ErrorModel.bounded (fun g => g.edges.length) p) := by
  let start (φ : CNF ℕ) := (Graph.ofCompactCNF φ).composeSelectedEnumerated
  let budget : ℕ := 2 ^ 29
  have hstart : ComputableInPolyTime start encCNF (Graph.encoding encConstraintTable) :=
    Graph.isPolyTime_composeSelectedEnumerated
      (Graph.isPolyTime_ofCompactCNF (ComputableInPolyTime.id' (encIn := encCNF)))
  obtain ⟨f, factor, hf, hsat, hgap, hwf, hsize⟩ :=
    Graph.exists_arithmeticAmplification_of_gap_budget hstart
      (fun φ => (Graph.wellFormed_ofCompactCNF φ).composeSelectedEnumerated)
      (budget := fun _ => budget) (ComputableInPolyTime.const _)
  let A := 3 * Nat.card (Fin 5 × HadamardTester.Rand (Fin 3 → Bool)) * 6
  have hstartSize (φ : CNF ℕ) : (start φ).edges.length = A * φ.length := by
    simp only [start, Graph.length_edges_composeSelectedEnumerated,
      Graph.length_edges_ofCompactCNF, Fintype.card_eq_nat_card, A]
    ring
  let K := factor ^ Nat.clog 2 budget * A
  refine gapThreeSAT_power_lower_bounds_of_polyTime_linear_reduction (K := K) hf ?_ ?_ ?_ hp hp'
  · intro φ hφ
    have hyes := yes_GapThreeSAT ▸ hφ
    exact ⟨mem_yes_GapTwoCSP.mpr ((hsat φ).mpr
      ((Graph.satisfiable_composeSelectedEnumerated_iff _).mpr
        ((Graph.satisfiable_ofCompactCNF_iff φ hyes.1).mpr hyes.2))), hwf φ⟩
  · intro φ hφ
    have hno := (mem_no_GapThreeSAT (by norm_num)).mp hφ
    have hcompact := Graph.le_unsatVal_ofCompactCNF φ ((CNF.le_unsatVal_iff φ).mp hno.2)
    have hcompose := (div_le_div_of_nonneg_right hcompact (by norm_num : (0 : ℝ) ≤ 840)).trans
      (Graph.le_unsatVal_composeSelectedEnumerated (Graph.ofCompactCNF φ))
    refine ⟨(mem_no_GapTwoCSP (by norm_num)).mpr ?_, hwf φ⟩
    have hamplified := hgap φ (calc
      gap ≤ (budget : ℝ) * ((1 - (1 - 1 / (3 * 2 ^ 77))) / 3 / 840) := by
        norm_num [gap, budget]
      _ ≤ (budget : ℝ) * ((start φ).toGraph id).unsatVal :=
        mul_le_mul_of_nonneg_left hcompose (Nat.cast_nonneg _))
    simpa only [gap, sub_sub_cancel] using hamplified
  · intro φ
    calc
      (f φ).edges.length ≤ factor ^ Nat.clog 2 budget * (start φ).edges.length := hsize φ
      _ = K * φ.length := by rw [hstartSize, ← Nat.mul_assoc]
      _ ≤ K * (φ.length + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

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

end Cslib.Complexity
