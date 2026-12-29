/-
Copyright (c) 2026 Clayton K. Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clayton K. Anderson
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.SecondOrder.Horn.NegationBounded.CliqueLowerBound

/-! # Negation-bounded SO∃-Horn lower bound for k-Clique -/

register_result "negation-bounded-so-horn-clique" where
  title := "Uniform negation-bounded SO∃-Horn lower bound for k-Clique"
  topic := "descriptive complexity"
  sources := [
    { paper := Anderson2026, theorem := "Theorem 1", locator := "Section 3.2" }
  ]
  theorems := [
    Cslib.Logic.ESO.Horn.NegationBounded.boundedTargetStmt_negBudget
  ]
  corollaries := [
    Cslib.Logic.ESO.Horn.NegationBounded.boundedTargetStmt_of_le_negBudget,
    Cslib.Logic.ESO.Horn.NegationBounded.boundedTargetStmt_of_eventually_le_negBudget
  ]
  review := .recorded
  scope := "Unconditional uniform impossibility of deciding k-Clique on canonical ordered finite \
    graphs Fin v (2 ≤ v) by any quantifier-free existential second-order Horn sentence pair \
    (Φ_step, Φ_final) over GraphStageLang whose clause guards are positive in both graph edges \
    (adj) and prior stage bits (prevBit) (as in Anderson2026, §2.2), within any stratified \
    global-negation budget b(v) ≤ 2 ⌊log₂ v⌋ - 14 ⌊log₂ ⌊log₂ v⌋⌋ (with universal constant C = 14 \
    independent of relation count, arities, clause count, body lengths, and clause variable \
    widths). Combines tripartite two-affine-selector block-halving stage elimination (adapting \
    Thompson2026, Section 2.2, Lemma 6) with direct sunflower-plucking LFP approximation."
