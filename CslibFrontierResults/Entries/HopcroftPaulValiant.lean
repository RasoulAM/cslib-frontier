/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Space.HopcroftPaulValiant

/-!
# Collected results: Hopcroft–Paul–Valiant pebbling time-space simulation
-/

register_result "hopcroft-paul-valiant-dtime-dspace-pebbling" where
  title := "Hopcroft–Paul–Valiant: DTIME(t) ⊆ DSPACE(t / log₂ t) via black pebbling of descending \
    block-dependency DAGs"
  topic := "space complexity"
  sources := [
    { paper := HopcroftPaulValiant1977, theorem := "Lemma 1, Theorem 1, and Corollary 1",
      locator := "JACM 24(2), Lemma 1 printed p. 334 (PDF p. 3); Theorem 1 and Corollary 1 printed \
        p. 336 (PDF p. 5)" }
  ]
  theorems := [
    Cslib.Complexity.DTIME_subset_DSPACE_div_log_via_pebbling,
    Cslib.Complexity.computableInSpace_eval_descending_of_hopcroftPaulValiant,
    Cslib.Complexity.computableInSpace_eval_descending_of_hopcroftPaulValiant_div_log,
    Cslib.Complexity.hpvEvaluator_correct,
    Cslib.Complexity.hpvDriver_space_le_div_log
  ]
  corollaries := [
    Cslib.Complexity.blackPebblable_descending_hpvPebbleBudget
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    HopcroftPaulValiant1977 (JACM 24(2):332-337, Lemma 1 p. 334 / PDF p. 3, Theorem 1 and \
    Corollary 1 p. 336 / PDF p. 5): faithful match for DTIME_subset_DSPACE_div_log_via_pebbling \
    and supporting pebbling theorems with the n <= t n hypothesis and +1 log denominator disclosed \
    in scope. Secondary source Savitch1970 was not retrieved. Pinned source: \
    http://www.csd.uwo.ca/~moreno/CS433-CS9624/Resources/p332-hopcroft.pdf (Hopcroft-Paul-Valiant, \
    JACM 24(2):332-337, April 1977, 6 pp., SHA-256 95770102bfbd43fd). Uninspected historical \
    credit (Savitch1970) kept out of sources."
  scope := "Native deterministic multi-tape Turing machine simulation proving \
    DTIME enc t ⊆ DSPACE enc (fun n => t n / (Nat.log2 (t n) + 1)) for every function t with \
    ∀ n, n ≤ t n without assuming time-constructibility or Tree Evaluation machinery. Uses a \
    pure-integer black-pebbling budget hpvPebbleBudget on descending DAGs, Savitch's recursive \
    pebbling walk (Cslib.Reachability.Walk), and dyadic block width b = 2 ^ (2 * T.size / 3) with \
    horizon q = ⌈T / b⌉."
