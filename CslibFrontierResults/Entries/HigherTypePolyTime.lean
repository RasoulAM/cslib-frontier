/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.HigherType.FunctionOracleMachine
import CslibFrontier.Computability.Complexity.HigherType.Type2PolyTime

/-! # Higher-type polynomial-time computability and function-oracle machines -/

open Cslib.Complexity.HigherType in
register_result "kapron-cook-function-oracle-machine-cost" where
  title := "Deterministic function-oracle machine cost bounds and subroutine multi-tape Turing \
    cost upper bound"
  topic := "computability"
  original := true
  sources := []
  theorems := [
    FunctionOracleMachine.computesInCost_iff_run_at_bound,
    FunctionOracleMachine.ComputesInCost.dynamic_bound,
    FunctionOracleMachine.ComputesInCost.exists_turingTime_secondOrderPoly
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    KawamuraCook2012 (https://arxiv.org/pdf/1305.0453, arXiv:1305.0453v1, May 2, 2013, 22 pp., \
    SHA-256 137715955ab6c712, Sections 3.1-3.2, Definitions 3.1-3.2 and eq. (7), pp. 7-9; \
    KapronCook1996 SIAM J. Comput. 25(1):117-132 paywalled and not retrieved): reclassified as \
    original := true with sources := [] because FunctionOracleMachine is a custom 3-subroutine \
    macro-step model with hand-defined RunState.cost / summed turingTotalCost unbridged to native \
    oracle Turing machines, and none of the three registered theorems is stated in \
    KawamuraCook2012. All three Lean theorems are sound and non-vacuous."
  scope := "Independent formulation (original := true) of library-internal properties for the \
    custom 3-subroutine macro-step FunctionOracleMachine model querying total oracles \
    f : ℕ → ℕ (whose initialization, transition, and resumption maps are certified \
    ComputableInPolyTime Turing.MultiTapeTM subroutines) with hand-defined operational cost \
    RunState.cost and summed macro-step cost turingTotalCost bounded by a second-order \
    polynomial P(|f|, |x|). Proves equivalence with clocked execution at fuel P(|f|, |x|), \
    dynamic first-order polynomial cost bounds in the maximum oracle answer length seen so far, \
    and a second-order polynomial upper bound on turingTotalCost. None of these three theorems is \
    stated in KawamuraCook2012; background model credit: KawamuraCook2012 (arXiv:1305.0453v1, \
    Sections 3.1-3.2, Definitions 3.1-3.2 and eq. (7), pp. 7-9, which uses standard oracle Turing \
    machines on regular string functions Reg) and KapronCook1996 (SIAM J. Comput. 25(1):117-132, \
    paywalled and not directly inspected). A single compiled canonical oracle Turing machine and \
    two-way equivalence with arbitrary multi-tape oracle Turing machines remain open."

register_result "kapron-cook-type2-polytime-closure" where
  title := "Type-2 polynomial-time computability closure, first-order equivalence, and iteration \
    lower bound"
  topic := "computability"
  original := true
  sources := []
  theorems := [
    Cslib.Complexity.HigherType.Type2PolyTime.comp,
    Cslib.Complexity.HigherType.Type2PolyTime.compOracle,
    Cslib.Complexity.HigherType.type2PolyTime_constOracle_iff_computableInPolyTime,
    Cslib.Complexity.HigherType.Type2PolyTime.collapse_boolOracle,
    Cslib.Complexity.HigherType.not_type2PolyTime_iterOracle
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    KawamuraCook2012 (https://arxiv.org/pdf/1305.0453, arXiv:1305.0453v1, May 2, 2013, 22 pp., \
    SHA-256 137715955ab6c712, Sections 3.1-3.2, Definitions 3.1-3.3, Remark after Def. 3.2, \
    Lemma 3.4(1), and eq. (7), pp. 7-9; KapronCook1996 paywalled and not retrieved): reclassified \
    as original := true with sources := [] because Type2PolyTime is defined over the custom \
    unbridged 3-subroutine FunctionOracleMachine + RunState.cost model rather than native oracle \
    Turing machines, and KawamuraCook2012 restricts to Reg and does not state comp, \
    type2PolyTime_constOracle_iff_computableInPolyTime, or not_type2PolyTime_iterOracle. All five \
    Lean theorems are sound and non-vacuous."
  scope := "Independent formulation (original := true) over Type2PolyTime defined via the custom \
    3-subroutine FunctionOracleMachine + RunState.cost model (with no proved two-way equivalence \
    to native multi-tape oracle Turing machines, so collapse_boolOracle and \
    not_type2PolyTime_iterOracle apply to FunctionOracleMachine rather than arbitrary oracle \
    TMs). Establishes closure of Type2PolyTime functionals (ℕ → ℕ) → ℕ → ℕ under first-order \
    composition, pairing, and type-2 oracle substitution (f, x) ↦ Φ (Ψ f) x; exact equivalence \
    with Turing.MultiTapeTM.ComputableInPolyTime on oracle-independent functions; collapse to \
    uniform ordinary polynomial bounds on length-bounded and Boolean oracles; and non-membership \
    of unbounded oracle iteration iterOracle f x = f^[x.size] x. Background credit: \
    KawamuraCook2012 (arXiv:1305.0453v1, Sections 3.1-3.2, Definitions 3.1-3.3, Remark after \
    Def. 3.2 on length-1 oracles, Lemma 3.4(1) on Reg, and eq. (7), pp. 7-9) and KapronCook1996 \
    (SIAM J. Comput. 25(1):117-132, paywalled and not directly inspected; the Mehlhorn-Kapron-\
    Cook BFF characterization and native oracle-TM equivalence remain open)."
