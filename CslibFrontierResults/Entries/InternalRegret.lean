/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.OnlineLearning.ConstantSum
import CslibFrontier.MachineLearning.OnlineLearning.SwapReduction

/-!
# Collected results: modification-rule regret, black-box swap reduction, and constant-sum games
-/

register_result "blum-mansour-constant-sum-average-loss" where
  title := "Average loss of an external-regret learner in a two-player constant-sum game"
  topic := "online learning"
  sources := [
    { paper := BlumMansour2007AGT,
      theorem := "Theorem 4.9",
      locator := "Chapter 4, §4.4.2, p. 89" }
  ]
  theorems := [
    Cslib.MachineLearning.OnlineLearning.Experts.average_loss_le_of_isMinimaxValue,
    Cslib.MachineLearning.OnlineLearning.Experts.constantSum_col_average_loss_le
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    BlumMansour2007AGT Theorem 4.9 (Chapter 4, Section 4.4.2, p. 89): both row-player and \
    column-player average-loss bounds match the source verbatim. Pinned source: \
    Nisan-Roughgarden-Tardos-Vazirani, Algorithmic Game Theory (CUP 2007), \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "In any finite two-player constant-sum game s₁ + s₂ = c where s₁ has minimax value v₁ \
    (Cslib.Probability.IsMinimaxValue s₁ v₁, so player 2's transposed loss matrix swap s₂ has \
    minimax value v₂ = c - v₁), if player 1 (resp. player 2) plays for T > 0 rounds with external \
    regret at most R against its realized expected stage losses, its average expected loss against \
    any sequence of mixed opponent strategies is at most v₁ + R / T (resp. (c - v₁) + R / T)."

register_result "blum-mansour-swap-le-card-mul-internal" where
  title := "Swap regret is at most N times internal regret"
  topic := "online learning"
  sources := [
    { paper := BlumMansour2007AGT,
      theorem := "Exercise 4.1",
      locator := "Chapter 4, Exercises, p. 101" }
  ]
  theorems := [
    Cslib.MachineLearning.OnlineLearning.Experts.modRegret_univ_le_card_mul_internalRules
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    BlumMansour2007AGT Exercise 4.1 (Chapter 4, Exercises, p. 101, with Section 4.2 p. 82): \
    modRegret_univ_le_card_mul_internalRules matches the swap-to-internal regret inequality \
    verbatim. Pinned source: Nisan-Roughgarden-Tardos-Vazirani, Algorithmic Game Theory (CUP \
    2007), https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "For every finite action type ι of cardinality N, arbitrary round weights \
    p : ℕ → ι → ℝ, arbitrary real loss sequences ℓ : ℕ → ι → ℝ, and every horizon T : ℕ, \
    modRegret Set.univ p ℓ T ≤ N * modRegret (internalRules ι) p ℓ T."

register_result "blum-mansour-unbounded-swap-to-external-ratio" where
  title := "Unbounded ratio between swap regret and external regret for N = 3"
  topic := "online learning"
  sources := [
    { paper := BlumMansour2007AGT,
      theorem := "Exercise 4.2",
      locator := "Chapter 4, Exercises, p. 101" }
  ]
  theorems := [
    Cslib.MachineLearning.OnlineLearning.Experts.exists_modRegret_const_zero_and_univ_eq,
    Cslib.MachineLearning.OnlineLearning.Experts.exists_unbounded_modRegret_univ_div_const
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    BlumMansour2007AGT Exercise 4.2 (Chapter 4, Exercises, p. 101): both Fin 3 separation theorems \
    faithfully formalize the unbounded swap-to-external regret ratio. Pinned source: \
    Nisan-Roughgarden-Tardos-Vazirani, Algorithmic Game Theory (CUP 2007), \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "On Fin 3 (N = 3) with deterministic {0, 1} play and {0, 1} loss sequences: over \
    T = 6 m rounds, external regret is 0 while swap regret equals 3 m for arbitrary m : ℕ; over \
    T = 6 m + 1 rounds, external regret is strictly positive (= 1) while swap regret / external \
    regret exceeds any prescribed real bound M."

register_result "blum-mansour-dominated-action-weight-bounds" where
  title := "Multiplicative-update weight decay on ε-dominated actions versus low external regret"
  topic := "online learning"
  sources := [
    { paper := BlumMansour2007AGT,
      theorem := "Exercise 4.8",
      locator := "Chapter 4, Exercises, p. 101 (with §4.4.4, pp. 91–92)" }
  ]
  theorems := [
    Cslib.MachineLearning.OnlineLearning.Experts.sum_prob_hedgeFactor_le_of_dominated,
    Cslib.MachineLearning.OnlineLearning.Experts.sum_prob_mwFactor_le_of_dominated,
    Cslib.MachineLearning.OnlineLearning.Experts.exists_nonpos_external_regret_dominated_weight
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    BlumMansour2007AGT Exercise 4.8 (p. 101) and Section 4.4.4 (pp. 91-92): all three theorems \
    faithfully formalize the dominated-action weight upper bounds for Hedge and Polynomial Weights \
    and the Fin 3 external-regret counterexample. Pinned source: \
    Nisan-Roughgarden-Tardos-Vazirani, Algorithmic Game Theory (CUP 2007), \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "Under hedgeFactor η (covering [0, 1] Randomized Weighted Majority via \
    η = -log(1 - η')), total cumulative weight over any horizon T on an action ε-dominated by a \
    mixed strategy is at most 1 / (1 - exp(-η ε)). Under Polynomial Weights mwFactor η \
    (coinciding with {0, 1}-RWM), total cumulative weight over T rounds on an action \
    pure-ε-dominated by k (with 0 ≤ ℓ s k) is at most 1 / (η ε). Conversely, on Fin 3 over 2 m \
    rounds with ε ∈ [0, 1 / 2], deterministic play can achieve nonpositive external regret while \
    placing cumulative weight m (time-average 1 / 2) on an ε-dominated action."

register_result "blum-mansour-blackbox-swap-reduction" where
  title := "Blum-Mansour black-box reduction from external regret to swap regret"
  topic := "online learning"
  sources := [
    { paper := BlumMansour2007, theorem := "Theorem 5",
      locator := "Section 3, pp. 1312-1313" },
    { paper := BlumMansour2007AGT, theorem := "Theorem 4.15, Corollary 4.16, and Exercise 4.6",
      locator := "Chapter 4, Section 4.5, pp. 92-94, and Exercises, p. 101" },
    { paper := Roughgarden2013CS364A, theorem := "Theorem 2.1",
      locator := "Lecture 18, Section 2, pp. 3-5" }
  ]
  theorems := [
    Cslib.MachineLearning.OnlineLearning.Experts.isOnlineAlgorithm_swapMasterProb,
    Cslib.MachineLearning.OnlineLearning.Experts.swapMasterProb_swap_regret_le_sum,
    Cslib.MachineLearning.OnlineLearning.Experts.swapMasterProb_swap_regret_le_card_mul,
    Cslib.MachineLearning.OnlineLearning.Experts.swapMasterMW_swap_regret_le,
    Cslib.MachineLearning.OnlineLearning.Experts.swapMasterMW_swap_regret_le_sqrt
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    BlumMansour2007 Theorem 5 (pp. 1312-1313), BlumMansour2007AGT Theorem 4.15 / Corollary 4.16 / \
    Exercise 4.6 (pp. 92-94, 101), and Roughgarden2013CS364A Lecture 18 Theorem 2.1 (pp. 3-5): all \
    five theorems faithfully formalize the black-box external-to-swap reduction and Polynomial \
    Weights instantiation. Pinned source: Blum & Mansour (JMLR 8:1307-1324, 2007), \
    https://www.jmlr.org/papers/volume8/blum07a/blum07a.pdf (SHA-256 d9facafceea22e58); \
    Nisan-Roughgarden-Tardos-Vazirani, Algorithmic Game Theory (CUP 2007), \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9); Roughgarden CS364A Lecture 18 (Fall 2013), \
    https://theory.stanford.edu/~tim/f13/l/l18.pdf (SHA-256 eb61aef7b3fce5a6)."
  scope := "Full-information experts setting on a nonempty finite action type ι of cardinality N \
    with [0, 1]-valued losses (matching BlumMansour2007 Theorem 5, BlumMansour2007AGT Section 4.5 \
    Theorem 4.15, and Roughgarden2013CS364A Lecture 18 Theorem 2.1). Constructs the black-box \
    master learner swapMasterProb A for any family of causal online algorithms \
    (IsOnlineAlgorithm) via well-founded recursion and Matrix.stationaryVec, proves causality and \
    [0, 1] scaled-loss preservation (isOnlineAlgorithm_swapMasterProb), bounds swap regret by \
    ∑ j, R j (swapMasterProb_swap_regret_le_sum) and N * R \
    (swapMasterProb_swap_regret_le_card_mul), and instantiates with Polynomial Weights for \
    η T + N ln N / η (swapMasterMW_swap_regret_le) and the all-horizon 2 √(T N ln N) bound for \
    every T : ℕ and N ≥ 1 (swapMasterMW_swap_regret_le_sqrt, BlumMansour2007AGT Corollary 4.16 \
    and Exercise 4.6). For the direct coupled Hedge instantiation on [-1, 1] losses \
    (BlumMansour2007 Corollary 7), see blum-mansour-swap-regret in \
    CslibFrontierResults/Entries.lean (SwapRegret.lean); the algebraic fixed-point summation \
    helper swap_regret_le_sum_regret is intentionally excluded from headline theorems. Stationary \
    vectors are chosen classically; no running time is charged."
