/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.Query.Select.SecondMin.LowerBound

/-!
# Optimal comparison selection of the second smallest key
-/

open Cslib.Query

register_result "second-smallest-knockout-tournament" where
  title := "Schreier's tournament finds the second smallest in at most n + ⌈log₂ n⌉ − 2 comparisons"
  topic := "comparison algorithms"
  sources := [
    { paper := Schreier1932, theorem := "Preliminary remark 2, equation (1)",
      locator := "Mathesis Polska 7, p. 156. Remark 3 on p. 157 interprets the tournament \
        as selecting weights." }
  ]
  theorems := [findSecondMin_correct, findSecondMin_upperBound]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Schreier \
    (1932) Mathesis Polska 7(9-10) pp. 154-160 (MBC PDF 15767.pdf, SHA-256 f5983e18, verified via \
    rendered page images), Preliminary remark 2 equation (1) on p. 156 (PDF p. 16) and Remark 3 on \
    p. 157 (PDF p. 17). Verified findSecondMin_correct and findSecondMin_upperBound match the n + \
    ceil(log_2 n) - 2 tournament upper bound under order duality and generalize cleanly to total \
    preorders with ties."
  scope := "Order-dual of the tournament for second place on distinct keys. The Lean algorithm \
    counts multiplicities and selects rank one for every decidable total preorder and n ≥ 2. \
    The comparison cap holds for every oracle."

register_result "second-smallest-exact-comparison-bound" where
  title := "The optimal worst-case second-smallest comparison count is n + ⌈log₂ n⌉ − 2"
  topic := "comparison algorithms"
  sources := [
    { paper := Kislitsyn1964, theorem := "Corollary (unnumbered)",
      locator := "End of §2, p. 562. The comparison model and order reversal are in §1, p. 557." }
  ]
  theorems := [IsSecondMinAlg.exists_le_countQueries, exists_countQueries_findSecondMin_eq]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Kislitsyn \
    (1964) Sibirskii Mat. Zhurnal 5(3) pp. 557-564 (Math-Net.Ru PDF, SHA-256 5632752a, verified \
    via rendered page images), Section 1 p. 557 and unnumbered Corollary at end of Section 2 p. \
    562. Verified both theorems match V_2(n) = n - 1 + floor(log_2(n - 1)) = n + ceil(log_2 n) - 2 \
    for n >= 2 under order duality and attainment by findSecondMin."
  scope := "For every fixed list of n ≥ 2 distinct keys and every correct deterministic comparison \
    program, some linear order on the alphabet forces the lower bound. The bound is attained by \
    the knockout tournament. Programs may ask self-comparisons and query keys outside their input."
