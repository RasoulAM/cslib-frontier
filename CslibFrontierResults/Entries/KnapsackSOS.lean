/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Knapsack

/-!
# Collected results: Grigoriev's knapsack sum-of-squares degree lower bound
-/

register_result "grigoriev-knapsack-sos" where
  title := "Grigoriev's knapsack sum-of-squares (static Positivstellensatz) degree lower bound, \
    with matching Lee–Prakash–de Wolf–Yuen upper bounds"
  topic := "proof complexity"
  sources := [
    { paper := Grigoriev2001Knapsack,
      theorem := "Theorem (i), Remark 0.8 (staircase lower bound), and p. 5 degree-2 refutations",
      locator := "HAL copy hal-03047197v1 (18 pp., printed page numbers; Computational Complexity \
        10(2), 2001, 139–154), Definition 0.5 (pp. 3–4), equation (0.7) (p. 4), degree-2 \
        identities, Theorem (i), and Remark 0.8 (p. 5), Section 1 mapping B and Lemmas 1.3–1.4 \
        (p. 7)" },
    { paper := LeePrakashDeWolfYuen2016,
      theorem := "Theorem 4.3 and Lemma 4.4 (matching degree-(2k + 4) knapsack upper bound)",
      locator := "LIPIcs vol. 50, CCC 2016, Section 4.1, pp. 17:17–17:18" }
  ]
  theorems := [
    Cslib.Logic.PL.SOS.not_refutableInDegree_subsetSumPoly_one,
    Cslib.Logic.PL.SOS.refutableInDegree_two_subsetSumPoly_one_of_lt_zero,
    Cslib.Logic.PL.SOS.refutableInDegree_two_subsetSumPoly_one_of_card_lt,
    Cslib.Logic.PL.SOS.refutableInDegree_subsetSumPoly_one_iff_of_lt_zero_or_card_lt,
    Cslib.Logic.PL.SOS.refutableInDegree_subsetSumPoly_one_iff_of_lt_succ
  ]
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified): Lean \
    statements and definitions in SumOfSquares/Knapsack.lean have no visible internal defects, and \
    co-cited LeePrakashDeWolfYuen2016 (LIPIcs vol. 50, CCC 2016, SHA-256 0c6a13b8, Section 4.1 \
    Theorem 4.3 and Lemma 4.4, pp. 17:17-17:18) verified cleanly, but primary source \
    Grigoriev2001Knapsack (HAL hal-03047197v1 Anubis anti-bot gated; Springer paywalled) could not \
    be retrieved."
  scope := "Equations-only static Positivstellensatz (PS_>, represented natively by \
    Cslib.Logic.PL.SOS = Cslib.Logic.PL.SOS.Psatz ∅) on the unit-weight 0/1 knapsack system \
    [Algebraic.subsetSumPoly (fun _ => 1) r] ++ Algebraic.boolAxioms ι F (equation (0.7), p. 4) \
    over any strictly ordered field F (generalizing ℝ; SOS.Refutation uses nonnegative scalar \
    weights C c * s ^ 2 with c ≥ 0, which agrees with unweighted squares over ℝ): \
    (1) Lower bound and exterior degree (Grigoriev 2001): \
    SOS.not_refutableInDegree_subsetSumPoly_one formalizes Theorem (i) and Remark 0.8's staircase \
    lower bound (p. 5) through the permutation-symmetric pseudo-expectation \
    SOS.knapsackPseudoExpectation (no refutation of degree at most min n (2 * k + 3) for \
    k < r < n - k); SOS.refutableInDegree_two_subsetSumPoly_one_of_lt_zero and \
    SOS.refutableInDegree_two_subsetSumPoly_one_of_card_lt formalize the explicit degree-2 \
    refutations for r < 0 and n < r (p. 5); and \
    SOS.refutableInDegree_subsetSumPoly_one_iff_of_lt_zero_or_card_lt formalizes p. 5's \
    exterior degree-2 statement for [Nonempty ι] (n ≥ 1), adding the explicit exclusion of \
    degree 1 via evaluation at x_i = r / n (without [Nonempty ι], n = 0 and r ≠ 0 admits a \
    degree-0 refutation). \
    (2) Matching interior upper bound and exact threshold (Lee, Prakash, de Wolf and Yuen, \
    CCC 2016, §4.1, Theorem 4.3 and Lemma 4.4, pp. 17:17–17:18): \
    SOS.refutableInDegree_subsetSumPoly_one_iff_of_lt_succ pairs Grigoriev's Theorem (i) with \
    their falling-factorial degree-(2k + 4) sum-of-squares construction (for k < r < k + 1), \
    extended to the upper half j > n - 1 - j by reflection (X_i ↦ 1 - X_i) and capped at n + 1 \
    by Nullstellensatz completeness, giving the exact interior threshold \
    min (2 * min j (n - 1 - j) + 4) (n + 1) for j < n and j < r < j + 1. \
    (3) Out of scope here: part (ii) of Grigoriev (2001) (dynamic Positivstellensatz calculus \
    PC_>); see the library-original entry knapsack-box-psatz for the 0/1 box-inequality \
    Positivstellensatz bounds."

register_result "knapsack-box-psatz" where
  title := "Exact 0/1 box-inequality Positivstellensatz degree thresholds for unit-weight knapsack"
  topic := "proof complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Logic.PL.SOS.Psatz.not_refutableInDegree_subsetSumPoly_one,
    Cslib.Logic.PL.SOS.Psatz.refutableInDegree_subsetSumPoly_one_iff_of_lt_zero_or_card_lt,
    Cslib.Logic.PL.SOS.Psatz.refutableInDegree_subsetSumPoly_one_iff_of_lt_succ
  ]
  scope := "Library-original static Positivstellensatz (Cslib.Logic.PL.SOS.Psatz) degree lower \
    bound and exact matching upper bounds on the unit-weight 0/1 knapsack system \
    insert (Algebraic.subsetSumPoly (fun _ => 1) r) (Psatz.booleanAxioms ι F) together with the \
    explicit 0/1 box inequalities Psatz.boxIneqs ι F (X_i ≥ 0, 1 - X_i ≥ 0) over any strictly \
    ordered field F and [Fintype ι], extending Grigoriev's (2001) pseudo-expectation using Boolean \
    idempotence and adapting Lee–Prakash–de Wolf–Yuen's (CCC 2016, \
    Theorem 4.3 / Lemma 4.4) falling-factorial construction with box factors directly in place of \
    squares: \
    (1) Psatz.not_refutableInDegree_subsetSumPoly_one rules out refutations of degree d ≤ k + 1 \
    whenever k < r < n - k. Psatz.knapsackPseudoExpectation uses Boolean idempotence to apply \
    Grigoriev's squares-only positivity, and forward differences when only the box factors \
    contribute to the degree. \
    (2) Psatz.refutableInDegree_subsetSumPoly_one_iff_of_lt_zero_or_card_lt gives the exact \
    exterior threshold 1 ≤ d for [Nonempty ι] (n ≥ 1) and r < 0 or n < r (without [Nonempty ι], \
    n = 0 and r ≠ 0 admits a degree-0 refutation). \
    (3) Psatz.refutableInDegree_subsetSumPoly_one_iff_of_lt_succ gives the exact interior \
    threshold min j (n - 1 - j) + 2 ≤ d for j < n and j < r < j + 1, halving the equations-only \
    threshold min (2 * min j (n - 1 - j) + 4) (n + 1) whenever 2 * min j (n - 1 - j) + 4 ≤ n + 1 \
    (when 2 * k + 4 > n + 1, equations-only SOS saturates at n + 1, e.g. both thresholds equal 2 \
    for n = 1, r = 1/2, and they are 4 vs. 6 for n = 5, j = 2). \
    Dynamic Positivstellensatz calculus (PC_>) is not formalized here."
