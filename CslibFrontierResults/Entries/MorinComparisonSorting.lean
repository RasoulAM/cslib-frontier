/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.Query.Sort.ExpectedComparisons

register_result "morin-expected-comparison-sorting" where
  title := "Expected comparisons for sorting a uniform permutation"
  topic := "query complexity"
  sources := [{ paper := Morin2019ODS, theorem := "Theorem 11.6",
    locator := "Ch. 11, Java 0.1G p. 238 (PDF p. 250); pinned sorting.tex lines 480–517" }]
  theorems := [
    Cslib.Query.log_factorial_le_expected_comparisons,
    Cslib.Query.log_factorial_error_isBigO
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author Codex source check, 2027-01-01: \
    https://github.com/cslib-community/cslib-frontier/pull/25642#pullrequestreview-6584214788 \
    against patmorin/ods revision 9d22c44906dda2017b2ef0c762025bee644b58aa, \
    sorting.tex lines 410–419 and 480–517. Checked the comparison tree and reached query cost, \
    independent uniform input and tape, sorted position output, quantifiers, probability and \
    measurability assumptions, exact base-two bound and linear error. Not human review."
  scope := "Exact sorting of distinct opaque keys in the source comparison-tree model. \
    The input permutation sends ranks to original positions; its inverse supplies the ranks \
    seen only by the query oracle. Each tape gives one program for all orders. Correctness is \
    almost sure in the tape, and the reached comparison count is a.e. measurable under the \
    product law. The tape law is arbitrary and includes a one-point law for deterministic \
    sorters. The expectation may be infinite. The factorial estimate is stated separately. \
    Lean also allows the empty input. No bound for sorting with error, ties, or running time."
