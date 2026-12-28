/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.ENPLinearSize

import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.Quantitative

/-! # Circuit lower bounds for `E ^ NP` from faster satisfiability algorithms -/

register_result "enp-not-in-size-linear" where
  title := "E^NP does not have linear-size circuits (Corollary C.1)"
  topic := "circuit complexity"
  sources := [
    { paper := OpenAI2026ETH, theorem := "Corollary C.1",
      locator := "Appendix C.1, p. 51 of the manuscript revised 25 October 2026 (`paper.pdf` of \
        openai/math, MD5 9f37ecb9…)" },
    { paper := Williams2010, theorem := "Theorem 6.1",
      locator := "author's full version dated May 4, 2010, printed pp. 20–21 (proof sketch); the \
        corollary applies it to the subexponential-time k-SAT algorithm of the manuscript" }
  ]
  theorems := [Cslib.Complexity.exists_mem_ENP_forall_not_mem_SIZE_linear]
  corollaries := [Cslib.Complexity.exists_mem_ENP_forall_exists_hard_length]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against OpenAI2026ETH \
    (25 Oct 2026 revision, MD5 9f37ecb9, SHA-256 5b1612dc2eeb, Appendix C.1 Corollary C.1 p. 51) \
    and Williams2010 (May 4, 2010 full version, SHA-256 7db9263a0852, Theorem 6.1 pp. 20-21). \
    Verified exists_mem_ENP_forall_not_mem_SIZE_linear and \
    exists_mem_ENP_forall_exists_hard_length: all 6 points match. Pinned source: \
    https://raw.githubusercontent.com/openai/math/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/\
    preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/paper.pdf \
    (SHA-256 5b1612dc2eebb2ca) and https://people.csail.mit.edu/rrw/improved-algs-lbs2.pdf \
    (Williams 2010 full version, May 4, 2010, SHA-256 7db9263a08521387)."
  scope := "One language L in E^NP (deterministic exponential time 2^O(n) with an NP oracle, \
    queries of exponential length allowed), fixed before the constant C, such that for every C \
    no family of fan-in-two De Morgan circuits (constants, NOT, AND, OR; size is the number of \
    gates) with at most C·n + C gates decides L at every input length n. Circuits are nonuniform. \
    The manuscript defines SIZE(O(n)) as nonuniform circuits with O(n) bounded-fan-in AND, OR \
    and NOT gates, which is the same class up to the constant. The statement has no hypotheses; \
    its proof uses CountingNativeEndpoint.decidableInSubexpTime_KSAT, proved in the library from \
    the Theorem 1.1 counting bound of Appendix D of the manuscript (which has not been peer \
    reviewed). \
    The proof decodes the multi-tape tableau directly (Williams sketches a single-tape \
    tableau)."


register_result "enp-circuit-size-sqrt-log" where
  title := "An E^NP language requires more than c n √log n gates infinitely often"
  topic := "circuit complexity"
  sources := [
    { paper := OpenAI2026ETH, theorem := "Corollary 1.4",
      locator := "p. 3, equation (1.2); proof in Appendix C.1, pp. 51–52, in the 25 October 2026 \
        revision (openai/math at 7ef5c0cc)" }
  ]
  theorems := [Cslib.Complexity.exists_mem_ENP_frequently_lt_circuitComplexity]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against OpenAI2026ETH \
    (25 Oct 2026 revision, openai/math commit 7ef5c0cc, MD5 9f37ecb9, SHA-256 5b1612dc2eeb, \
    Corollary 1.4 p. 3 eq. (1.2) and Appendix C.1 pp. 51-52). Verified \
    exists_mem_ENP_frequently_lt_circuitComplexity, ENP, and fullInterpretation (k := 2): all 6 \
    points match."
  scope := "One language in E^NP and one positive real constant c work at infinitely many lengths. \
    The size is the least number of noninput gates for the language slice in the full binary \
    Boolean basis, with unrestricted fan-out and free input wires. The logarithm is natural. \
    The proof uses the library's fixed-density counter, succinct multitape tableau, and fine \
    nondeterministic time hierarchy. The manuscript uses a local reduction and a unary hierarchy \
    language. Its faster counting algorithm has not been peer reviewed."
