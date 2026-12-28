/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.SanthanamWilliams

/-! # `P` has no P-uniform circuits of fixed polynomial size -/

register_result "p-not-in-p-uniform-size-nk" where
  title := "For every k, some language in P has no P-uniform circuits of size O(n^k)"
  topic := "circuit complexity"
  sources := [
    { paper := SanthanamWilliams2013, theorem := "Theorem 1.1",
      locator := "CCC 2013 author PDF (WeakUniformityCCC.pdf), Theorem 1.1 p. 2, Section I-A pp. \
        3-4, Section II p. 4" }
  ]
  theorems := [Cslib.Circuits.Boolean.exists_mem_P_notMem_PUniformSIZE]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    SanthanamWilliams2013 CCC 2013 author PDF \
    (https://people.csail.mit.edu/rrw/WeakUniformityCCC.pdf, 10 pp., SHA-256 54bc7915b2a2, Theorem \
    1.1 p. 2, Section I-A pp. 3-4, Section II p. 4). Verified exists_mem_P_notMem_PUniformSIZE, \
    PUniform, and PUniformSIZE: all 6 points match (journal version was not separately retrieved)."
  scope := "P-uniform means that the code of the circuit for input length n is computable in \
    polynomial time from n in unary, over the fan-in-two De Morgan basis, and the size is the \
    number of gates. For every k the language is in P and, for every constant c, no P-uniform \
    family with at most c (n+1)^k gates decides it at all large lengths. The paper states the \
    uniformity through the direct connection language, which is equivalent for polynomial-size \
    circuits. The proof is a diagonal argument arranged for this library, not the paper's time \
    hierarchy with advice."
