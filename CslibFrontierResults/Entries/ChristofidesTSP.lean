/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.TSP.Christofides

/-!
# Collected results: Christofides' polynomial-time 3/2-approximation for metric TSP
-/

register_result "christofides-metric-tsp" where
  title := "Christofides' polynomial-time 3/2-approximation for metric TSP"
  topic := "approximation algorithms"
  sources := [
    { paper := WilliamsonShmoys2011,
      theorem := "Theorem 2.13",
      locator := "authors' electronic web edition (2011, SHA-256 f890311c), §2.4, \
        printed/PDF p. 46" }
  ]
  theorems := [
    Cslib.Complexity.TSP.christofidesTour_perm,
    Cslib.Complexity.TSP.two_mul_tourLength_christofidesTour_le_three_mul,
    Cslib.Complexity.TSP.two_mul_tourLength_christofidesTour_le_three_mul_of_mem,
    Cslib.Complexity.TSP.computableInPolyTime_christofidesTour
  ]
  corollaries := [
    Cslib.Algorithms.Lean.TSP.christofides_perm,
    Cslib.Algorithms.Lean.TSP.two_mul_cycleCost_christofides_le_three_mul
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Williamson and \
    Shmoys (2011) authors' electronic web edition book.pdf (SHA-256 f890311c), Section 2.4, \
    Theorem 2.13 (printed/PDF p. 46, proof pp. 46-47). Verified all four theorems and two \
    corollaries certify feasibility, the 3/2 approximation ratio, and native multi-tape \
    ComputableInPolyTime using Kruskal MST, Edmonds blossom matching, Euler circuit, and \
    shortcutting; scope accurately notes natural binary weights."
  scope := "Metric TSP on natural-valued distance matrices encoded by encDistMatrix (binary \
    entries) with binary tour output encList encNat; cities are 0, …, D.length - 1, missing or \
    ragged entries read 0, and diagonal entries need not be zero. Combines Kruskal's MST, \
    Edmonds' polynomial-time weighted blossom matching (edmondsMinPerfectMatchingOn / \
    edmondsMatchingOn; historical credit Edmonds 1965 / Korte–Vygen 2018 Ch. 11 kept in scope \
    only), Hierholzer's Euler circuit, and List.dedup last-visit shortcutting (historical credit \
    Christofides 1976 kept in scope only). Certifies tour feasibility, the exact 3/2 ratio \
    (2 * tourLength ≤ 3 * OPT), and native multi-tape Turing-machine polynomial running time. \
    Does not formalize real-valued edge weights or a 3/2 tightness family."
