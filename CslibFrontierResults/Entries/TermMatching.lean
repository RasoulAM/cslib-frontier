/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.TermMatching

/-!
# Collected results on one-sided matching of shared terms
-/

register_result "term-dag-matching" where
  title := "Term DAG matching is in logspace-uniform NC² and in L on simple DAGs"
  topic := "structural complexity"
  sources := [
    { paper := DworkKanellakisMitchell1984,
      theorem := "Lemmas 1 and 2, Theorem 3 and its corollary on simple DAGs",
      locator := "Definitions in §§2.1–2.3, printed pp. 37–40 (PDF pp. 3–6). \
        Matching in §5, printed pp. 46–49 (PDF pp. 12–15)" }
  ]
  theorems := [
    Cslib.Complexity.TermMatching.nonmatching_mem_NL,
    Cslib.Complexity.TermMatching.simpleNonmatching_mem_L,
    Cslib.Complexity.TermMatching.simpleMatching_mem_L,
    Cslib.Complexity.TermMatching.matching_mem_logspaceUniformNC_two
  ]
  corollaries := [
    Cslib.Complexity.TermMatching.matching_mem_NL,
    Cslib.TermRewriting.TermGraph.Valid.matches_iff_homogeneous,
    Cslib.TermRewriting.TermGraph.WellFormed.aligned_iff,
    Cslib.TermRewriting.TermGraph.Valid.matches_iff,
    Cslib.TermRewriting.TermGraph.Valid.matches_iff_finite_support
  ]
  scope := "Finite first-order matching by substitution on the pattern alone. A word \
    encodes a pair of vertices and a table with unary indices. A function symbol is \
    a binary name paired with its arity. Both answers reject malformed words, invalid \
    DAGs and out-of-range vertices. In the simple case only leaves can be shared, \
    counting parallel arcs separately."
  review := .recorded
  reviewNote := "Kept .recorded after the #23185 pass (commit f8f729208858; not human review): the \
    cited published JLP 1(1):35-50 (1984) theorem number ('Theorem 3') and printed pages (pp. \
    46-49) in sources could not be directly verified because Elsevier ScienceDirect returned HTTP \
    403. In the authors' open technical report MIT/LCS/TM-257 (March 1984 DTIC scan \
    https://archive.org/download/DTIC_ADA139939/DTIC_ADA139939.pdf, SHA-256 ce17f4200fc412cc), \
    Section 5 matches the Lean statements mathematically (Lemmas 1-2 p. 11, matching theorem and \
    simple-DAG corollary pp. 12-13) but numbers matching as Theorem 4 (with Theorem 3 on p. 10 \
    covering CONG). Lean statements have zero internal defects. Model/conventions notes: DKM use \
    RAM conventions and assume a ground target in §5; the Lean decision languages use binary \
    multitape machines, keep target variables rigid, and use ordered pairs for Lemma 2. The simple \
    case uses undirected connectivity, and the fan-in-two circuit bound is in the word length and \
    does not measure PRAM time."
