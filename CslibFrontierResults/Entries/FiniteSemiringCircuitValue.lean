/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.FiniteSemiringCircuitValue

/-!
# Collected results: closed circuit value with local identities
-/

register_result "finite-semiring-circuit-value" where
  title := "P-completeness of closed circuit value with distinct local identities"
  topic := "structural complexity"
  original := true
  sources := [
    { paper := GanardiHuckeKoenigLohrey2016, theorem := "Lemma 4.5",
      locator := "arXiv:1602.04560v2, pp. 7–8; §2 p. 3, §3.2 pp. 4–5, §4 p. 6" }
  ]
  theorems := [Cslib.Complexity.FiniteSemiringCircuitValue.logSpaceComplete]
  review := .agentReviewed
  reviewNote := "Separate non-author Copilot agent pt-semiring-source-audit, 2026-12-31 \
    (not human review), checked https://arxiv.org/pdf/1602.04560v2#page=7 against the Lean \
    definitions. Deterministic logspace many-one reductions, no randomness; membership and \
    hardness concern the same closed circuit and supplied target."
  scope := "Fix a finite set with associative addition and both distributive laws. Some subset \
    closed under both operations must have distinct two-sided additive and multiplicative \
    identities. Unlike the semirings of Ganardi et al., Lemma 4.5, addition need not commute \
    and multiplication need not be associative. No absorption by zero is assumed. Given a \
    well-formed circuit in dependency order with binary wire numbers and no external inputs, \
    decide whether its designated output equals a supplied value. Constants and targets use \
    any fixed injective bit encoding. Sharing and unused gates are allowed. No conversion \
    from arbitrary graph encodings or full classification is claimed."
