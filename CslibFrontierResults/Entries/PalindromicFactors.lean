/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.List.Palindrome

/-!
# Distinct palindromic factors of a finite word
-/

register_result "distinct-palindromic-factors" where
  title := "A word of length n has at most n + 1 distinct palindromic factors"
  topic := "combinatorics on words"
  sources := [
    { paper := GlenJustinWidmerZamboni2009, theorem := "Proposition 2.1 (Droubay–Justin–Pirillo)",
      locator := "arXiv:0801.1656v3, §2, p. 4. Factor and palindrome conventions in §1.1, p. 3." }
  ]
  theorems := [Cslib.ForMathlib.List.card_palindromicFactors_le]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    GlenJustinWidmerZamboni2009 (arXiv:0801.1656v3, SHA-256 dd54d4b9, §1.1 p. 3 and §2 p. 4 \
    Proposition 2.1). Verified card_palindromicFactors_le, palindromicFactors, and List.factors; \
    all 6 points match and arbitrary-alphabet generalization is disclosed in scope."
  scope := "For every finite list over an alphabet with decidable equality, count each distinct \
    contiguous palindromic word once, including the empty word. The alphabet may be infinite."
