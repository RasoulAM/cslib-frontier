/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ScatteredSubword

/-!
# Collected results: scattered-subword closures of any language are star-free
-/

register_result "subword-closures-star-free" where
  title := "The downward and upward scattered-subword closures of every language are star-free, \
    hence regular"
  topic := "formal languages"
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Theorem 7.3",
      locator := "Section 7.2, p. 394" }
  ]
  theorems := [
    Cslib.Language.isStarFree_subwordDown,
    Cslib.Language.isStarFree_subwordUp
  ]
  corollaries := [Cslib.Language.IsStarFree.isRegular]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-25561-r2 at #25561 \
    head b2b9cf5361 against ChoffrutKarhumaki1997 (first edition, Vol. 1, Ch. 6; scan SHA-256 \
    10c9ada5…a83bab) from rendered page images, printed pp. 391, 393 and 394: PASS (#25561, \
    issuecomment-8279559803). The first check, claude-source-25561 at head f26367f70e \
    (issuecomment-8279511571), failed one scope clause, which b2b9cf5361 fixed. The entry and the \
    cited Lean files are byte-identical on main 78337ef5f4."
  scope := "Over a finite alphabet ([Finite α]), for every language L, subwordDown L = {w | ∃ z ∈ \
    L, w <+ z} (the source's SW(L)) and subwordUp L = {w | ∃ z ∈ L, z <+ w} (the source's SW₁(L)) \
    are star-free, where <+ is List.Sublist, the scattered-subword order ≼_d. This is stronger \
    than the printed rationality, which follows by IsStarFree.isRegular. The proof of SW₁(L) \
    follows the source (finitely many minimal elements, Higman); the proof for SW(L), left to the \
    reader in the source, takes the complement of an upward closure."
