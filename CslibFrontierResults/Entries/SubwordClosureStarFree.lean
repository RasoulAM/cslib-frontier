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
  scope := "Over a finite alphabet ([Finite α]), for every language L, subwordDown L = {w | ∃ z ∈ \
    L, w <+ z} (the source's SW(L)) and subwordUp L = {w | ∃ z ∈ L, z <+ w} (the source's SW₁(L)) \
    are star-free, where <+ is List.Sublist, the scattered-subword order ≼_d. This is stronger \
    than the printed rationality, which follows by IsStarFree.isRegular. The proof of SW₁(L) \
    follows the source (finitely many minimal elements, Higman); the proof for SW(L), left to the \
    reader in the source, takes the complement of an upward closure."
