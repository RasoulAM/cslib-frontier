/-
Copyright (c) 2027 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Words.LyndonWord

/-!
# Collected results: the Lyndon factorization of words
-/

register_result "lyndon-factorization" where
  title := "Lyndon factorization: every word factors uniquely as a nonincreasing product of \
    Lyndon words"
  topic := "combinatorics on words"
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Proposition 2.1",
      locator := "Section 2.2, p. 336 (Lyndon words defined p. 336, orderings ≺_l p. 334)" }
  ]
  theorems := [Cslib.Combinatorics.Words.existsUnique_isLyndonFactorization]
  corollaries := [
    Cslib.Combinatorics.Words.IsLyndonFactorization.unique,
    Cslib.Combinatorics.Words.isLyndon_iff_lt_of_append_eq,
    Cslib.Combinatorics.Words.IsLyndon.append,
    Cslib.Combinatorics.Words.isLyndon_singleton
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source checks by claude-source-25586 at #25586 \
    head 2de03c17b9 and claude-source-25586-r2 at head 228e372aac against ChoffrutKarhumaki1997 \
    (first edition, Vol. 1, Ch. 6; scan SHA-256 10c9ada5…a83bab) from rendered page images: PASS \
    (#25586, issuecomment-8280910987 and issuecomment-8281366935; printed pp. 334–336). The entry \
    and the cited Lean files are byte-identical on main 78337ef5f4."
  scope := "Proposition 2.1 (p. 336): each u ∈ Σ⁺ has a unique factorization u = l₁ ⋯ lₙ with \
    lⱼ Lyndon and lₙ ≼_l ⋯ ≼_l l₁. Lean: for every w : List α over any linearly ordered \
    alphabet α, ∃! ls, IsLyndonFactorization w ls, where the structure asks that every factor \
    is Lyndon, ls.SortedGE (nonincreasing, non-strict, equivalent to the source's chain by \
    transitivity) and ls.flatten = w. Generalizations: the alphabet need not be finite, and \
    w = [] is allowed (its unique factorization is the empty list); for w ≠ [] the list is \
    nonempty since Lyndon words are. IsLyndon w follows the definition of p. 336: w is \
    primitive (IsPrimitive, hence nonempty) and w ≤ v for every conjugate v (List.IsRotated). \
    IsPrimitive is stated via rotations (w equals none of its nontrivial rotations), which is \
    equivalent to condition (2) of p. 335 by isPrimitive_iff_forall_wordPow. \
    The order is core Lean's lexicographic < on List α, which is ≺_l of p. 334 (proper prefix, \
    or smaller letter after the maximal common prefix); ≤ is Mathlib's linear order on List α, \
    i.e. ≼_l. The source gives no proof (it cites Lothaire); the proof here is original: \
    existence by merging a new first letter with the leading factors while it is smaller \
    (IsLyndon.append: l < m Lyndon implies lm Lyndon), uniqueness by showing that the first \
    factor is the longest Lyndon prefix. The corollary isLyndon_iff_lt_of_append_eq (a word is \
    Lyndon iff it is nonempty and strictly below each nonempty proper suffix) is the standard \
    characterization; it is not stated in the chapter."
