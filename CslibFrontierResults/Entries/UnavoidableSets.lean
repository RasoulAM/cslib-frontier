/-
Copyright (c) 2027 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Words.Unavoidable

/-!
# Collected results: unavoidable sets of words and their simplification
-/

register_result "unavoidable-sets-simplification" where
  title := "A finite set of words is unavoidable iff it simplifies (left-simplifies, \
    right-simplifies) to {1}"
  topic := "combinatorics on words"
  original := true
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Proposition 7.2 (finite X, nonempty alphabet)",
      locator := "Section 7.4, p. 397; simplification defined on p. 396, unavoidable sets on \
        p. 395" }
  ]
  theorems := [
    Cslib.Combinatorics.Words.isUnavoidableSet_tfae
  ]
  review := .externalAgentReviewed
  reviewNote := "Agent source checks (0 human reviews) against ChoffrutKarhumaki1997 (Handbook \
    Vol. 1, Ch. 6, printed pp. 390, 395–397). Outside-authoring-fleet: codex-edemaine-source-25743 \
    SOURCE FAIL at #25743 head bb2b9e752b on credit only, 6-point review \
    (https://github.com/cslib-community/cslib-frontier/pull/25743#pullrequestreview-6586644065, \
    read from a page-numbered transcription of the chapter, not the SHA-pinned scan), then SOURCE \
    PASS at head 4249a39b48 \
    (https://github.com/cslib-community/cslib-frontier/pull/25743#pullrequestreview-6586744317, \
    also checking Rosaz1995 Proposition 5.9 and Theorem 5.10, pp. 353–355). Within-fleet \
    separate-context checks from the scan (SHA-256 10c9ada5…a83bab): claude-source-25743 SOURCE \
    FAIL at head ad95bfde20 on wording \
    (https://github.com/cslib-community/cslib-frontier/pull/25743#issuecomment-8289048107) and \
    claude-source-25743-r2 SOURCE PASS at head 4dd30fbbfa \
    (https://github.com/cslib-community/cslib-frontier/pull/25743#issuecomment-8289188922). The \
    Unavoidable.lean module and this entry on main 97446a6716 are byte-identical to the reviewed \
    head 4249a39b48; the follow-up that set this tier changes only the private proof of \
    RightSimpStep.ne and registry metadata, so the cited Lean statements are unchanged."
  scope := "Restricted to the source's setting: X finite (implicit, pp. 390, 396–397) and a \
    nonempty alphabet (the usual convention). Both restrictions are needed for the statement \
    read literally for every subset X: each simplification step removes or shortens one word, \
    so an infinite set never reaches {1}, while Set.univ is unavoidable; over the empty \
    alphabet ∅ is unavoidable and admits no step. Private examples in the module check both \
    boundaries. The source gives no proof and cites Rosaz [Ros2] and Duval. The Lean proof \
    follows Rosaz's argument [Rosaz1995, Proposition 5.9, pp. 353–354, and Theorem 5.10, \
    pp. 354–355]: let X be unavoidable with X ≠ {1}. If 1 ∈ X, delete another word of X, \
    which has 1 as a proper factor. If 1 ∉ X, take a longest word u avoiding X (it exists \
    since 1 avoids X and X is unavoidable); for each letter b the word ub has a suffix \
    u_b b ∈ X; for a letter a with u_a longest, replacing u_a a by u_a is a simplification. \
    Induction on the total length of X then reaches {1}. Rosaz states this for \
    a finite alphabet. original := true only because the registered statement extends it to an \
    arbitrary nonempty alphabet (the maximum over letters exists since every u_b is a suffix \
    of u); it makes no claim that the argument is new. Unavoidability \
    is the finite-word definition of p. 395 (some k such that every word of length k has a \
    factor in X); the equivalences with avoiding all one-way or two-way infinite words stated \
    on p. 396 are not formalized."

register_result "unavoidable-sets-simple-set-unavoidable-case" where
  title := "For an unavoidable set X, every simplification chain from X ending in a left-simple \
    or right-simple set ends in {1}: the unavoidable case of X̄ = X̄^{rl} = X̄^{lr}"
  topic := "combinatorics on words"
  original := true
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Proposition 7.3 (unavoidable case only)",
      locator := "Section 7.4, p. 397" }
  ]
  theorems := [
    Cslib.Combinatorics.Words.IsUnavoidableSet.eq_singleton_nil_of_reflTransGen
  ]
  review := .externalAgentReviewed
  reviewNote := "Agent source checks (0 human reviews) against ChoffrutKarhumaki1997 (Handbook \
    Vol. 1, Ch. 6, printed p. 397). Outside-authoring-fleet: codex-edemaine-source-25743 SOURCE \
    PASS at #25743 head bb2b9e752b, 6-point review \
    (https://github.com/cslib-community/cslib-frontier/pull/25743#pullrequestreview-6586644065, \
    read from a page-numbered transcription of the chapter, not the SHA-pinned scan), confirmed at \
    heads bb998e359c and 4249a39b48 \
    (https://github.com/cslib-community/cslib-frontier/pull/25743#pullrequestreview-6586744317). \
    Within-fleet separate-context checks from the scan (SHA-256 10c9ada5…a83bab): \
    claude-source-25743 SOURCE PASS at head ad95bfde20 \
    (https://github.com/cslib-community/cslib-frontier/pull/25743#issuecomment-8289048107) and \
    claude-source-25743-r2 SOURCE PASS at head 4dd30fbbfa \
    (https://github.com/cslib-community/cslib-frontier/pull/25743#issuecomment-8289188922). The \
    title was later reworded (chore/handbook-ck-tier-4) from 'every maximal simplification chain \
    ends in {1}' to the checked docstring and scope wording; the checked statement \
    IsUnavoidableSet.eq_singleton_nil_of_reflTransGen is unchanged. The Unavoidable.lean module \
    and this entry on main 97446a6716 are byte-identical to the reviewed head 4249a39b48; the \
    follow-up that set this tier changes only the private proof of RightSimpStep.ne and registry \
    metadata, so the cited Lean statements are unchanged."
  scope := "Partial. Proposition 7.3 asserts for every X a unique simple set equivalent to X \
    (avoiding the same infinite words), reached by every maximal chain of simplifications, of \
    right- then left-simplifications, and of left- then right-simplifications. Only the case \
    of an unavoidable X (over a nonempty alphabet) is proved: every simplification chain from \
    X ending in a left-simple or right-simple set ends in {1}. Each simplification step changes \
    the set, so left-simple means that no left-simplification step applies. The avoidable \
    case (confluence up to equivalence on infinite words, due to Rosaz) is not covered."

register_result "insertion-order-wqo-unavoidable-direction" where
  title := "If the insertion order ≺_X is a well-quasi-order, then X − {1} is unavoidable \
    (one direction of Proposition 7.1, strengthened)"
  topic := "combinatorics on words"
  original := true
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Proposition 7.1 (one direction, strengthened)",
      locator := "Section 7.4, p. 396" }
  ]
  theorems := [
    Cslib.Combinatorics.Words.isUnavoidableSet_diff_nil_of_wellQuasiOrdered
  ]
  review := .externalAgentReviewed
  reviewNote := "Agent source checks (0 human reviews) against ChoffrutKarhumaki1997 (Handbook \
    Vol. 1, Ch. 6, printed p. 396). Outside-authoring-fleet: codex-edemaine-source-25743 SOURCE \
    PASS at #25743 head bb2b9e752b, 6-point review \
    (https://github.com/cslib-community/cslib-frontier/pull/25743#pullrequestreview-6586644065, \
    read from a page-numbered transcription of the chapter, not the SHA-pinned scan), confirmed at \
    heads bb998e359c and 4249a39b48 \
    (https://github.com/cslib-community/cslib-frontier/pull/25743#pullrequestreview-6586744317). \
    Within-fleet separate-context checks from the scan (SHA-256 10c9ada5…a83bab): \
    claude-source-25743 SOURCE PASS at head ad95bfde20 \
    (https://github.com/cslib-community/cslib-frontier/pull/25743#issuecomment-8289048107) and \
    claude-source-25743-r2 SOURCE PASS at head 4dd30fbbfa \
    (https://github.com/cslib-community/cslib-frontier/pull/25743#issuecomment-8289188922). The \
    Unavoidable.lean module and this entry on main 97446a6716 are byte-identical to the reviewed \
    head 4249a39b48; the follow-up that set this tier changes only the private proof of \
    RightSimpStep.ne and registry metadata, so the cited Lean statements are unchanged."
  scope := "Partial; the registered direction is true as printed and strengthened. \
    Proposition 7.1 (Ehrenfeucht–Haussler–Rozenberg) states that ≺_X, the \
    reflexive-transitive closure of u₁u₂ ↦ u₁xu₂ with x ∈ X, is a well-ordering iff X is \
    unavoidable. The registered direction concludes that X − {1} is unavoidable, which implies \
    the printed conclusion that X is unavoidable; well-ordering is read as well-quasi-order \
    (Mathlib WellQuasiOrdered). The printed equivalence fails only in the converse direction, \
    for example for X = {1}: the order ≺_X is equality, not a well-quasi-order on Σ*, while {1} is \
    unavoidable (private example in the module). The converse for X ⊆ Σ⁺ (X unavoidable \
    implies ≺_X is a well-quasi-order, the generalization of Higman's lemma proved in [EHR]) \
    is not covered. The proof (an infinite antichain of words avoiding X − {1}) is original; \
    the source gives none."
