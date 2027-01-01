/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Words.DefectTheorem

/-!
# Collected results: right-unitary submonoids, word ranks, and the defect theorems
-/

register_result "right-unitary-iff-prefix-free-base" where
  title := "A word submonoid is right unitary iff its minimal generating set is a prefix code"
  topic := "combinatorics on words"
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Lemma 4.1",
      locator := "Section 4.1, p. 355" }
  ]
  theorems := [Cslib.Combinatorics.Words.isRightUnitary_iff_isPrefixFree_submonoidBase]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-25561 at #25561 head \
    f26367f70e against ChoffrutKarhumaki1997 (first edition, Vol. 1, Ch. 6; scan SHA-256 \
    10c9ada5…a83bab) from rendered page images: PASS (#25561, issuecomment-8279511571; printed p. \
    355). The entry is unchanged in the final #25561 head b2b9cf5361 and byte-identical on main \
    78337ef5f4. The cited Lean statements are unchanged on main 78337ef5f4 (DefectTheorem.lean has \
    since gained one lemma, #25587)."
  scope := "The source calls an F-semigroup S right unitary when its minimal generating set is \
    a prefix code and proves that this holds iff S satisfies (p): p, pw ∈ S ⇒ w ∈ S for \
    p, w ∈ Σ⁺. The Lean statement reads the names the other way round: IsRightUnitary M is \
    condition (p) (u, u ++ v ∈ M ⇒ v ∈ M, all words), and the theorem says it holds iff \
    submonoidBase M (the nonempty words of M that are not a product of two nonempty words of M) \
    is prefix-free. It is stated for word submonoids M (containing [] and closed under ++), \
    i.e. S ∪ {1}, over any alphabet; for such M, (p) over all words is equivalent to (p) over \
    Σ⁺."

register_result "defect-theorem-prefix-rank" where
  title := "Defect theorem for the prefix rank: p(X) ≤ r(X) ≤ |X|"
  topic := "combinatorics on words"
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Theorem 4.1, and the inequalities p(X) ≤ r(X) ≤ ‖X‖ of (1) on p. 360",
      locator := "Section 4.2, p. 357 (Theorem 4.1) and p. 360 (inequalities (1))" }
  ]
  theorems := [
    Cslib.Combinatorics.Words.prefixRank_le_freeRank,
    Cslib.Combinatorics.Words.freeRank_le_card
  ]
  corollaries := [Cslib.Combinatorics.Words.freeRank_lt_card_iff_not_isUniquelyDecodable]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-25561 at #25561 head \
    f26367f70e against ChoffrutKarhumaki1997 (first edition, Vol. 1, Ch. 6; scan SHA-256 \
    10c9ada5…a83bab) from rendered page images: PASS (#25561, issuecomment-8279511571; printed pp. \
    357, 360). Head b2b9cf5361 then changed the title's f(X) to the source's r(X); \
    claude-source-25561-r3 re-checked the entry at main 78337ef5f4: PASS (#25561, \
    issuecomment-8286811854; printed pp. 356–357, 360). The cited Lean statements are unchanged on \
    main 78337ef5f4 (DefectTheorem.lean has since gained one lemma, #25587)."
  scope := "For every finite set of words X (Finset (List α), any alphabet), \
    prefixRank X ≤ freeRank X ≤ X.card, where prefixRank X and freeRank X are the sizes of the \
    minimal generating sets of the prefix hull (least right-unitary word submonoid containing X) \
    and of the free hull (intersection of all free submonoids containing X). This gives \
    ‖X(p)‖ ≤ ‖X‖; the strict form ‖X(p)‖ < ‖X‖ for X satisfying a nontrivial relation follows \
    with the corollary freeRank X < X.card ↔ ¬ IsUniquelyDecodable X. The source proves \
    Theorem 4.1 via Procedure P (p. 357), which is not formalized; the Lean proof goes through \
    the free hull instead. X may contain [] (the source assumes X ⊆ Σ⁺). The unique \
    factorization rank u(X) of (1) on p. 360 is not defined in Lean, so the inequalities \
    r(X) ≤ u(X) ≤ ‖X‖ are not covered."

register_result "defect-theorem-free-rank" where
  title := "Defect theorem for the free rank: r(X) < |X| iff X is not a code"
  topic := "combinatorics on words"
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Theorem 4.2, in iff form",
      locator := "Section 4.2, p. 359" }
  ]
  theorems := [Cslib.Combinatorics.Words.freeRank_lt_card_iff_not_isUniquelyDecodable]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-25561 at #25561 head \
    f26367f70e against ChoffrutKarhumaki1997 (first edition, Vol. 1, Ch. 6; scan SHA-256 \
    10c9ada5…a83bab) from rendered page images: PASS (#25561, issuecomment-8279511571; printed p. \
    359). Head b2b9cf5361 then changed the title's f(X) to the source's r(X); \
    claude-source-25561-r3 re-checked the entry at main 78337ef5f4: PASS (#25561, \
    issuecomment-8286811854; printed pp. 356, 359–360). The cited Lean statements are unchanged on \
    main 78337ef5f4 (DefectTheorem.lean has since gained one lemma, #25587)."
  scope := "For every finite set of words X (any alphabet), freeRank X < X.card iff X is not \
    uniquely decodable, i.e. iff X satisfies a nontrivial relation. The source states only the \
    direction ⇐ and sketches its proof. freeRank X is the size of submonoidBase (freeHull X), \
    where freeHull X is the intersection of all free submonoids containing X; a submonoid is \
    free when its minimal generating set is uniquely decodable, which is equivalent to the \
    stability condition (f) of p. 355 by isFreeSubmonoid_iff_isStable. X may contain []; then \
    X is not uniquely decodable and the inequality holds."

register_result "free-hull-first-factor" where
  title := "Every generator of the free hull is the first factor of some word of X"
  topic := "combinatorics on words"
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Proposition 4.1",
      locator := "Section 4.2, p. 360" }
  ]
  theorems := [Cslib.Combinatorics.Words.exists_mem_first_factor_submonoidBase_freeHull]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-25561 at #25561 head \
    f26367f70e against ChoffrutKarhumaki1997 (first edition, Vol. 1, Ch. 6; scan SHA-256 \
    10c9ada5…a83bab) from rendered page images: PASS (#25561, issuecomment-8279511571; printed p. \
    360). The entry is unchanged in the final #25561 head b2b9cf5361 and byte-identical on main \
    78337ef5f4. The cited Lean statements are unchanged on main 78337ef5f4 (DefectTheorem.lean has \
    since gained one lemma, #25587)."
  scope := "For every set of words X (finite or not, any alphabet) and every b in the minimal \
    generating set X(f) = submonoidBase (freeHull X), some x ∈ X factors as \
    b ++ y₁ ++ ⋯ ++ yₖ with all yᵢ ∈ X(f), i.e. bX(f)* ∩ X ≠ ∅. The source states it for finite \
    X ⊆ Σ⁺ and gives no proof (it cites [BPPR]); the Lean proof is our own."

register_result "combinatorial-rank-le-prefix-rank" where
  title := "The combinatorial rank is at most the prefix rank: d(X) ≤ p(X)"
  topic := "combinatorics on words"
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Lemma 4.2, for the finite set h(Ξ); first inequality of (1) on p. 360",
      locator := "Section 4.5, p. 366; Section 4.2, p. 360" }
  ]
  theorems := [Cslib.Combinatorics.Words.combinatorialRank_le_prefixRank]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-25561 at #25561 head \
    f26367f70e against ChoffrutKarhumaki1997 (first edition, Vol. 1, Ch. 6; scan SHA-256 \
    10c9ada5…a83bab) from rendered page images: PASS (#25561, issuecomment-8279511571; printed pp. \
    360, 366). The entry is unchanged in the final #25561 head b2b9cf5361 and byte-identical on \
    main 78337ef5f4. The cited Lean statements are unchanged on main 78337ef5f4 \
    (DefectTheorem.lean has since gained one lemma, #25587)."
  scope := "For every finite set of words X (any alphabet), combinatorialRank X ≤ prefixRank X. \
    Lemma 4.2 is the case X = h(Ξ) for a solution h : Ξ⁺ → Σ⁺ of an equation; the Lean \
    statement is about finite sets and does not mention equations or solutions. \
    combinatorialRank X is the least size of a finite F with X ⊆ F* (the source's degree d(X) \
    of p. 355 uses F⁺; the two agree for X ⊆ Σ⁺). X may contain []."
