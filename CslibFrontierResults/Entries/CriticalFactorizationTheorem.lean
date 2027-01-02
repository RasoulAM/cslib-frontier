/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Words.CriticalFactorization

/-!
# Collected results: the Critical Factorization Theorem for finite words
-/

register_result "critical-factorization-theorem" where
  title := "Critical Factorization Theorem: every word of length at least 2 has a critical \
    factorization, with a prefix shorter than the period when the word is not unary"
  topic := "combinatorics on words"
  original := true
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Theorem 6.2 (corrected variant), with Example 6.5 as a corollary",
      locator := "Section 6.3, pp. 381–382 (local periods (1) p. 381, Example 6.5 \
        pp. 381–382, Theorem 6.2 p. 382)" }
  ]
  theorems := [Cslib.Combinatorics.Words.exists_criticalFactorization]
  corollaries := [
    Cslib.Combinatorics.Words.exists_criticalFactorization_length_le_minPeriod,
    Cslib.Combinatorics.Words.localPeriod_le_minPeriod
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-25561 at #25561 head \
    f26367f70e against ChoffrutKarhumaki1997 (first edition, Vol. 1, Ch. 6; scan SHA-256 \
    10c9ada5…a83bab) from rendered page images: PASS (#25561, issuecomment-8279511571; printed pp. \
    381–382). The entry and the cited Lean files are unchanged in the final #25561 head b2b9cf5361 \
    and byte-identical on main 78337ef5f4."
  scope := "Source corrected. Theorem 6.2 says that each w ∈ Σ⁺ with |w| ≥ 2 has a \
    factorization w = uv, u, v ≠ 1, with p(w) = p(w, u), and that moreover u can be chosen \
    with |u| < p(w). The last clause fails for unary words (p(w) = 1 forces u = 1); the \
    printed proof itself assumes p(w) > 1, and a private example on [0, 0] in the module \
    refutes the unguarded clause. Lean: for every w with 2 ≤ w.length (any alphabet with \
    decidable equality) there are u, v ≠ [] with u ++ v = w, localPeriod u v = minPeriod w, \
    and 1 < minPeriod w → u.length < minPeriod w. IsLocalPeriod u v d (a nonempty word r of \
    length d with r suffix-compatible with u and prefix-compatible with v) is exactly the \
    disjunction (i)–(iv) of (1) on p. 381; localPeriod is its least value, p(w, u). \
    Corollaries: p(w, u) ≤ p(w) for every factorization (p. 381), and Example 6.5 (a critical \
    factorization with 1 ≤ |u| ≤ p(w) when |w| ≥ 3p(w)), proved for all |w| ≥ 2 from the \
    theorem rather than via Lyndon words as in the source."
