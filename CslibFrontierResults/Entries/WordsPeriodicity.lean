/-
Copyright (c) 2027 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Words.Periodicity
import CslibFrontier.Foundations.Combinatorics.Words.Primitive

/-!
# Collected results: primitive roots and the Periodicity Theorem for two words
-/

register_result "words-primitive-root-uniqueness" where
  title := "Every nonempty word is a power of a unique primitive word (its primitive root)"
  topic := "combinatorics on words"
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Theorem 2.1",
      locator := "Section 2.2, p. 335" }
  ]
  theorems := [
    Cslib.Combinatorics.Words.primitiveRoot_eq_iff,
    Cslib.Combinatorics.Words.wordPow_eq_wordPow_iff_of_isPrimitive
  ]
  corollaries := [
    Cslib.Combinatorics.Words.exists_isPrimitive_pow
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source checks by claude-source-25574 at #25574 \
    head 042a99a9d7 and claude-source-25574-r2 at head 67b025d2f9 against ChoffrutKarhumaki1997 \
    (first edition, Vol. 1, Ch. 6; scan SHA-256 10c9ada5…a83bab) from rendered page images: PASS \
    (#25574, issuecomment-8280356019 and issuecomment-8281153543; printed p. 335). The entry and \
    the cited Lean files are unchanged in the final head 8c52bb4b81 (the r3 check, \
    issuecomment-8281340041, confirmed the delta left this entry byte-identical) and \
    byte-identical on main 78337ef5f4."
  scope := "Words.IsPrimitive: nonempty and fixed by no nontrivial rotation, equivalently \
    nonempty and not zⁿ with n ≠ 1 (isPrimitive_iff_forall_wordPow, condition (2) on p. 335). \
    Uniqueness: zⁿ = z'ᵐ with z, z' primitive and n ≠ 0 gives z = z' and n = m. The primitive \
    root ρ(w) is defined by choice for w ≠ ε (and is ε for w = ε); primitiveRoot_eq_iff says \
    that for w ≠ ε, ρ(w) = z iff z is primitive and w is a power of z, which is the existence \
    and uniqueness of the representation w = ρ(w)ⁿ. The exponent n ≥ 1 of the source is \
    forced by w ≠ ε. Existence alone (exists_isPrimitive_pow) is also registered in \
    n-codes-hierarchy; it is listed here as a corollary for navigation."

register_result "words-periodicity-theorem" where
  title := "Periodicity Theorem: u, v are powers of one word iff u^ω and v^ω share a prefix of \
    length |u| + |v| − gcd(|u|, |v|)"
  topic := "combinatorics on words"
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Theorem 6.1 (Periodicity Theorem)",
      locator := "Section 6.2, p. 378" }
  ]
  theorems := [
    Cslib.Combinatorics.Words.exists_common_root_iff_take_cycle_eq
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-25574-r3 at #25574 \
    head 8c52bb4b81 against ChoffrutKarhumaki1997 (first edition, Vol. 1, Ch. 6; scan SHA-256 \
    10c9ada5…a83bab) from rendered page images: PASS (#25574, issuecomment-8281340041; printed pp. \
    333, 377–379). It resolved the r2 FAIL at 67b025d2f9 (issuecomment-8281153543) by the split of \
    Corollary 6.2 into its own entry. The entry and the cited Lean files are byte-identical on \
    main 78337ef5f4."
  scope := "u^ω is the ω-sequence ωSequence.cycle u hu (hu : u ≠ ε), and 'u^ω and v^ω have a \
    common prefix of length L' is ωSequence.take L (cycle u hu) = ωSequence.take L \
    (cycle v hv) with L = |u| + |v| − gcd(|u|, |v|), as printed on p. 378. The theorem \
    assumes u, v ∈ Σ⁺, as the source does. 'Powers of a same word' is u = tᵐ, v = tⁿ for \
    some word t. The proof goes through Mathlib's List.HasPeriod.gcd (Fine–Wilf) rather than \
    the position-chasing procedure printed for Theorem 6.1."

register_result "words-periodicity-equal-primitive-roots" where
  title := "If u^ω and v^ω share a prefix of length |u| + |v| − gcd(|u|, |v|), then \
    ρ(u) = ρ(v)"
  topic := "combinatorics on words"
  original := true
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Corollary 6.2 (corrected variant)",
      locator := "Section 6.2, p. 379; l(u, v) defined in Section 2.1, p. 333" }
  ]
  theorems := [
    Cslib.Combinatorics.Words.primitiveRoot_eq_of_take_cycle_eq
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-25574-r3 at #25574 \
    head 8c52bb4b81 against ChoffrutKarhumaki1997 (first edition, Vol. 1, Ch. 6; scan SHA-256 \
    10c9ada5…a83bab) from rendered page images: PASS (#25574, issuecomment-8281340041; printed pp. \
    333, 379), including the corrected-variant disclosure and the ab/ba counterexample. The entry \
    and the cited Lean files are byte-identical on main 78337ef5f4."
  scope := "Source corrected. Corollary 6.2 assumes l(u^ω, v^ω) ≥ |u| + |v| − gcd(|u|, |v|), \
    where l(u, v) is the length of a longest common factor of u and v (Section 2.1, p. 333; \
    p. 379 presents the corollary as not requiring the comparison to start from either end). \
    Read that way the printed statement fails: for u = ab, v = ba the word ab is a common \
    factor of u^ω and v^ω of length 2 = |u| + |v| − gcd, but ρ(u) = ab ≠ ba = ρ(v); a private \
    example in the module checks this. The registered statement assumes a common prefix of \
    length L (ωSequence.take L (cycle u hu) = ωSequence.take L (cycle v hv), i.e. \
    |u^ω ∧ v^ω| ≥ L), the reading under which it holds, and keeps u, v ∈ Σ⁺. It follows from \
    Theorem 6.1 (exists_common_root_iff_take_cycle_eq) and the primitive root \
    Words.primitiveRoot of Theorem 2.1. The correction concerns Corollary 6.2 only; Theorem \
    6.1 is registered as printed in words-periodicity-theorem."

register_result "words-square-with-long-period-ends-with-cube" where
  title := "A square v² with a period q, |v| ≤ 3q, ends with a cube x³ with |x| = |v| − q \
    (truncated subtraction, so the cube is nonempty only for q < |v|)"
  topic := "combinatorics on words"
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Lemma 6.1 (in the proof of Theorem 6.3)",
      locator := "Section 6.4, p. 386" }
  ]
  theorems := [
    Cslib.Combinatorics.Words.exists_eq_append_cube_of_hasPeriod
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source checks by claude-source-25574 at #25574 \
    head 042a99a9d7 and claude-source-25574-r2 at head 67b025d2f9 against ChoffrutKarhumaki1997 \
    (first edition, Vol. 1, Ch. 6; scan SHA-256 10c9ada5…a83bab) from rendered page images: PASS \
    (#25574, issuecomment-8280356019 and issuecomment-8281153543; printed p. 386). The entry and \
    the cited Lean files are unchanged in the final head 8c52bb4b81 (the r3 check, \
    issuecomment-8281340041, confirmed the delta left this entry byte-identical) and \
    byte-identical on main 78337ef5f4."
  scope := "If v² has a period q (Mathlib List.HasPeriod) with |v| ≤ 3q, then v² = u x³ with \
    |x| = |v| − q (truncated subtraction). The source assumes (2/3)|v| < q < |v|; the Lean \
    statement weakens the lower bound to |v|/3 ≤ q and drops the upper bound (for q ≥ |v| \
    it holds with x = ε). The proof follows the printed one: by Fine–Wilf \
    (List.HasPeriod.gcd) v² has period |v| − q, and its suffix of length 3(|v| − q) is a cube."
