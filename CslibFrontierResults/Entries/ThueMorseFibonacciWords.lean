/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Words.FineWilfThueMorseMorseHedlundAndShirshov.ThueMorse
import CslibFrontier.Foundations.Combinatorics.Words.FineWilfThueMorseMorseHedlundAndShirshov.FibonacciWord
import CslibFrontier.Foundations.Combinatorics.Words.SquareFree

/-!
# Collected results: the Thue–Morse word is overlap-free; an infinite ternary square-free word
exists; the Fibonacci word has complexity n + 1
-/

register_result "thue-morse-overlap-free" where
  title := "The Thue–Morse word is overlap-free (2⁺-free), hence cube-free"
  topic := "combinatorics on words"
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Theorem 8.1",
      locator := "Section 8.2, p. 413; w_T defined p. 409" }
  ]
  theorems := [Cslib.Combinatorics.Words.thueMorse_overlapFree_and_cubeFree]
  corollaries := [Cslib.Combinatorics.Words.thueMorse_recurrence]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-25561 at #25561 head \
    f26367f70e against ChoffrutKarhumaki1997 (first edition, Vol. 1, Ch. 6; scan SHA-256 \
    10c9ada5…a83bab) from rendered page images: PASS (#25561, issuecomment-8279511571; printed pp. \
    409, 413). Head b2b9cf5361 only reflowed the scope's line breaks. The entry and the cited Lean \
    files are byte-identical on main 78337ef5f4."
  scope := "thueMorse n is the parity of the binary digit sum of n (false = a). The corollary \
    thueMorse_recurrence gives t(0) = a, t(2n) = t(n), t(2n + 1) = ¬t(n), so thueMorse is the \
    fixed point w_T of T : a ↦ ab, b ↦ ba (p. 409). The theorem says that no factor of thueMorse \
    has the form c u c u c with c a letter (an overlap, i.e. a 2⁺-repetition), and, as a \
    consequence, that no factor is a cube u u u with u ≠ []. The source gives no separate proof \
    (it refers to the technique of Examples 8.1 and 8.2); the Lean proof is our own."

register_result "thue-ternary-infinite-square-free-word" where
  title := "There is an infinite square-free (2-free) word over a three-letter alphabet"
  topic := "combinatorics on words"
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Theorem 8.2",
      locator := "Section 8.2, p. 413; k-free defined in Section 2.3, p. 337" }
  ]
  theorems := [Cslib.Combinatorics.Words.thueTernary_surjective_and_squareFree]
  corollaries := [Cslib.Word.exists_isSquareFree_length, Cslib.Word.infinite_setOf_isSquareFree]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-25732 at #25732 head \
    ad4ab38cad against ChoffrutKarhumaki1997 (first edition, Vol. 1, Ch. 6; scan SHA-256 \
    10c9ada5…a83bab) from rendered page images: SOURCE PASS (#25732, issuecomment-8288777142; \
    printed pp. 337, 412–413). The entry and the cited Lean files (ThueMorse.lean, \
    SquareFree.lean) are byte-identical on main 41b5b0bd6d (git diff ad4ab38cad 41b5b0bd6d is \
    empty for all three)."
  scope := "thueTernary : ℕ → Fin 3 is an infinite word over the three-letter alphabet Fin 3. \
    The theorem says that no factor of it is a square u u with u ≠ [], which is 2-freeness as \
    defined on p. 337 (no factor that is a repetition of order at least 2, for k = 2 the same as \
    no square factor). It also says that all three letters occur, which the source does not \
    state. Theorem 8.2 is an existence statement; the Lean witness is built differently from the \
    printed one. thueTernary n encodes the pair (t(n), t(n + 1)) of consecutive letters of \
    thueMorse (01 ↦ 0, 00 and 11 ↦ 1, 10 ↦ 2), while the proof on p. 413 takes w_2 = φ⁻¹(w_T) \
    for φ(a) = abb, φ(b) = ab, φ(c) = a. Under 0 ↦ a, 1 ↦ b, 2 ↦ c the first 16 letters of \
    thueTernary are the printed prefix abcacbabcbacabca of w_2, but Lean does not prove \
    thueTernary = φ⁻¹(w_T). As in the source, square-freeness comes from the overlap-freeness of \
    thueMorse (Theorem 8.1, entry thue-morse-overlap-free): the Lean proof turns a square in \
    thueTernary into an overlap in thueMorse instead of using the bounded delay of φ. The \
    corollaries are the finite-word form (ternary square-free words of every length, and \
    infinitely many of them). They are proved separately from Leech's 13-uniform morphism in \
    SquareFree.lean and are the headline theorems of the entry thue-ternary-square-free-words."

register_result "fibonacci-word-complexity" where
  title := "The Fibonacci word has exactly n + 1 factors of length n"
  topic := "combinatorics on words"
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Example 9.2",
      locator := "Section 9.1, pp. 424–425; w_F defined p. 409" }
  ]
  theorems := [
    Cslib.Combinatorics.Words.fibFactors_mem_and_card,
    Cslib.Combinatorics.Words.fibFinite_and_fibWord_spec
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-25561 at #25561 head \
    f26367f70e against ChoffrutKarhumaki1997 (first edition, Vol. 1, Ch. 6; scan SHA-256 \
    10c9ada5…a83bab) from rendered page images: PASS (#25561, issuecomment-8279511571; printed pp. \
    409, 424–425). Head b2b9cf5361 then reworded the scope and set the locator to Section 9.1; \
    claude-source-25561-r3 re-checked the entry at main 78337ef5f4: PASS (#25561, \
    issuecomment-8286811854; printed pp. 409, 423–425). The entry and the cited Lean files are \
    byte-identical on main 78337ef5f4."
  scope := "fibWord is w_F, the fixed point of F : a ↦ ab, b ↦ a with a = false (fibFinite 1 = a \
    by definition): by fibFinite_and_fibWord_spec, fibFinite (k + 1) = F(fibFinite k) and every \
    fibFinite k with k ≥ 1 is a prefix of fibWord. fibFactors_mem_and_card says that fibFactors n \
    is the set of factors of length n of fibWord, that it has exactly n + 1 elements (g_{w_F}(n) = \
    n + 1, also for n = 0), and that exactly one of its words w is special (both wa and wb are \
    factors), as in the source's inductive argument; Lean also identifies it as the reverse of the \
    prefix of length n, which the source does not state. It is also closed under reversal."
