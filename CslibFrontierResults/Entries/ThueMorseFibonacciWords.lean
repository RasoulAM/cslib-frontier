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

/-!
# Collected results: the Thue–Morse word is overlap-free; the Fibonacci word has complexity n + 1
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
  scope := "thueMorse n is the parity of the binary digit sum of n (false = a). The corollary \
    thueMorse_recurrence gives t(0) = a, t(2n) = t(n), t(2n + 1) = ¬t(n), so thueMorse is the \
    fixed point w_T of T : a ↦ ab, b ↦ ba (p. 409). The theorem says that no factor of thueMorse \
    has the form c u c u c with c a letter (an overlap, i.e. a 2⁺-repetition), and, as a \
    consequence, that no factor is a cube u u u with u ≠ []. The source gives no separate proof \
    (it refers to the technique of Examples 8.1 and 8.2); the Lean proof is our own."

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
  scope := "fibWord is w_F, the fixed point of F : a ↦ ab, b ↦ a with a = false (fibFinite 1 = a \
    by definition): by fibFinite_and_fibWord_spec, fibFinite (k + 1) = F(fibFinite k) and every \
    fibFinite k with k ≥ 1 is a prefix of fibWord. fibFactors_mem_and_card says that fibFactors n \
    is the set of factors of length n of fibWord, that it has exactly n + 1 elements (g_{w_F}(n) = \
    n + 1, also for n = 0), and that exactly one of its words w is special (both wa and wb are \
    factors), as in the source's inductive argument; Lean also identifies it as the reverse of the \
    prefix of length n, which the source does not state. It is also closed under reversal."
