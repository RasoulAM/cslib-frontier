/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.PropertyTesting.LocalTesterExercises

/-!
# Collected results: Chapter 7 local-testing exercises (O'Donnell §7.5)
-/

register_result "odonnell-matching-halves-local-tester" where
  title := "2-query local tester for matching halves"
  topic := "property testing"
  sources := [
    { paper := ODonnell2014,
      theorem := "Exercise 7.2 (2-query local tester for matching halves x = y)",
      locator := "arXiv:2105.10386v1, §7.5, printed p. 195" }
  ]
  theorems := [
    Cslib.BitString.acceptProb_matchingHalvesTest,
    Cslib.BitString.exists_hammingDist_matchingHalves_eq,
    Cslib.BitString.isLocalTester_matchingHalvesTest_two,
    Cslib.BitString.isLocalTester_matchingHalvesTest
  ]
  scope := "All finite nonempty coordinate types ι. Formalizes the matching-halves string \
    property matchingHalves ι on ι ⊕ ι → Bool and its 2-query uniform-coordinate local tester \
    matchingHalvesTest ι, proving exact acceptance probability and local testability with sharp \
    rejection rate 2 (hence also rate 1)."

register_result "odonnell-odd-weight-query-lower-bound" where
  title := "Any local tester for odd Hamming weight requires n queries"
  topic := "property testing"
  sources := [
    { paper := ODonnell2014,
      theorem := "Exercise 7.5 (any local tester for odd-weight strings requires n queries)",
      locator := "arXiv:2105.10386v1, §7.5, printed p. 196" }
  ]
  theorems := [
    Cslib.BitString.exists_hammingDist_oddWeightStrings_eq_one,
    Cslib.BitString.acceptProb_eq_one_of_card_lt_oddWeightStrings,
    Cslib.BitString.not_isLocalTester_oddWeightStrings_of_card_lt
  ]
  scope := "All finite coordinate types ι, finite randomness types R, finite query-index types Q \
    with |Q| < |ι|, and any rejection rate lam : ℝ. Proves that every even-weight string is at \
    Hamming distance 1 from oddWeightStrings ι, that any (< |ι|)-query test accepting all \
    odd-weight strings with probability 1 accepts every string with probability 1, and hence no \
    (< |ι|)-query local tester for oddWeightStrings ι exists."

register_result "odonnell-dictator-no-two-query-tester" where
  title := "No 2-query local tester for dictators when n > 2"
  topic := "property testing"
  sources := [
    { paper := ODonnell2014,
      theorem := "Exercise 7.6 (no 2-query local tester for dictators for n > 2)",
      locator := "arXiv:2105.10386v1, §7.5, printed p. 196" }
  ]
  theorems := [
    Cslib.BitString.acceptProb_strictMajorityOn_eq_one_of_card_le_two,
    Cslib.BitString.not_isLocalTester_dictators_of_card_le_two
  ]
  scope := "All finite randomness types R, finite query-index types Q with |Q| ≤ 2, and all \
    coordinate types ι (finite with 2 < |ι| for the impossibility theorem). Proves that every \
    (≤ 2)-query test accepting all dictators with probability 1 accepts strictMajorityOn S with \
    probability 1 for every odd-sized subset S, and hence no (≤ 2)-query local tester for \
    dictators exists for |ι| > 2."

register_result "odonnell-and-homomorphism-dictator-tester" where
  title := "3-query AND-homomorphism test and Odd-BLR + AND-homomorphism dictator tester"
  topic := "property testing"
  sources := [
    { paper := ODonnell2014,
      theorem := "Exercise 7.8 (3-query AND-homomorphism test on parities and dictator tester)",
      locator := "arXiv:2105.10386v1, §7.5, printed p. 196" }
  ]
  theorems := [
    Cslib.BitString.acceptProb_andHomTest_parityOn,
    Cslib.BitString.acceptProb_andHomTest_parityOn_empty,
    Cslib.BitString.acceptProb_andHomTest_longCode,
    Cslib.BitString.acceptProb_andHomTest_parityOn_le,
    Cslib.BitString.expect_andHom_parityOn_le,
    Cslib.BitString.acceptProb_andHomTest_le_add_two_mul_hammingDist,
    Cslib.BitString.acceptProb_oddBlrPlusAndHomTest,
    Cslib.BitString.isLocalTester_oddBlrPlusAndHomTest
  ]
  scope := "All finite coordinate types ι with DecidableEq (including empty ι). Formalizes the \
    3-query AND-homomorphism test f(x) ∧ f(y) = f(x ∧ y), proves the exact acceptance probability \
    1/2 + (3/4 - 1/4 * (-1)^|S|) * 2^(-|S|) ≤ 1/2 + 2^(-|S|) on parityOn S (with base cases 1 for \
    |S| = 0, 1), establishes the anti-correlation bound ≤ 7/8 against any third-query function \
    when |S| ≥ 2, and proves that the 50/50 mixture with the 3-query Odd BLR test is a 3-query \
    local tester for dictators with rejection rate 1/40."
