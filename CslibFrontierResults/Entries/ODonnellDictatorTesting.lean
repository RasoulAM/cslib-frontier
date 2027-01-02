/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.PCP.LocalTest.Property
import CslibFrontier.Computability.PropertyTesting.Dictator

/-!
# Collected results: local testers, amplification, and §7.1 dictator testing
-/

register_result "odonnell-local-tester-amplification" where
  title := "Local tester definition and repetition amplification"
  topic := "property testing"
  sources := [
    { paper := ODonnell2014,
      theorem := "Definitions 7.2, 7.11; Remark 7.8; Exercise 7.1",
      locator := "arXiv:2105.10386v1, §7.1–7.2 & §7.5, printed pp. 174, 177–179, 195" }
  ]
  theorems := [
    Cslib.PCP.LocalTest.one_sub_acceptProb_le_card_mul_one_sub_acceptProb_mix_apply,
    Cslib.PCP.LocalTest.IsLocalTester.acceptProb_lt_of_far,
    Cslib.PCP.LocalTest.IsLocalTester.acceptProb_le_of_far,
    Cslib.PCP.LocalTest.IsLocalTester.acceptProb_eq_one_iff,
    Cslib.PCP.LocalTest.IsLocalTester.acceptProb_repeatAll_eq_one,
    Cslib.PCP.LocalTest.IsLocalTester.acceptProb_repeatAll_le_of_far,
    Cslib.PCP.LocalTest.IsLocalTester.exists_repeatAll_amplified
  ]
  scope := "Any finite index type P, finite alphabet Γ with DecidableEq, and nonadaptive local \
    test T : LocalTest P R Q Γ (unifying Boolean-function testing, Definition 7.2, and finite-\
    alphabet string testing, Definition 7.11). Proves contrapositive soundness, exact acceptance-1 \
    characterization, Remark 7.8 subtest-mixing rejection bounds, and Exercise 7.1 amplification \
    via T.repeatAll k with at most 2 * (|Q| * log(1 / δ) / (λ * ε)) queries for all λ > 0, \
    0 < ε ≤ 1, and 0 < δ ≤ 1 / 2."

register_result "odonnell-dictator-local-testing" where
  title := "Local testers for dictators and subclasses of dictators (BLR+NAE)"
  topic := "property testing"
  sources := [
    { paper := ODonnell2014,
      theorem := "Example 7.3; Theorems 7.6, 7.7, and 7.9 (BLR+NAE and dictator-subclass tests)",
      locator := "arXiv:2105.10386v1, §7.1, printed pp. 174–178" }
  ]
  theorems := [
    Cslib.BitString.isLocalTester_blrTest,
    Cslib.BitString.acceptProb_naeTest,
    Cslib.BitString.isLocalTester_blrAndNaeTest,
    Cslib.BitString.acceptProb_blrPlusNaeTest,
    Cslib.BitString.isLocalTester_blrPlusNaeTest,
    Cslib.BitString.isLocalTester_dictatorSubclassTest
  ]
  scope := "All finite coordinate types ι with DecidableEq (including empty ι) and all subsets \
    S : Finset ι. Formalizes Example 7.3 (3-query BLR linearity tester, rate 1), the 3-query NAE \
    local test matching condorcetWinnerProb, Theorem 7.6 (6-query BLR-and-NAE dictator tester, \
    rate 1/10), Theorem 7.7 (3-query 50/50 BLR+NAE dictator tester, rate 1/20), and Theorem 7.9 \
    (3-query local tester for any dictator subclass {longCode i | i ∈ S}, rate 1/100)."
