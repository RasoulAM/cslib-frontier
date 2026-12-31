/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.ParitySimulation

/-!
# Collected results: threshold-of-parities vs threshold-of-thresholds circuits
-/

register_result "odonnell-threshold-of-parities-simulation" where
  title := "Simulation and separation of threshold-of-parities and threshold-of-thresholds circuits"
  topic := "circuit complexity"
  sources := [
    { paper := ODonnell2014,
      theorem := "Exercise 5.12",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 135" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.WeightedThreshold.exists_eq_add_sum_signVal_isPTF_of_isSymmetric,
    Cslib.Circuits.Boolean.WeightedThreshold.exists_depthTwo_of_signRound,
    Cslib.Circuits.Boolean.WeightedThreshold.exists_depthTwo_of_isPTFOn,
    Cslib.Circuits.Boolean.WeightedThreshold.exists_depthTwo_completeQuadratic,
    Cslib.Circuits.Boolean.WeightedThreshold.two_pow_le_card_of_nonneg_mul_completeQuadratic,
    Cslib.Circuits.Boolean.WeightedThreshold.two_pow_le_card_of_isPTFOn_completeQuadratic,
    Cslib.Circuits.Boolean.WeightedThreshold.two_pow_le_card_of_signRound_completeQuadratic
  ]
  scope := "Formalizes O'Donnell Exercise 5.12(a)–(d): (a) every symmetric Boolean function on n \
    bits is a constant plus the unweighted sum of at most n (≤ 2n) LTFs; (b) every size-s \
    threshold-of-parities circuit (via signRound or IsPTFOn) is simulated by a depth-two \
    WeightedThreshold circuit with at most n·s (≤ 2ns) bottom threshold gates; (c) CQ_n has a \
    depth-two WeightedThreshold circuit with at most n (≤ 2n) bottom threshold gates; (d) any \
    threshold-of-parities representation of CQ_{2m} requires size at least 2^m (all m for nonzero \
    p / IsPTFOn, and m ≥ 1 for signRound since CQ_0 = signRound 0)."
