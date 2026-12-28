/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.DecisionTree.ParityPartition
import CslibFrontier.MachineLearning.UniformLearning.KushilevitzMansour.AffineLearning

/-!
# Collected results: affine subspace partitions
-/

register_result "odonnell-affine-partitions" where
  title := "Spectral bounds and query learning for affine partitions"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 3.26",
      locator := "arXiv:2105.10386v1, §3.6, printed pp. 87–88" }
  ]
  theorems := [
    Cslib.BitString.AffinePartition.card_le_two_pow,
    Cslib.BitString.AffinePartition.card_support_le,
    Cslib.BitString.AffinePartition.sum_abs_fourierCoeff_le,
    Cslib.BitString.AffinePartition.exists_fourierCoeff_eq_intCast_div,
    Cslib.BitString.AffinePartition.IsSubcube.codim_le,
    Cslib.BitString.AffinePartition.IsSubcube.fourierCoeff_eq_zero
  ]
  corollaries := [
    Cslib.DecisionTree.isParityTree_one,
    Cslib.DecisionTree.exists_affinePartition_mulVec,
    Cslib.DecisionTree.exists_subcubePartition,
    Cslib.DecisionTree.exists_parityTree_depth_one_fourierCoeff_pair,
    Cslib.BitString.SubcubePartition.IsPartition.exists_affinePartition,
    Cslib.MachineLearning.UniformLearning.kmCode_learns_affinePartition
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against ODonnell2014 \
    arXiv:2105.10386v1 Section 3.6 Exercise 3.26 printed pp. 87-88 (with Proposition 3.16 p. 74 \
    and Theorem 3.38 p. 83, SHA-256 624b33577351086b): all 6 criteria pass. All six theorems and \
    six corollaries across AffinePartition.lean, ParityPartition.lean, and AffineLearning.lean \
    (paired with isOraclePPTOn_kmCode in CircuitLearning.lean) faithfully formalize parts (a), \
    (b), and (c)."
  scope := "Ordinary trees test independent coordinate rows. Linear tests give a partition \
    of size at most the leaf count and codimension at most the depth, even for dependent rows. \
    Subcube partitions fix coordinates. For s affine cells of codimension at most k the \
    size is at most 2^k, spectral support at most s 2^k and spectral norm at most s times \
    any bound on attained absolute labels. Integer labels give 2^(-k) granularity. \
    Subcubes give degree at most k, while a single parity test can have degree two. \
    Boolean labels give polynomial-time query learning in n, s and 1/ε via Theorem 3.38 \
    with failure probability at most 1/10. The machine takes unary n, s and ⌈1/ε⌉ for \
    positive ε. It computes its budgets internally without a description of the cells."
