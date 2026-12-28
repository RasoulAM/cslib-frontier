/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.DecisionTree.Dual
import CslibFrontier.Computability.DecisionTree.Fourier
import CslibFrontier.Computability.DecisionTree.LinearThreshold
import CslibFrontier.Computability.DecisionTree.PathPartition

/-!
# Size and Fourier bounds for decision trees
-/

register_result "odonnell-decision-tree-minimum-size" where
  title := "Minimum size is attained by a decision tree without repeated queries"
  topic := "decision trees"
  sources := [
    { paper := ODonnell2014, theorem := "Definition 3.14",
      locator := "arXiv:2105.10386v1, §3.2, printed p. 74" }
  ]
  theorems := [
    Cslib.DecisionTree.sizeComplexity_le_leafCount,
    Cslib.DecisionTree.exists_computes_leafCount_eq_sizeComplexity
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against O'Donnell \
    (arXiv:2105.10386v1, §3.2, Definition 3.14, printed p. 74, with Definition 3.13, printed p. \
    73): opened sizeComplexity, sizeComplexity_le_leafCount, and \
    exists_computes_leafCount_eq_sizeComplexity in Prune.lean; proves that DT_size(f) is \
    well-defined and attained by a path-nonrepeating tree. Pinned source: \
    https://arxiv.org/pdf/2105.10386v1.pdf (arXiv:2105.10386v1, 2021; SHA-256 624b33577351086b)."
  scope := "For any function on a finite Boolean cube there is a tree of minimum leaf \
    count with no repeated queries along a path. Output labels are arbitrary."

register_result "odonnell-decision-tree-map-dual" where
  title := "Duality preserves size and depth"
  topic := "decision trees"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 3.19",
      locator := "arXiv:2105.10386v1, §3.6, printed p. 87" }
  ]
  theorems := [
    Cslib.DecisionTree.eval_mapDual,
    Cslib.DecisionTree.depth_mapDual,
    Cslib.DecisionTree.leafCount_mapDual,
    Cslib.DecisionTree.QueriesDistinctFrom.mapDual
  ]
  corollaries := [
    Cslib.DecisionTree.eval_map,
    Cslib.DecisionTree.depth_map,
    Cslib.DecisionTree.leafCount_map,
    Cslib.DecisionTree.QueriesDistinctFrom.map
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against O'Donnell \
    (arXiv:2105.10386v1, §3.6, Exercise 3.19, printed p. 87, and Exercise 1.8, printed p. 35): \
    opened mapDual, map, and all eight registered theorems and corollaries in Dual.lean, \
    Basic.lean, Leaves.lean, and Prune.lean; specializing g to real negation recovers both -f and \
    f^dagger with identical size, depth, and nonrepetition. Pinned source: \
    https://arxiv.org/pdf/2105.10386v1.pdf (arXiv:2105.10386v1, 2021; SHA-256 624b33577351086b)."
  scope := "Swapping children and relabeling by g gives x ↦ g(f(¬x)), preserving leaf \
    count, depth and nonrepetition. Taking g to be real negation gives the dual. \
    The existing map operation with the same g computes output negation."

register_result "odonnell-decision-tree-path-partition" where
  title := "Subcube decomposition and real spectral bounds for decision trees"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Fact 3.15, Proposition 3.16 (items 1–3) and Exercise 3.30",
      locator := "arXiv:2105.10386v1, §§3.2 and 3.6, printed pp. 74 and 89" }
  ]
  theorems := [
    Cslib.DecisionTree.path_eq_iff_forall_mem_queries,
    Cslib.DecisionTree.QueriesDistinctFrom.exists_path_eq,
    Cslib.DecisionTree.exists_eval_eq_sum_subcube,
    Cslib.DecisionTree.card_filter_fourierCoeff_ne_zero_le,
    Cslib.DecisionTree.sum_abs_fourierCoeff_le_mul_leafCount,
    Cslib.DecisionTree.exists_le_abs_fourierCoeff_of_path
  ]
  corollaries := [
    Cslib.DecisionTree.fourierCoeff_eq_zero_of_depth_lt,
    Cslib.DecisionTree.leafCount_le_two_pow_depth
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against O'Donnell \
    (arXiv:2105.10386v1, §§3.2 and 3.6, Fact 3.15 and Proposition 3.16 items 1-3 on p. 74, \
    Exercise 3.30 on p. 89): subcube decomposition, degree/sparsity/L1 bounds, reachability under \
    QueriesDistinctFrom, and the shallow-leaf Fourier lower bound match the source faithfully. \
    Pinned source: arXiv:2105.10386v1 (2021-05-24, https://arxiv.org/pdf/2105.10386v1.pdf, SHA-256 \
    624b33577351086b)."
  scope := "A tree of depth k and size s computes a weighted sum of subcube indicators \
    with degree at most k. \
    Its real Fourier support has size at most s times 2^k and its spectral one-norm \
    is at most s times any bound on attained absolute values. A path of length d to \
    value b gives a coefficient of magnitude at least |b| / 2^d. All paths are \
    reachable under the book's nonrepetition rule."

register_result "odonnell-decision-list-linear-threshold" where
  title := "Decision lists are linear threshold functions"
  topic := "decision trees"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 3.23",
      locator := "arXiv:2105.10386v1, §3.6, printed p. 87" }
  ]
  theorems := [
    Cslib.DecisionTree.IsDecisionList.isPTF_one
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against O'Donnell \
    (arXiv:2105.10386v1, §3.6, Exercise 3.23, printed p. 87, and Definition 2.5, printed p. 44): \
    opened IsDecisionList, IsPTF, IsPTFOn, and IsDecisionList.isPTF_one in Leaves.lean, \
    PolynomialThreshold.lean, and LinearThreshold.lean; statement faithfully formalizes Exercise \
    3.23 with strict sign representation. Pinned source: https://arxiv.org/pdf/2105.10386v1.pdf \
    (arXiv:2105.10386v1, 2021; SHA-256 624b33577351086b)."
  scope := "For any Boolean decision tree with at least one leaf child at each node, \
    there is a real polynomial of degree at most one with strictly matching signs."
