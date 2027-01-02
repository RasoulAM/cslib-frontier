/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.BoundaryExamples
import CslibFrontier.Foundations.BooleanAnalysis.InfluenceBasic
import CslibFrontier.Foundations.BooleanAnalysis.RecursiveMajority

/-!
# Recursive majority, hypercube boundary edges, and canonical influence examples
-/

register_result "odonnell-recursive-majority" where
  title := "General recursive majority functions and ternary majority tree bridge"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Definition 2.6 and Example 2.9",
      locator := "arXiv:2105.10386v1, §2.1, printed pp. 44–45" }
  ]
  theorems := [
    Cslib.recursiveMajority_one,
    Cslib.monotone_recursiveMajority,
    Cslib.recursiveMajority_const,
    Cslib.recursiveMajority_not,
    Cslib.recursiveMajority_three_eq_majTree
  ]
  scope := "Covers O'Donnell's Definition 2.6 and Example 2.9 for odd arity n and positive depth d \
    (recursiveMajority n d on n^d bits via shared iterCompose (majority n), with depth-1 equal to \
    majority n up to finCongr, monotonicity, unanimity, oddness, and ternary equality \
    recursiveMajority 3 d = Cslib.majTree d). Lean extensions beyond the printed odd-arity \
    positive-depth definition: depth 0 projects the unique bit x ⟨0, _⟩, positive even arities \
    break ties toward true (giving monotonicity and unanimity for all n ≥ 1, while oddness fails \
    at ties), and arity 0 gives constant true at positive depth."

register_result "odonnell-hypercube-boundary-influence" where
  title := "Influence and total influence as Hamming cube boundary-edge fractions"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Fact 2.14 and Fact 2.29",
      locator := "arXiv:2105.10386v1, §§2.2–2.3, printed pp. 46 and 50" }
  ]
  theorems := [
    Cslib.BitString.hypercubeGraph_adj_iff,
    Cslib.BitString.card_dimEdges,
    Cslib.BitString.card_edgeFinset_hypercubeGraph,
    Cslib.BitString.influence_signVal_eq_card_dimBoundaryEdges_div,
    Cslib.BitString.card_boundaryEdges_div_eq_totalInfluence_div
  ]
  scope := "Constructs the undirected Hamming cube graph hypercubeGraph ι (hammingDist x y = 1) \
    and its partition into dimension-i edges dimEdges i (size 2^(|ι|-1)), and proves that \
    Inf_i[f] equals #(dimBoundaryEdges f i) / #(dimEdges i) (Fact 2.14) and the total boundary \
    edge fraction #(boundaryEdges f) / #(edgeFinset) equals I[f] / |ι| (Fact 2.29; at |ι| = 0 \
    both sides are 0 / 0 = 0)."

register_result "odonnell-influence-const-neg" where
  title := "Coordinate and total influences of constants and negated functions"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Example 2.15 and Example 2.30",
      locator := "arXiv:2105.10386v1, §§2.2–2.3, printed pp. 46–47 and 50" }
  ]
  theorems := [
    Cslib.BitString.influence_const,
    Cslib.BitString.influence_neg,
    Cslib.BitString.influence_signVal_not,
    Cslib.BitString.totalInfluence_const,
    Cslib.BitString.totalInfluence_neg,
    Cslib.BitString.totalInfluence_signVal_not
  ]
  scope := "Covers the constant-function and negation invariance identities for coordinate and \
    total influence used in Examples 2.15 (pp. 46–47) and 2.30 (p. 50), pairing with \
    influence_chi/totalInfluence_chi for dictators, negated dictators, parities, and negated \
    parities. Lean extensions beyond the printed Boolean examples: real-valued constant and \
    sign-negation identities (influence_const, totalInfluence_const, influence_neg, \
    totalInfluence_neg) alongside the Boolean negation corollaries (influence_signVal_not, \
    totalInfluence_signVal_not)."

register_result "odonnell-canonical-influence-examples" where
  title := "Coordinate and total influences of thresholds, OR, AND, majority, and extremizers"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Example 2.15 and Example 2.30",
      locator := "arXiv:2105.10386v1, §§2.2–2.3, printed pp. 46–47 and 50" }
  ]
  theorems := [
    Cslib.BitString.influence_signVal_threshold,
    Cslib.BitString.influence_signVal_threshold_one,
    Cslib.BitString.influence_signVal_threshold_self,
    Cslib.BitString.influence_signVal_majority_odd,
    Cslib.BitString.influence_signVal_majority_three,
    Cslib.BitString.totalInfluence_signVal_threshold,
    Cslib.BitString.totalInfluence_signVal_threshold_one,
    Cslib.BitString.totalInfluence_signVal_threshold_self,
    Cslib.BitString.totalInfluence_signVal_le_card,
    Cslib.BitString.totalInfluence_signVal_eq_zero_iff,
    Cslib.BitString.totalInfluence_signVal_eq_card_iff
  ]
  scope := "Covers the printed threshold, OR_n, AND_n, Maj_{2m+1}, Maj_3, and 0 ≤ I[f] ≤ |ι| \
    upper-bound examples of Examples 2.15 (pp. 46–47) and 2.30 (p. 50) (pairing with \
    odonnell-influence-const-neg in InfluenceBasic.lean and totalInfluence_nonneg / \
    influence_chi / totalInfluence_chi in Influence.lean). Lean extensions beyond the printed \
    examples: general threshold formulas Th^n_j (1 ≤ j) and exact converse characterizations of \
    constant minimizers (I[f] = 0) and full-parity maximizers (I[f] = |ι|). Leading asymptotics \
    Inf_i[Maj_{2m+1}] ~ √(2/(πn)) and I[Maj_n] ~ √(2/π) √n live in MajorityPeres.lean (via \
    influence_eq_fourierCoeff_singleton_of_monotone in Monotone.lean) and MajorityInfluence.lean."
