/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.SwitchedIndex
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.InequalityExchange
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.DirectExchange
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.SemanticExchange
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.RectanglePruning
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.RectangleTrace
import CslibFrontier.Foundations.BooleanAnalysis.RangeThreshold
import CslibFrontier.Computability.Communication.Lifting.DagLifting.Conditional

/-! # Collected results: clause exchange on switched-index lifts of coupled-flow exact covers -/

register_result "coupled-flow-switched-mixed" where
  title := "Mixed PCR and triangle-DAG clause exchange on switched-index lifts"
  topic := "proof complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Logic.PL.CoupledFlow.SwitchedIndex.coupled_flow_mixed,
    Cslib.Logic.PL.CoupledFlow.SwitchedIndex.coupled_flow_range,
    Cslib.Logic.PL.CoupledFlow.SwitchedIndex.mixed_size
  ]
  review := .recorded
  scope := "Each base column of a coupled-flow exact cover becomes a switched-index block: a \
    selector bit chooses one of two address arrays of b bits and data tables of 2^b bits, and the \
    column is read at the selected address. In mixed clause exchange each published clause has a \
    private certificate, PCR over any field or a binary triangle DAG for the search problem; cost \
    counts one per query and two per publication plus the certificate's monomials or vertices. \
    For cubic covers, with b = 1000 ⌈log₂ N⌉ and t ≥ 3, survival at width d ≥ 4t gives cost at \
    least (4/3)^t. For every r ≥ 1 there are cubic unsatisfiable covers of semantic CG rank at \
    most 2 with r ≤ N ≤ 10^10 r (log₂ N + 2) columns whose lifts have mixed refutations, all \
    of cost at least 2^r. With at most cap interpolation factors per algebraic step the same \
    holds for N ≤ 10^10 r (cap + 1)(log₂ N + 2)."

register_result "coupled-flow-switched-inequalities" where
  title := "Inequality exchange on switched-index lifts of coupled-flow exact covers"
  topic := "proof complexity"
  original := true
  sources := []
  theorems := [Cslib.Logic.PL.CoupledFlow.SwitchedIndex.Inequality.coupled_flow_inequalities]
  review := .recorded
  scope := "Adaptive exchange of inequalities whose algebraic inputs may use any single previous \
    assertion, with budget k; every publication pays for the path, its representation and its \
    certificate. For every k and r ≥ 1 there are cubic unsatisfiable covers of semantic CG rank at \
    most 2 with r ≤ N ≤ 10^10 r (k + 1)(log₂ N + 2) columns whose switched-index lifts have mixed \
    refutations, while every inequality-exchange proof with budget k costs at least 2^r."

register_result "coupled-flow-switched-direct" where
  title := "Direct and conditional network exchange on switched-index lifts"
  topic := "proof complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Logic.PL.CoupledFlow.SwitchedIndex.Direct.coupled_flow_direct,
    Cslib.Logic.PL.CoupledFlow.SwitchedIndex.Direct.size_bound,
    Cslib.Logic.PL.CoupledFlow.SwitchedIndex.Direct.conditional_size_bound
  ]
  review := .recorded
  scope := "Proofs from a public network of triangle comparisons and an equation bank: a query \
    charges both branches plus one, a public triangle one plus its private nodes when justified \
    conditionally, an algebraic publication one plus the monomials of its new lines. With list \
    budget k, b = 1000 ⌈log₂ N⌉ and ⌈log₂ N⌉ ≤ t, survival of a cubic cover at width \
    d ≥ 256 (k + 1) t gives cost at least (4/3)^t, and d ≥ 1536 (k + 1) t does so with \
    conditional justifications. For every k and all large r there are cubic unsatisfiable \
    covers of semantic CG rank at most 2 with r ≤ N ≤ (128 (k + 1) + 1) 10^10 r (log₂ N + 2) \
    columns whose lifts are directly refutable, at cost at least 2^r."

register_result "coupled-flow-switched-export" where
  title := "List-budget separation and guarded imports on switched-index lifts"
  topic := "proof complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Logic.PL.CoupledFlow.SwitchedIndex.Direct.export_separation,
    Cslib.Logic.PL.CoupledFlow.SwitchedIndex.full_fiber_line,
    Cslib.Logic.PL.CoupledFlow.SwitchedIndex.guarded_check_exists,
    Cslib.Logic.PL.CoupledFlow.SwitchedIndex.guarded_certificate_cost
  ]
  review := .recorded
  scope := "On the same lifts, with conditional cuts allowed, every fixed list budget k eventually \
    costs at least 2^r, while budget N admits a refutation of cost at most \
    2^(6018 ⌈log₂ N⌉) < 2^r. Without a threshold requirement, a GF(2) polynomial-calculus line of \
    size polynomial in the trace CNF and degree at most 3 (b + 2) + 1 takes both values above \
    every base assignment, even with all blocks but one fixed. The guarded selector import has \
    a nonempty class of checks and explicit cut certificates. For t ≥ 3 and survival at width \
    d ≥ 4t, every such certificate whose lines have s monomials in total (its PC size) satisfies \
    4^t ≤ (s + m² + 2m + 2) 3^t, where m is the number of clauses of the trace CNF."

register_result "polynomial-reasons-triangle-dags" where
  title := "Triangle-DAG lower bounds from polynomial reasons on dense boxes"
  topic := "proof complexity"
  original := true
  sources := []
  theorems := [Cslib.Logic.PL.PC.Rectangle.two_pow_lt_of_polynomial_reasons]
  review := .recorded
  scope := "Let a CNF on n ≥ 2 variables have a Duplicator strategy for w + 1 pebbles and let \
    1 ≤ q ≤ min(n, w + 1). Suppose that at every position with at most q / 46 pebbles, and on \
    every dense box of the index lift with address length 1000 ⌈log₂ n⌉ consistent with it, each \
    answer of a search relation has a polynomial reason. Then every triangle DAG for that \
    relation has more than 2^(⌈log₂ n⌉ q) nodes."

register_result "tagged-sums-dense-rectangles" where
  title := "Tagged sums of local violations vanish somewhere on dense rectangles"
  topic := "proof complexity"
  original := true
  sources := []
  theorems := [Cslib.Logic.PL.PC.Rectangle.exists_zero_of_tagged_sum]
  review := .recorded
  scope := "Over a field in which every nonzero element is 1, a sum over a finite set of \
    violations, each locally derivable and of low degree, times tags that may depend arbitrarily \
    on the address and have low degree in the table and in the overwritten base bits, takes the \
    value 0 at some point of a dense rectangle, provided the rectangle is large and dense enough \
    and the degrees fit under the degree in which the constant 1 is not derivable."

register_result "threshold-nonzero-sets" where
  title := "Threshold predicates as nonzero sets of low-degree functions"
  topic := "analysis of Boolean functions"
  original := true
  sources := []
  theorems := [Cslib.BitString.card_le_of_threshold_nonzero]
  review := .recorded
  scope := "If the threshold predicate b ≤ Σ_{j ∈ S} w_j on subsets S of a nonempty finite set \
    ι is exactly the nonzero set of a function of degree at most d that takes at most #A nonzero \
    values, and every coordinate is pivotal, then #ι + 1 ≤ (#A + 1) d."

register_result "comparison-score-cutoffs" where
  title := "Few score cutoffs fit every large rectangle inside a comparison"
  topic := "communication complexity"
  original := true
  sources := []
  theorems := [Cslib.Communication.Lifting.Conditional.exists_cutoffs]
  review := .recorded
  scope := "Let a comparison on finite sets X × Y be given by integer scores, true at (x, y) when \
    the score of x is below the score of y, with Y nonempty. For every M ≥ 1 there are 2M + 1 \
    thresholds such that every rectangle P × Q inside the comparison, with P nonempty and \
    |Y| ≤ M |Q|, has a threshold at least every score on P and below the scores of at least half \
    of Q."
