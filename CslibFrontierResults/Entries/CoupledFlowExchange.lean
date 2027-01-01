/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Exchange
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Majority.Bridge
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Majority.Family
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Majority.Hybrid
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Majority.Zero

/-! # Collected results: hybrid clause exchange versus semantic rounding -/

register_result "coupled-flow-hybrid-exchange" where
  title := "Hybrid clause-exchange lower bounds on regular exact covers of semantic CG rank ≤ 2"
  topic := "proof complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Logic.PL.CoupledFlow.Survives.exchange_size,
    Cslib.Logic.PL.CoupledFlow.coupled_flow_exchange
  ]
  review := .recorded
  scope := "Independent exact-cover application of simultaneous pruning. On N columns, survival at \
    width d ≥ 4r, with every row meeting at most d columns, gives cost at least exp(r²/(2N)) for \
    every natural r. The coupled-flow family yields exp(Ω(N/log² N)) at arbitrarily large \
    lengths. Certificates are formal PC proofs on twins, \
    with one field per publication. Cost counts monomials plus two per publication and one per \
    bit query. No upper bound on the length of a syntactic cutting-planes proof is claimed. \
    This entry does not claim Li's general width characterization."

register_result "coupled-flow-majority-hybrid" where
  title := "Hybrid exchange lower bounds on the majority-w lift of coupled-flow exact covers"
  topic := "proof complexity"
  original := true
  sources := []
  theorems := [Cslib.Logic.PL.CoupledFlow.Majority.coupled_flow_hybrid]
  review := .recorded
  scope := "Independent lift of the coupled-flow-hybrid-exchange setting: each base variable is \
    replaced by 2w + 1 copies, read by majority. A hybrid refutation exchanges clauses in order; \
    each published clause is certified either by twin-variable PCR over any field or by a \
    semantic depth-four refutation over GF(2) whose factors have degree at most w on the lifted \
    cube. Cost counts PCR size, distinct nonzero product functions of a semantic certificate, two \
    per publication and one per bit query. For every w ≥ 1 there are cubic unsatisfiable exact \
    covers of semantic CG rank at most 2 with arbitrarily many columns N whose lift has a hybrid \
    refutation, and every hybrid refutation of size s has \
    2s ≥ exp(N / (2(2w + 1)(10⁹ scale(w)(log₂ N + 2))^(w + 1))). This entry does not claim lower \
    bounds for syntactic cutting planes or for bounded-depth Frege with parity gates."

register_result "coupled-flow-majority-zero" where
  title := "Hybrid exchange lower bound at bottom degree zero on coupled-flow exact covers"
  topic := "proof complexity"
  original := true
  sources := []
  theorems := [Cslib.Logic.PL.CoupledFlow.Majority.coupled_flow_zero]
  review := .recorded
  scope := "The case w = 0 of coupled-flow-majority-hybrid, derived from the unlifted bound of \
    coupled-flow-hybrid-exchange: every hybrid refutation of size s of the one-copy encoding has \
    2s ≥ exp(N / (2(10⁹(log₂ N + 2))²)) on arbitrarily large cubic unsatisfiable exact covers of \
    semantic CG rank at most 2."

register_result "coupled-flow-majority-simultaneous" where
  title := "One coupled-flow base family for hybrid exchange at every bottom degree"
  topic := "proof complexity"
  original := true
  sources := []
  theorems := [Cslib.Logic.PL.CoupledFlow.Majority.simultaneous]
  review := .recorded
  scope := "The base instance is chosen before w: for every N₀ there is one cubic unsatisfiable \
    exact cover of semantic CG rank at most 2 with N ≥ N₀ columns such that, for every w, its \
    (2w + 1)-copy lift has a hybrid refutation and every hybrid refutation of size s has \
    2s ≥ exp(N / (2(2w' + 1)(2 · 10⁹ scale(w)(log₂ N + 2))^(w' + 1))) with w' = max 1 w. The \
    hybrid system is the one of coupled-flow-majority-hybrid."

register_result "coupled-flow-majority-direct" where
  title := "Rank and semantic depth-four bounds on the majority-w lift of a surviving coupled flow"
  topic := "proof complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Logic.PL.CoupledFlow.Majority.flow_rank,
    Cslib.Logic.PL.CoupledFlow.Majority.flow_semantic,
    Cslib.Logic.PL.CoupledFlow.Majority.of_res_xor
  ]
  review := .recorded
  scope := "Bounds for any coupled-flow base that survives at width d, without the exchange game. \
    When every row meets at most d columns and t ≤ d, the number of degree-t supports with at \
    most w copies per block is at most the rank of the degree-t functions on the lift modulo \
    degree-d consequences of the lifted rows. When every row meets at most 3 columns, w ≥ 1, \
    scale(w) r ≤ d and 4r ≤ N, a semantic depth-four refutation over GF(2) of the lifted rows \
    whose factors have degree at most w has at least exp(loss(w) r^(w + 1) / N^w) / 2 distinct \
    nonzero product functions. For w ≥ 1, a resolution-over-parities refutation of size s whose \
    clauses are admissible inputs gives a hybrid certificate of size at most s."
