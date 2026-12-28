/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Exchange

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
