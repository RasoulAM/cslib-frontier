/-
Copyright (c) 2027 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.ResLP.Tseitin

/-!
# Res(LP) symbol size on directly substituted Tseitin CNFs

Records an original lower bound. The proof uses the Kane–Williams restriction method.
-/

register_result "res-lp-and-tseitin-symbols" where
  title := "Superlinear symbol size for DAG Res(LP) on AND-substituted Tseitin CNFs"
  topic := "proof complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Logic.PL.ResLP.Tseitin.exists_symbol_lower_bound
  ]
  scope := "For arbitrarily large graph orders N, a connected bounded-degree expander gives \
    linear-size CNFs of bounded width by AND substitution. For each single charged vertex, \
    every integer-line Res(LP*) refutation costs Ω(N^(3/2) / log³ N) in lines plus nonzero \
    coefficient occurrences, hence also in unary symbols. The empty-line convention costs \
    at most one extra step from a singleton contradiction. Uses the rules of HirschSluch2026 \
    §2.3 and ideas from KaneWilliams2016 §3. No lower bound of this order on line count \
    alone or superpolynomial size claim."
