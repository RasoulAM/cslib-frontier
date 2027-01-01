/-
Copyright (c) 2027 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.ResLP.Quadratic

/-!
# Res(LP) symbol size on directly substituted Tseitin CNFs

The first family uses the Kane–Williams restriction method. The quadratic bound uses
line search on a different family with sixteen parallel copies of each edge.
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

register_result "res-lp-and-tseitin-quadratic" where
  title := "Quadratic symbol size for DAG Res(LP*) on AND-substituted Tseitin CNFs"
  topic := "proof complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Logic.PL.ResLP.Tseitin.exists_quadratic_symbol_lower_bound
  ]
  scope := "For every N ≥ 10^18, a connected expander of maximum nonloop degree 1920 gives \
    bounded-width CNFs with O(N) literal occurrences. At every single charge the integer-line \
    Res(LP*) rules of HirschSluch2026 §2.3 require Ω(N²) in line separators plus nonzero \
    variable occurrences. The proof uses a sixteen-entry Index restriction and real-protocol \
    lifting. This does not give a quadratic line count or a superpolynomial size bound."
