/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.IrregularMooreBound

/-! # Alon–Hoory–Linial Moore bound for irregular graphs -/

register_result "alon-hoory-linial-irregular-moore-bound" where
  title := "Alon–Hoory–Linial Moore bound for irregular graphs"
  topic := "graph theory"
  sources := [
    { paper := AlonHooryLinial2002, theorem := "Theorem 1",
      locator := "author manuscript ahl1.pdf, pp. 1-2 (proof on pp. 2-4)" }
  ]
  theorems := [
    Cslib.ForMathlib.SimpleGraph.mooreBound_le_card_of_le_egirth,
    Cslib.ForMathlib.SimpleGraph.mooreBound_girth_le_card
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    AlonHooryLinial2002 author manuscript ahl1.pdf \
    (https://web.math.princeton.edu/~nalon/PDFS/ahl1.pdf, Feb 22 2002, SHA-256 0c7e9530c489719d), \
    pp. 1-2 (Theorem 1; proof pp. 2-4): mooreBound matches n_0(d, g) and both theorems match \
    Theorem 1 for odd and even girth, with Note 3 out of scope. Journal pagination pp. 53-54 was \
    not separately inspected."
  scope := "Applies to every finite simple graph G : SimpleGraph V over [Fintype V] with \
    [DecidableRel G.Adj], every real threshold d ≥ 2 with average degree \
    (∑ v, G.degree v) / |V| ≥ d, and every girth bound g : ℕ with (g : ℕ∞) ≤ G.egirth \
    (covering both odd g = 2r + 1 and even g = 2r, as well as the direct specialization g = \
    G.girth without a separate acyclicity or nonemptiness hypothesis). The sharper \
    degree-sequence bound n₀(Λ + 1, g) noted in Note 3 is not exported separately."
