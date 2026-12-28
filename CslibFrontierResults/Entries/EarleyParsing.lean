/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.Parsing.Earley

/-! # Collected results: Parsing schemata, CYK compatibility, and Earley recognition -/

register_result "earley-parsing-schema" where
  title := "Earley recognition and derivation from CYK via parsing schemata"
  topic := "algorithms"
  sources := [
    { paper := Earley1970,
      theorem := "Section 4 (The Recognizer, k = 0 lookahead, and general CFG correctness)",
      locator := "CACM 13(2), 1970, Section 4, pp. 97-98 (PDF pp. 4-5; SHA-256 cfcafaea)" },
    { paper := SikkelNijholt1997,
      theorem := "Examples 2.1-2.3 (CYK, buE, Earley), Example 4.1 (CYK ->_gen buE), Definition \
        5.3, Proposition 5.4 (buE ->_df Earley), Proposition 5.11",
      locator := "Author preprint Sikkel96parsing.pdf (To appear in Handbook of Formal Languages \
        Vol. II, Springer 1997; SHA-256 1ddd695d): pp. 8-10, 15-16, 21, 23" }
  ]
  theorems := [
    Cslib.Algorithms.Lean.Parsing.language_earleySchema,
    Cslib.Algorithms.Lean.Parsing.derivable_earley_dotted_iff,
    Cslib.Algorithms.Lean.Parsing.isFiltering_earleySchema_buEarleySchema,
    Cslib.Algorithms.Lean.Parsing.simulates_cykSchema_buEarleySchema
  ]
  corollaries := [
    Cslib.Algorithms.Lean.Parsing.language_buEarleySchema,
    Cslib.Algorithms.Lean.Parsing.mem_earleyChart_iff_derivable,
    Cslib.Algorithms.Lean.Parsing.earleyRecognize_eq_true_iff,
    Cslib.Algorithms.Lean.Parsing.recognizes_earleySchema_iff_cyk
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Earley (1970) \
    CACM 13(2) Section 4 pp. 97-98 (unitn mirror PDF, SHA-256 cfcafaea) and Sikkel and Nijholt \
    (1997) author preprint Sikkel96parsing.pdf (Twente RIS, SHA-256 1ddd695d) Examples 2.1-2.3 \
    (pp. 8-10), Example 4.1 (pp. 15-16), Definition 5.3 and Proposition 5.4 (p. 21), and \
    Proposition 5.11 (p. 23). All eight theorems and corollaries match the sources \
    (recognition/chart correctness only, no O(n^3) RAM bound; published Springer pp. 61-100 \
    pagination not inspected)."
  scope := "Proves exact dotted-item invariance (derivable_earley_dotted_iff) and language \
    correctness (language_earleySchema) for the canonical Earley parsing schema on arbitrary \
    ContextFreeGrammar instances (including nullable, left-recursive, and cyclic rules), the \
    top-down filtering relation from bottom-up Earley (isFiltering_earleySchema_buEarleySchema), \
    the CYK-to-bottom-up-Earley simulation on ChomskyNormalFormGrammar \
    (simulates_cykSchema_buEarleySchema), and termination and exactness of the computable finite \
    chart recognizer (mem_earleyChart_iff_derivable, earleyRecognize_eq_true_iff)."
