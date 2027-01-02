/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Selective.PositiveTuring

/-!
# Collected results: the positive adaptive collapse for P-selective languages
-/

register_result "psel-positive-turing-one-query" where
  title := "Positive adaptive reductions to P-selective binary languages need at most one query"
  topic := "complexity classes"
  sources := [
    { paper := BuhrmanTorenvlietVanEmdeBoas1995,
      theorem := "Theorem 1, proof (zero-or-one-query form, qualified many-one conversion, \
        and downward closure)",
      locator := "Author-hosted revision dated February 1, 1995, §3 pp. 2–5 \
        (manuscript pagination)" },
    { paper := Eisenstat2005,
      theorem := "Theorem 4 (positive adaptive to at most one query)",
      locator := "Rochester CS TR-2005-883, October 5, 2005 (retyped PDF dated November 22, \
        2011), definitions p. 2 and Theorem 4 with proof p. 3" }
  ]
  theorems := [
    Cslib.Complexity.PolyTimePositiveTuringReducible.exists_one_query,
    Cslib.Complexity.PolyTimePositiveTuringReducible.polyTimeReducible_of_nontrivial,
    Cslib.Complexity.PolyTimePositiveTuringReducible.mem_PSel
  ]
  corollaries := [
    Cslib.Complexity.PolyTimePositiveTuringReducible.mem_PWithOracleQueries
  ]
  scope := "Deterministic binary language oracles furnish exact one-bit replies. One native \
    multi-tape certificate supplies a polynomial clock for the same program for every oracle, \
    and positivity means monotone acceptance under every inclusion of oracle languages. The \
    constructed oracle program is positive and makes at most one request under every oracle; \
    its acceptance agrees with the original on the target oracle B. There is no nontriviality \
    premise for this collapse or for downward closure of P-selectivity. The binary many-one \
    corollary follows the qualified conversion in the proof of the 1995 revision, not its \
    unqualified theorem sentence: a member and a nonmember of B replace direct decisions. \
    Particular pairs with a trivial target can still have a many-one reduction. The 1993 \
    journal publication is credited historically, not as the inspected edition. The formal \
    proof uses Eisenstat's nested selector-upper simulation."
  review := .agentReviewed
  reviewNote := "Agent source check by zoo-positive-selective-source at \
    1b5d200cda4f1950f8acb5f75600fa0e7be35679 against the 1 February 1995 author-hosted revision \
    by Buhrman–Torenvliet–van Emde Boas (Theorem 1 proof) and Eisenstat's TR-2005-883 \
    (5 October 2005, retyped 22 November 2011; Theorem 4): \
    https://github.com/cslib-community/cslib-frontier/pull/25137#issuecomment-8261865961"
