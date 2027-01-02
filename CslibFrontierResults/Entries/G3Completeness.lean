/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.G3.Completeness

/-!
# Collected results: the Stockmeyer–Chandra Boolean formula game
-/

register_result "stockmeyer-chandra-g3-logspace-e-complete" where
  title := "The Boolean formula game is E-complete under logspace many-one reductions"
  topic := "complexity classes"
  original := true
  sources := [
    { paper := StockmeyerChandra1979,
      theorem := "Theorem 3.1 and Lemma 3.2",
      locator := "SIAM Journal on Computing 8(2), 1979, p. 159; construction pp. 164–166" }
  ]
  theorems := [
    Cslib.Complexity.G3.logSpaceComplete,
    Cslib.Complexity.G3.reduces_with_length
  ]
  scope := "The native framed encoding gives binary names for the variables and retains both \
    assignment blocks and the initial turn. A move flips one owned variable and leaves the \
    mover's losing formula false. A stuck player loses; infinite play is not a win for I. \
    The reduction consumes encoded instances and streams the game in native multi-tape \
    logarithmic space, with length at most C * (n + 1) * log₂(n + 2) for encoded input length n \
    and a source-language-dependent C. No exact identification with (3.1)–(3.2), behavior on \
    arbitrary malformed words, or sharper solver from Lemma 3.1 is claimed. This entry \
    records the native formulation and leaves the paper's exact size conventions open."
  review := .agentReviewed
  reviewNote := "Independent AI reviewer g3-final-primary-source passed the six-point native-scope \
    source check at audited head 0c923bfc36398f1c690e4243e97762d9e8b542a1: \
    https://github.com/cslib-community/cslib-frontier/pull/25721#issuecomment-8288981362. \
    The registered signatures and native scope are unchanged. This check neither identifies \
    the native encoding with the paper's exact sizing and encoding conventions nor reviews \
    later proof edits."
