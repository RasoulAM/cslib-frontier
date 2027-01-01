/-
Copyright (c) 2027 David Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.RelaxedError

/-! # Error amplification and robustness of BPP -/

register_result "vadhan-bpp-error-amplification" where
  title := "Vadhan: BPP error amplification and robustness"
  topic := "randomized complexity"
  sources := [
    { paper := Vadhan2012, theorem := "Proposition 2.22",
      locator := "December 2012 published PDF, §2.2.3, printed p. 23 (PDF p. 26)" }
  ]
  theorems := [
    Cslib.Complexity.BPPWithError_subset_BPP,
    Cslib.Complexity.BPPWithError_eq_BPP
  ]
  corollaries := [Cslib.Complexity.mem_BPP_iff_forall_decidesWithErrorExponent]
  review := .agentReviewed
  reviewNote := "Independent source check by vadhan-222-source-check at 7bcee7f990, recorded in \
    https://github.com/cslib-community/cslib-frontier/blob/main/results/vadhan-2012.md#chapter-2-the-power-of-randomness"
  scope := "The three declarations together give the language-class equivalence in the \
    polynomial-time verifier model with uniform polynomial-length fair-bit strings. For every \
    natural-coefficient polynomial p, the exponential-error direction allows a different \
    verifier with error at most 2^(-p(n)). For the weak-error direction, the inclusion allows a \
    positive q(n) and error at most 1/2 - 1/q(n) at all sufficiently large encoded lengths, using \
    strict majority of 2q(n)^2 independent runs and a finite table for short inputs. The converse \
    follows from the equality at q = 6. This is the class equivalence, not the source's \
    particular single-stage repetition bound."
