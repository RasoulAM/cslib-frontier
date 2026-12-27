/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.DepthReduction

/-!
# Collected results: depth reduction of alternating circuits
-/

register_result "odonnell-alternating-depth-reduction" where
  title := "Decision tree collapse of alternating circuits under independent restrictions"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Lemma 4.28",
      locator := "arXiv:2105.10386v1, §4.5, printed pp. 104–106" }
  ]
  theorems := [Cslib.Circuits.Boolean.Unbounded.Alternating.rpProb_complexity_ge_le]
  scope := "For an alternating layered circuit of depth d ≥ 2 with s interior gates and \
    maximum bottom fan-in w, take 0 < ε ≤ 1 and ℓ = log₂(2s/ε). Under \
    independent restrictions with free probability (1/(10w)) (1/(10ℓ))^(d−2), the \
    probability of decision tree complexity at least log₂(2/ε) is at most ε. With \
    zero size or width the event is empty, including under totalized division."
