/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Addition

/-!
# Collected results: directional derivatives and translate differences in characteristic two
-/

register_result "odonnell-f2-directional-derivative" where
  title := "Directional derivatives and translate differences lower F2-degree"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Definition 6.48, Fact 6.49, Proposition 6.50",
      locator := "arXiv:2105.10386v1, §6.5, printed pp. 161–162" }
  ]
  theorems := [
    Cslib.BitString.add_comp_add_mem_lowDegree,
    Cslib.BitString.sub_comp_add_mem_lowDegree
  ]
  scope := "Formalizes O'Donnell Definition 6.48, Fact 6.49, and Proposition 6.50 over any \
    commutative ring of characteristic two (in particular F_2 = ZMod 2): the directional \
    derivative x ↦ f x + f (x + y) and any translate difference x ↦ f (x + y) - f (x + y') map \
    lowDegree K ι D into lowDegree K ι (D - 1)."
