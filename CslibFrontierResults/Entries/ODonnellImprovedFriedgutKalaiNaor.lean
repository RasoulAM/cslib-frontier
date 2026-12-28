/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.ImprovedFriedgutKalaiNaor

/-!
# Collected results: quantitative Friedgut–Kalai–Naor bounds
-/

register_result "odonnell-improved-fkn" where
  title := "Improving the Friedgut–Kalai–Naor closeness bound"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Theorem 5.33",
      locator := "arXiv:2105.10386v1, §5.4, printed pp. 129–130" }
  ]
  theorems := [
    Cslib.BitString.hammingDist_xor_div_le_of_le_levelWeight_one_of_close,
    Cslib.BitString.exists_hammingDist_xor_div_le_improved_of_le_levelWeight_one
  ]
  scope := "For W¹[f] ≥ 1 − δ, every literal within uniform Hamming distance Cδ has \
    distance at most δ/4 + 4(Cδ)² max(log₂(1/(Cδ)), 1). This improves the factor 16 and \
    applies directly to the witness from any FKN bound. On a nonempty coordinate type, \
    the existing FKN theorem supplies such a literal with C = 1601. At Cδ = 0 the error \
    term vanishes with totalized division and logarithm."

register_result "odonnell-robust-edge-isoperimetry" where
  title := "Robust edge isoperimetry at volume one half"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.35",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 138" }
  ]
  theorems := [Cslib.BitString.exists_hammingDist_xor_div_le_of_totalInfluence_le]
  scope := "For a balanced Boolean function of total influence at most 1 + δ, some dictator \
    or negated dictator disagrees with it on at most a δ fraction of the cube."

register_result "odonnell-improved-fkn-sharpness" where
  title := "Sharp order of the error term in the improved FKN bound"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.36",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 138" }
  ]
  theorems := [Cslib.BitString.exists_tendsto_zero_levelWeight_one_ge_log]
  scope := "For a positive sequence δ tending to zero, there are Boolean functions on n + 2 \
    bits whose first coefficient equals 1 − δ/2 and whose level-one weight is at least \
    1 − δ + δ² log₂(1/δ)/4. The proof uses δ = 2⁻ⁿ and changes a dictator at one point."
