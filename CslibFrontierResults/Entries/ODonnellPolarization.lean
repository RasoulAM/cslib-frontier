/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.Polarization

/-!
# Polarizations (downshifts / two-point rearrangements) on the Boolean cube
-/

register_result "odonnell-polarization" where
  title := "Polarizations (downshifts) preserve expectation and L^p norms, decrease influences, \
    increase noise stability, and yield a monotone rearrangement"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.52",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 65" }
  ]
  theorems := [
    Cslib.BitString.expect_polarize,
    Cslib.BitString.lpNorm_polarize,
    Cslib.BitString.sup'_abs_polarize,
    Cslib.BitString.influence_polarize_le,
    Cslib.BitString.noiseStability_le_noiseStability_polarize,
    Cslib.BitString.polarize_update_true_le_false,
    Cslib.BitString.polarize_update_true_le_false_of,
    Cslib.BitString.antitone_polarizeList_of_forall_mem,
    Cslib.BitString.antitone_monotonize,
    Cslib.BitString.expect_monotonize,
    Cslib.BitString.lpNorm_monotonize,
    Cslib.BitString.sup'_abs_monotonize,
    Cslib.BitString.influence_monotonize_le,
    Cslib.BitString.noiseStability_le_noiseStability_monotonize,
    Cslib.BitString.signVal_monotonizeBool,
    Cslib.BitString.monotone_monotonizeBool
  ]
  scope := "Defines single-coordinate polarization f^{σᵢ} (placing max at x_i = false / +1 and \
    min at x_i = true / -1), iterated polarization polarizeList along any chosen coordinate order, \
    full monotonization f* (using the unspecified enumeration order (univ : Finset ι).toList; \
    polarizeList with antitone_polarizeList_of_forall_mem covers any explicit order such as \
    1, ..., n), and Boolean-valued monotonization (built on BitString.sortAlong / \
    BitString.sortList) commuting with signVal. Proves all parts (a)–(e) over any finite \
    coordinate type ι: (a) expectation, L^p norm (for all p : ℝ), and L^∞ norm \
    (sup'_abs_polarize / sup'_abs_monotonize) preservation; (b) Inf_j[f^{σᵢ}] ≤ Inf_j[f]; (c) \
    Stab_ρ[f] ≤ Stab_ρ[f^{σᵢ}] for 0 ≤ ρ ≤ 1; (d) directional monotonicity and preservation; (e) \
    monotonization f* (antitone on ι → Bool, i.e., monotone in {-1, +1} order, and Monotone for \
    Boolean functions via monotonizeBool) with all of the above properties."
