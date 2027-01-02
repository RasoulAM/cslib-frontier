/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.CubeDistortion
import CslibFrontier.Foundations.BooleanAnalysis.FriedgutKalaiNaor
import CslibFrontier.Foundations.BooleanAnalysis.TransitiveSymmetric

/-!
# Transitive-symmetric uniform images, FKN 1-junta extension, and Enflo cube distortion
-/

register_result "odonnell-transitive-symmetric-uniform-image" where
  title := "Uniform coordinate-image probability Pr_{π∼Aut(f)}[π(i) = j] = 1/n"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.47",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 64" }
  ]
  theorems := [
    Cslib.BitString.isPretransitive_aut_iff,
    Cslib.BitString.card_filter_aut_apply_eq,
    Cslib.BitString.expect_aut_apply_eq
  ]
  scope := "For any function f : (ι → Bool) → β whose automorphism group Aut(f) acts transitively \
    on ι, every coordinate image j is hit by |Aut(f)| / |ι| automorphisms mapping i to j, so \
    Pr_{π∼Aut(f)}[π(i) = j] = 1 / |ι|."

register_result "odonnell-fkn-one-junta" where
  title := "FKN extension: W^{≤1}[f] ≥ 1 - δ implies O(δ)-closeness to a 1-junta"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.49",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 65" }
  ]
  theorems := [
    Cslib.BitString.exists_hammingDist_const_or_xor_div_le_of_le_levelWeight_zero_add_one,
    Cslib.BitString.exists_dependsOn_card_le_one_hammingDist_div_le_of_le_levelWeight_zero_add_one
  ]
  scope := "For every Boolean function f on a finite cube (including empty ι) and every δ : ℝ with \
    W^0[f] + W^1[f] ≥ 1 - δ, f is 1601 δ-close in relative Hamming distance to a constant or \
    dictator/negated dictator (hence a 1-junta, DependsOn h S with #S ≤ 1)."

register_result "odonnell-enflo-cube-distortion" where
  title := "Enflo's √n distortion lower bound and matching embedding for the discrete cube into ℓ₂"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.53",
      locator := "arXiv:2105.10386v1, §2.6, printed pp. 65–66" }
  ]
  theorems := [
    Cslib.BitString.expect_oddPart_sq_le_totalInfluence,
    Cslib.BitString.expect_sub_comp_not_sq_le_sum_expect_sub_update_sq,
    Cslib.BitString.sqrt_card_le_of_cube_l2_embedding,
    Cslib.BitString.exists_cube_l2_embedding_sqrt_card
  ]
  scope := "Proves (a) ‖f^odd‖₂² ≤ I[f] and 𝔼[(f(x) − f(−x))²] ≤ ∑_i 𝔼[(f(x) − f(x^{⊕i}))²] for \
    all real f; (b) any non-contracting map F : (ι → Bool) → (κ → ℝ) on a nonempty n-cube with \
    expansion at most D satisfies √n ≤ D; and (c) existence of a √n-distortion embedding \
    F : (ι → Bool) → Fin |ι| → ℝ (witnessed in the proof by the rescaled coordinate map)."
