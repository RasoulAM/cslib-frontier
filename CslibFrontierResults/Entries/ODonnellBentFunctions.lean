/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.Bent

/-!
# Collected results: bent Boolean functions and Rothaus's degree bound (O'Donnell §6.3, §6.6)
-/

register_result "odonnell-bent-functions" where
  title := "Bent Boolean functions: closure properties, Maiorana–McFarland family, and duality"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Definition 6.26, Propositions 6.27–6.29, Exercises 6.17–6.18",
      locator := "arXiv:2105.10386v1, §6.3, printed pp. 151–152, and §6.6, printed p. 165" }
  ]
  theorems := [
    Cslib.BitString.IsBent.even_card,
    Cslib.BitString.IsBent.isFourierRegular,
    Cslib.BitString.isBent_dotProduct_fstBits_sndBits,
    Cslib.BitString.IsBent.sum_xor,
    Cslib.BitString.IsBent.xor_affine,
    Cslib.BitString.IsBent.comp_units_mulVec,
    Cslib.BitString.IsBent.comp_units_mulVec_add,
    Cslib.BitString.isBent_maioranaMcFarland,
    Cslib.BitString.isBent_maioranaMcFarland_id,
    Cslib.BitString.isBent_dotProduct_perm_xor,
    Cslib.BitString.IsBent.signVal_bentDual,
    Cslib.BitString.IsBent.fourierCoeff_signVal_bentDual,
    Cslib.BitString.IsBent.isBent_bentDual,
    Cslib.BitString.IsBent.bentDual_bentDual
  ]
  scope := "Bent Boolean functions f : (ι → Bool) → Bool over any finite coordinate type ι in the \
    Cslib.BitString real-Fourier framework (Definition 6.26: |F̂(S)| = 2^(-|ι|/2) for all S, \
    forcing |ι| to be even). Adds direct-sum closure on ι ⊕ κ (Proposition 6.27), invariance \
    under negation, character twists, and invertible linear/affine maps M ∈ GL(ι, 𝔽₂) \
    (Proposition 6.28), IsFourierRegular, and isBent_dotProduct_fstBits_sndBits, alongside \
    BitString encodings of the Maiorana–McFarland / generalized Maiorana–McFarland families \
    (Proposition 6.29, Exercise 6.18) and bent duality (Exercise 6.17). Note: \
    Cslib.BooleanAnalysis.DicksonBent (DicksonSloaneBerlekampAndBent/) separately formalizes bent \
    functions on (Fin n → ZMod 2) → ZMod 2 via integer Walsh sums under assert_not_exists Real \
    (including the full iff exists_isBent_iff_even, whose necessity half is even_card here, plus \
    isBent_bentDual_and_involutive and isBent_and_dual_maioranaMcFarland)."

register_result "odonnell-rothaus-bent-degree-bound" where
  title := "Rothaus's bound: bent functions on n > 2 bits have 𝔽₂-degree at most n / 2"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 6.13",
      locator := "arXiv:2105.10386v1, §6.6, printed p. 165" }
  ]
  theorems := [
    Cslib.BitString.IsBent.totalDegree_bitVal_le_half
  ]
  scope := "For every bent Boolean function f : (ι → Bool) → Bool on a finite coordinate type ι \
    with 2 < |ι|, totalDegree (fun x => bitVal R (f x)) ≤ |ι| / 2 over every commutative ring R \
    of characteristic two (including ZMod 2). Note: Cslib.BooleanAnalysis.DicksonBent \
    (DicksonSloaneBerlekampAndBent/BentDuality.lean) proves the two-sided bound \
    2 ≤ boolAlgDeg f ∧ boolAlgDeg f ≤ k (boolAlgDeg_le_of_isBent) in the Real-free \
    (Fin (2 * k) → ZMod 2) → ZMod 2 encoding; this entry provides the upper-bound half natively \
    in Cslib.BitString and generalized to any characteristic-two commutative ring R."
