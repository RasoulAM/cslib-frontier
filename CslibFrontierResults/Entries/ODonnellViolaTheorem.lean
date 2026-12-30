/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.SmallBias.ViolaLowDegree

/-!
# Collected results: Viola's Theorem for fooling `𝔽₂`-polynomials (constant `9`)
-/

register_result "odonnell-viola-fooling-f2-polynomials" where
  title := "Viola's Theorem: XOR of d small-bias distributions fools degree-d 𝔽₂-polynomials"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := ODonnell2014,
      theorem := "Viola's Theorem (§6.5)",
      locator := "arXiv:2105.10386v1, §6.5, printed pp. 161–163" }
  ]
  theorems := [
    Cslib.BitString.viola_xor_fools_signVal,
    Cslib.BitString.viola_xor_fools_lowDegree
  ]
  scope := "Any d independent ε-biased distributions X : Fin d → PMF (ι → Bool) (0 ≤ ε, including \
    d = 0 where degree-0 polynomials are constant with error 0 and ε > 1; in particular d \
    independent draws from one ε-biased distribution) on a finite cube ι → Bool and every \
    degree-at-most-d 𝔽₂-polynomial p ∈ lowDegree (ZMod 2) ι d. Proves that xorDist X fools the \
    {±1} sign character fun x => signVal (bitEquiv (p x)) within 9 * ε ^ (1 / 2 ^ (d - 1)) \
    (matching O'Donnell's exact leading constant 9 on p. 161) and the {0, 1} readout within \
    (9 / 2) * ε ^ (1 / 2 ^ (d - 1))."
