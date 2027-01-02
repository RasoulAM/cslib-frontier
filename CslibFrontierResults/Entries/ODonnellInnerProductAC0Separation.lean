/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.InnerProductLayers

/-!
# Collected results: depth-3 AC⁰ versus threshold-of-parities circuits
-/

register_result "odonnell-depth-three-ac0-ptf-separation" where
  title := "Depth-3 AC⁰ function requiring n^(log n) threshold-of-parities circuit size"
  topic := "circuit complexity"
  sources := [
    { paper := ODonnell2014,
      theorem := "Exercise 5.14",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 135" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.Unbounded.Alternating.exists_depth_three_ptf_size_lower_bound
  ]
  scope := "Formalizes O'Donnell Exercise 5.14 using padded inner product modulo 2 on m = \
    (Nat.clog 2 n)^2 pairs: for all n ≥ 128, paddedInnerProduct m n is computed by a depth-3 \
    alternating circuit (Alternating n 3) of interior size at most n^3, while every \
    threshold-of-parities representation (any nonzero real PTF p over a parity family T, including \
    IsPTFOn T) requires size at least 2^m ≥ n^(Real.logb 2 n)."
