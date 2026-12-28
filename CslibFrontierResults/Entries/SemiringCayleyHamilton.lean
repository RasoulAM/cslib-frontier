/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Matrix.CharpolyBipolynomial

/-! # Collected results: Cayley–Hamilton over commutative semirings -/

register_result "semiring-cayley-hamilton" where
  title := "Cayley–Hamilton over commutative semirings: a matrix satisfies its characteristic \
    bipolynomial"
  topic := "linear algebra"
  sources := [
    { paper := GondranMinoux2008,
      theorem := "Chapter 2, Theorem 2 (with Definition 4.3.1)",
      locator := "Ch. 2, §4.3 and §6, pp. 60 and 65–68" }
  ]
  theorems := [
    Cslib.ForMathlib.Matrix.aeval_self_charpolyp
  ]
  corollaries := [
    Cslib.ForMathlib.Matrix.charpoly_eq_charpolyp_sub_charpolyp,
    Cslib.ForMathlib.Matrix.charpolyp_map
  ]
  review := .recorded
  scope := "The characteristic bipolynomial (P⁺_A, P⁻_A) of Definition 4.3.1 is \
    (Cslib.ForMathlib.Matrix.charpolyp 1 A, charpolyp (-1) A): the coefficient of λ^(n-q) collects \
    the partial permutations of characteristic ±1 on q points, written as Mathlib's Matrix.detp \
    of sign ±(-1)^q of each principal q × q submatrix, with λ^n in P⁺ only. Theorem 2 is stated \
    for commutative pre-semirings, where the additive neutral element need not be absorbing; here \
    the coefficients form a Mathlib CommSemiring, so 0 is absorbing. The proof is not the \
    source's bijection between path-and-circuit graphs: it transfers Mathlib's \
    Matrix.aeval_self_charpoly over ℤ to the universal matrix with ℕ-coefficient polynomial \
    entries (Mathlib's Matrix.mvPolynomialX), then evaluates."
