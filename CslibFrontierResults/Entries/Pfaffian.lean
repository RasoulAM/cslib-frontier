/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Pfaffian

/-! # Collected results: Pfaffian of an alternating matrix and Cayley's identity -/

register_result "cayley-pfaffian-sq" where
  title := "Cayley: the square of the Pfaffian of an alternating matrix equals its determinant"
  topic := "matrix analysis"
  sources := [
    { paper := Cayley1849,
      theorem := "Unnumbered theorem on even skew-symmetric determinants (ce determinant se reduit \
        a [12...n]^2), with Pfaffian expansion and alternating sign rule",
      locator := "J. Reine Angew. Math. 38 (1849), pp. 93-95 (conditions (2.) p. 93, expansion and \
        sign rule p. 94, theorem p. 95)" }
  ]
  theorems := [Cslib.ForMathlib.Matrix.pfaffian_sq]
  corollaries := [
    Cslib.ForMathlib.Matrix.pfaffian_stdSkew,
    Cslib.ForMathlib.Matrix.pfaffian_submatrix_perm
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Cayley1849 (J. \
    Reine Angew. Math. 38:93-96, 1849, Internet Archive public-domain scan, SHA-256 ef22d132): \
    verified pfaffian (via Wick expansion), pfaffian_sq, pfaffian_submatrix_perm, and \
    pfaffian_stdSkew match Cayley1849 conditions (2.) (p. 93), Pfaffian expansion and alternating \
    sign rule (p. 94), and main theorem (p. 95) on all 6 points."
  scope := "For every commutative ring R (including characteristic 2), every m : ℕ, and every \
    alternating matrix A : Matrix (Fin (2 * m)) (Fin (2 * m)) R satisfying Aᵀ = -A and \
    ∀ i, A i i = 0, proves pfaffian A ^ 2 = A.det where Cslib.ForMathlib.Matrix.pfaffian is \
    defined directly on the Wick expansion Cslib.Pfaffian.wick along List.finRange (2 * m). Also \
    proves pfaffian (Cslib.ForMathlib.Matrix.stdSkew m) = 1 and congruent permutation scaling \
    Cslib.ForMathlib.Matrix.pfaffian_submatrix_perm."
