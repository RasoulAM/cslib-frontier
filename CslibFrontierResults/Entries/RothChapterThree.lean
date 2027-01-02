/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.DoubleErrorDecoding
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryQuadratic
import CslibFrontier.Foundations.FieldTheory.Finite.FrobeniusFixedField

/-!
# Finite fields and double-error correction from Roth's Chapter 3
-/

register_result "double-error-correcting-decoder" where
  title := "Decoder for the double-error-correcting binary alternant code"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Figure 3.1, equation (3.6) and Problem 3.43",
      locator := "Ch. 3, §3.8, pp. 69–71 and p. 89" }
  ]
  theorems := [
    Cslib.Code.doubleErrorDecode_eq_some_iff,
    Cslib.Code.doubleErrorDecode_eq_none_iff
  ]
  corollaries := [
    Cslib.Code.doubleErrorDecode_add,
    Cslib.Code.doubleErrorDecode_eq_none,
    Cslib.Code.sq_add_mul_add_eq_zero_iff_of_cubes
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent source check (Claude Fable 5.2, separate context, \
    not human review) on 2026-12-30 against Roth 2006 (chapter DOI \
    10.1017/CBO9780511808968.004; PDF SHA-256 \
    d6b987bfd3eb70cb06a0b7d47a075789575ff089e287d4a9b4393b94ae0a1c46), pp. 66–71 and 89, at \
    commit 3513f98a3ece. Six-point record: \
    https://github.com/cslib-community/cslib-frontier/pull/24786#issuecomment-8235959540"
  scope := "For distinct nonzero locators in any extension field of GF(2), finite or not, the \
    decoder returns e iff e has weight at most 2 and y−e is a codeword, and it signals a \
    failure iff every codeword is at distance at least 3 from y. The failure statement also \
    allows a zero locator. The source states that up to \
    two errors are corrected and that a failure means at least three errors. The \
    decoder finds the locations by testing every locator, one of the two methods in the \
    source. Operation counts are not covered. Problem 3.43 needs no condition on the locators."

register_result "binary-quadratic-trace-criterion" where
  title := "Roots of quadratic polynomials over finite fields of characteristic two"
  topic := "finite fields"
  sources := [
    { paper := Roth2006, theorem := "Problem 3.42", locator := "Ch. 3, pp. 88–89" }
  ]
  theorems := [
    Cslib.natCard_sq_add_mul_add_eq_zero,
    Cslib.irreducible_X_sq_add_C_mul_X_add_C_iff_trace
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent source check (Claude Fable 5.2, separate context, \
    not human review) on 2026-12-30 against Roth 2006 (chapter DOI \
    10.1017/CBO9780511808968.004; PDF SHA-256 \
    d6b987bfd3eb70cb06a0b7d47a075789575ff089e287d4a9b4393b94ae0a1c46), pp. 64, 70, 83 and \
    88–89, at commit 3513f98a3ece. Six-point record: \
    https://github.com/cslib-community/cslib-frontier/pull/24786#issuecomment-8235959540"
  scope := "Over a finite field of characteristic two and for a ≠ 0, x² + ax + b has two roots \
    if b/a² has trace 0 over GF(2) and none otherwise, and it is irreducible iff that \
    trace is 1. The count for a = 1 gives parts 1 to 4 of the source. For a = 0 \
    the source asks for the number of roots, which is one because squaring is bijective, and \
    Lean states only that the polynomial is reducible. The translation into linear \
    equations over GF(2) is not covered."

register_result "frobenius-roots-extension-field" where
  title := "The roots of x^(q^n) − x form an extension field of degree n"
  topic := "finite fields"
  sources := [
    { paper := Roth2006, theorem := "Proposition 3.16", locator := "Ch. 3, §3.7, p. 66" }
  ]
  theorems := [Cslib.exists_intermediateField_mem_iff_pow_card_pow_eq]
  review := .agentReviewed
  reviewNote := "Independent non-author agent source check (Claude Fable 5.2, separate context, \
    not human review) on 2026-12-30 against Roth 2006 (chapter DOI \
    10.1017/CBO9780511808968.004; PDF SHA-256 \
    d6b987bfd3eb70cb06a0b7d47a075789575ff089e287d4a9b4393b94ae0a1c46), pp. 63–66, at \
    commit 3513f98a3ece. Six-point record: \
    https://github.com/cslib-community/cslib-frontier/pull/24786#issuecomment-8235959540"
  scope := "For a field F with q elements and n ≥ 1, in any extension of F where x^(q^n) − x \
    splits, the roots form an intermediate field of degree n. The source takes a \
    splitting field."
