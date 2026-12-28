/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.KoiranSequence

/-! # Koiran's zero-avoiding sequence and logarithmic-size arithmetic circuit -/

register_result "koiran-zero-avoiding-sequence" where
  title := "Koiran's zero-avoiding integer sequence and O(1 + k log(D + 2) + log(L + 2)) \
    arithmetic circuit"
  topic := "algebraic complexity"
  sources := [
    { paper := BurgisserCucker2006,
      theorem := "Lemma 4.5 (with the following straight-line program bound)",
      locator := "arXiv:cs/0312007v1, Section 4.2, pp. 16–17" }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.eval_koiranSeq_ne_zero,
    Cslib.Circuits.Arithmetic.eval_koiranSeqCircuit,
    Cslib.Circuits.Arithmetic.size_koiranSeqCircuit_le
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    BurgisserCucker2006 (arXiv:cs/0312007v1, SHA-256 7e1730ce0b8374d6, §4.2 Lemma 4.5 and p. 17 \
    SLP bound, pp. 16-17). Verified eval_koiranSeq_ne_zero, eval_koiranSeqCircuit, \
    size_koiranSeqCircuit_le, and koiranSeq/koiranSeqCircuit definitions across all 6 points. \
    0-indexing, natural-number boundary cases, and omission of Proposition 4.4 quantifier \
    elimination / TM uniformity are accurately stated in scope."
  scope := "Uses 0-indexed coordinates (koiranSeq L D j corresponds to α_{j+1} in Lemma 4.5, \
    which Bürgisser and Cucker attribute to Koiran 1997). Zero-avoidance (eval_koiranSeq_ne_zero) \
    holds for all k, L, D : ℕ (extending the source's positive-integer parameters; for L = 0 the \
    coefficient bound |coeff| < 1 forces h = 0). The division-free, input-free arithmetic circuit \
    koiranSeqCircuit k L D : Circuit (arithSignature Unit) 0 k has 1 as its sole constant symbol, \
    evaluates to koiranSeq L D over every semiring R (eval_koiranSeqCircuit), and has gate count \
    at most 2 + 2 * Nat.log 2 L + 2 * Nat.log 2 (D + 1) + (k - 1) * (2 * Nat.log 2 D + 4) \
    (size_koiranSeqCircuit_le, counting addition, multiplication and constant gates; uniformly \
    O(1 + k log(D + 2) + log(L + 2)), and O(k log D + log L) for D, L ≥ 2; growth is doubly \
    exponential for D ≥ 2 while D = 0 stabilizes). The \
    companion lemma koiranSeq_mem_of_dense_of_sign_determined is only the quantifier-free step in \
    the proof of Proposition 4.4 of the same section; prenex quantifier elimination and uniform \
    Turing-machine circuit generation are not formalized here."
