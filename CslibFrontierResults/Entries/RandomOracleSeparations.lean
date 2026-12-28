/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Oracle.BennettGill

/-! # Separations relative to a random oracle -/

register_result "bennett-gill-random-oracle-separations" where
  title := "Relative to a random oracle, P is strictly inside NP and NP differs from coNP \
    (Bennett–Gill)"
  topic := "relativization"
  sources := [
    { paper := BennettGill1981, theorem := "Theorem 1",
      locator := "SIAM J. Comput. 10(1), p. 99 (statement) and pp. 99-101 (proof)" },
    { paper := AroraBarak07, theorem := "Exercise 3 §7 (the separation of P from NP)",
      locator := "web draft dated 2007-01-08, printed p. 74 (PDF p. 90)" }
  ]
  theorems := [Cslib.Complexity.ae_PWithOracle_ssubset_NPWithOracle,
    Cslib.Complexity.ae_NPWithOracle_ne_coNPWithOracle]
  corollaries := [Cslib.Complexity.ae_bennettGillLanguage_notMem_PWithOracle,
    Cslib.Complexity.ae_bennettGillLanguage_notMem_coNPWithOracle]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    BennettGill1981 SIAM J. Comput. 10(1) scan (SHA-256 484bf893) and AroraBarak07 (SHA-256 \
    da088178): verified BennettGill1981 Theorem 1 (printed p. 99, proof pp. 99-101) and \
    AroraBarak07 Ch. 3 Ex. 7 (printed p. 74, PDF p. 90). Both almost-everywhere separations match \
    Theorem 1 under product uniform oracle measure. Pinned source: Bennett-Gill 1981 SIAM J. \
    Comput. 10(1) pp. 96-113 scan \
    (https://www.cs.cornell.edu/courses/cs682/2006sp/Handouts/BennettGill.pdf, 18 pp., SHA-256 \
    484bf8932e9dd6fb); Arora-Barak 2007-01-08 web draft \
    (https://theory.cs.princeton.edu/complexity/book.pdf, 489 pp., SHA-256 da0881782a35bde6)."
  scope := "The oracle puts each binary word in independently with probability 1/2, and both \
    statements hold for almost every oracle, for languages of bit strings (`encBits`). P and NP \
    relative to an oracle are the polynomial-time oracle deciders and the verifiers with \
    polynomially long certificates. One language witnesses both separations: the strings of \
    length 3n that the oracle produces from some seed of length n; it is in NP and almost surely \
    in neither P nor coNP. The paper's witness is the range of a length-preserving function of the \
    oracle, and its measure argument differs; the two separations are the paper's. Nothing is \
    claimed about any particular oracle."
