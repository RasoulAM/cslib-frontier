/-
Copyright (c) 2026 Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.ReedMullerBoosting

/-!
# Reed–Muller agreement boosting and worst-to-average-case self-correction
-/

open Cslib.Code in
register_result "reed-muller-agreement-boosting-lipton" where
  title := "Reed-Muller agreement boosting to Lipton worst-case self-correction"
  topic := "coding theory"
  sources := [
    { paper := GemmellLiptonRubinfeldSudanWigderson1991,
      theorem := "Theorem 1 and Theorem 5",
      locator := "MIT author manuscript, Sec. 1, p. 2; Sec. 2.2.1, p. 4 \
        (STOC 1991 pagination unverified)" },
    { paper := GemmellSudan1992,
      theorem := "Claim 1, Lemma 2, Corollary 3, Theorem 4, and Appendix A (Lemma 6)",
      locator := "MIT author manuscript, Sec. 3, pp. 3–5; App. A, p. 7 \
        (IPL 43(4) pagination unverified)" },
    { paper := SudanTrevisanVadhan2001,
      theorem := "Theorem 29, Theorem 32, Lemma 36, Claim 37, and Claim 38",
      locator := "MIT JCSS manuscript, Sec. 4.3–4.4, pp. 17–20 \
        (JCSS 62(2) pagination unverified)" }
  ]
  theorems := [
    exists_dir_card_bwLineDecode_ne_le,
    exists_dir_bwBoost_to_lipton,
    exists_advice_stvBoost_to_lipton
  ]
  corollaries := [
    bwLineDecode_eq_of_le_lineAgree
  ]
  review := .recorded
  scope := "Non-uniform finite-field oracle model for degree-<= d Reed-Muller codewords in N \
    variables over a finite field F of cardinality q. Composes Berlekamp-Welch unique decoding \
    (historical credit: WelchBerlekamp1986, paywalled/unverified) along a single fixed nonzero \
    direction (bwLineDecode) with Chebyshev random-line sampling and Lipton line interpolation \
    (lagrangeDecode; historical credit: Lipton1991, paywalled/unverified) to boost agreement \
    1/2 + (d + 1)/(2q) + eps (3(d + 1) <= q * eps^2) to error <= q^N / (3(d + 1)) and worst-case \
    2/3-majority recovery at every x. Also composes Sudan-Trevisan-Vadhan local list decoding \
    (lineListDecode) with a single non-uniform advice point (z, p z) to boost agreement at least \
    alpha >= 2D/q (with 2dq < (D + 1)(D + 2) and \
    1/q^N + 4/(q*alpha) + D/(q - 1) <= 1/(3(d + 1))) to the same Lipton worst-case \
    self-correction regime. Bit-level Turing-machine running time for linear-system solving and \
    bivariate root-finding is outside this module."
