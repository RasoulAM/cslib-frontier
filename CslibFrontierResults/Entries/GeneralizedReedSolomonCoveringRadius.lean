/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomonCoveringRadius

/-!
# Covering radius of generalized Reed–Solomon codes
-/

register_result "generalized-reed-solomon-covering-radius" where
  title := "The covering radius of a generalized Reed–Solomon code is its redundancy"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 5.5", locator := "Ch. 5, Problems, pp. 165–166" }
  ]
  theorems := [Cslib.Code.generalizedReedSolomon_lt_succ,
    Cslib.Code.le_hammingDist_of_mem_generalizedReedSolomon,
    Cslib.Code.hammingCoveringRadius_generalizedReedSolomon]
  corollaries := [Cslib.Code.exists_mem_generalizedReedSolomon_hammingDist_le]
  review := .agentReviewed
  reviewNote := "Independent six-point source check by codex-roth-source-review at 6695dfa41501.\
    Problem 5.5(1–3), pp. 165–166. Source relations include strict containment in\
    an [n,k+1,d−1] GRS code and covering radius d−1."
  scope := "For distinct locators and nonzero weights, increasing k below the length strictly \
    enlarges the code. The new dimension k + 1 and distance n − k follow from \
    finrank_generalizedReedSolomon, minDist_generalizedReedSolomon, finrank_reedSolomon, and \
    minDist_reedSolomon. The weighted evaluation of X^k has distance at least n − k from every \
    codeword, and interpolation attains the upper bound n − k on distance to the code. This \
    specializes to Roth's finite field, nonzero locators and 1 < k < n, where n − k = d − 1. \
    Lean allows the zero locator, arbitrary fields and all k in the radius formula. For k at \
    or above the length the radius is zero."
