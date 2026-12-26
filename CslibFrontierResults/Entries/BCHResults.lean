/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.BCHExamples
import CslibFrontier.Foundations.FieldTheory.Finite.ExponentSplittingField

/-!
# BCH codes and their redundancy
-/

register_result "binary-bch-length-eighty-five" where
  title := "The length-85 binary BCH code has dimension at least 61 and distance at least seven"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Example 5.8", locator := "Ch. 5, §5.6, p. 163" }
  ]
  theorems := [Cslib.Code.exists_bchCode_binary_length_eighty_five]
  corollaries := [Cslib.finrank_splittingField_X_pow_85_sub_one]
  review := .agentReviewed
  reviewNote := "Independent non-author Codex source check at 253140b43c against Roth 2006, \
    pp. 148, 151–152, 160, and 162–163. The six-point record checks the splitting degree, \
    root order, and code bounds. No human review was performed. \
    https://github.com/cslib-community/cslib-frontier/pull/22972#issuecomment-8101175050"
  scope := "The splitting field of X^85 − 1 over GF(2) has degree eight. An element of order 85 \
    in GF(256) gives the narrow-sense BCH code with designed distance seven. The binary \
    redundancy estimate gives dimension at least 61, and the BCH bound gives distance at \
    least seven. The existing odd-exponent membership and basis-expansion results give \
    the shape of the parity-check matrix. The individual matrix entries are outside this entry."

register_result "bch-code-dimension" where
  title := "BCH construction, excess roots and redundancy bounds"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Examples 8.2–8.3 and equations (8.5)–(8.7)",
      locator := "Ch. 8, §8.1, pp. 243–244 and §8.4, pp. 250–252" }
  ]
  theorems := [
    Cslib.Code.mem_bchCode_iff,
    Cslib.Code.mem_bchCode_iff_map,
    Cslib.Code.mem_bchCode_iff_reedSolomon,
    Cslib.Code.isCyclicSubmodule_bchCode,
    Cslib.Code.le_minDist_bchCode,
    Cslib.Code.finrank_bchCode,
    Cslib.Code.card_excessRoots,
    Cslib.Code.redundancy_bchCode_le,
    Cslib.Code.redundancy_bchCode_binary_narrow,
    Cslib.Code.redundancy_bchCode_binary_normalized
  ]
  review := .agentReviewed
  reviewNote := "Independent agent codex-bch-source-1 (Codex GPT-6, authoring fleet) checked \
    Roth, Introduction to Coding Theory, Cambridge 2006, corrected reprint 2007, pp. 243–244 \
    and 250–252. The comparison includes the scaling convention on pp. 151–152. See \
    https://github.com/brandonweeks/cslib-frontier/commit/5d576091e09fcaef239ac8ef0c75a500b455583a"
  scope := "Roth takes positive n, an element of order n, integer b and 1 ≤ D ≤ n. \
    Lean uses representatives of b modulo n. The cyclic subfield subcode has distance \
    at least D for positive dimension. Lean assigns infinite distance to the zero code. \
    Multiplying the embedded coefficient at i by xᵢ^b / xᵢ, \
    with xᵢ = α^i, tests membership in the unweighted evaluation RS code. The \
    excess-root count equals the dimension loss. Beyond a full period both are zero. \
    For an extension of degree m the redundancy is at most (D - 1)m. The binary \
    bounds are tm for b = 1 and D = 2t + 1, and 1 + (t - 1)m for b = 0 and D = 2t \
    with t positive. Taking Roth's splitting field gives his m. A larger extension \
    can give a weaker numerical bound."

register_result "binary-primitive-alternant-narrow-sense" where
  title := "The binary alternant code with root checks at powers three and four is narrow-sense"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 5.25", locator := "Ch. 5, §5.5, p. 174" }
  ]
  theorems := [Cslib.Code.bchCode_binary_three_three_eq_one_five]
  review := .agentReviewed
  reviewNote := "Independent non-author Codex source check at 9bdb25475a against Roth 2006, \
    pp. 148, 150–152, 157–159, and 174. The record checks the equality and identifies the \
    parameters of both extension-field codes. No human review was performed. \
    https://github.com/cslib-community/cslib-frontier/pull/22971#issuecomment-8101106999"
  scope := "The two-check code from Example 5.4 and the four-check narrow-sense code \
    define the same binary subfield subcode. For Roth's length 15 and a primitive element \
    of GF(16), the narrow-sense extension-field code is the [15,11,5] conventional \
    Reed–Solomon code by the existing parameter theorem. The binary equality holds for \
    any length and any element of an extension of the two-element field."

register_result "binary-primitive-alternant-length-fifteen" where
  title := "The length-15 binary primitive alternant code in Example 5.4 has distance five"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Example 5.4", locator := "Ch. 5, §5.5, p. 159" }
  ]
  theorems := [Cslib.Code.minDist_bchCode_binary_length_fifteen]
  review := .agentReviewed
  reviewNote := "Independent non-author Codex source check at 9bdb25475a against Roth 2006, \
    pp. 157–159 and 174. The record checks the dimension estimate, the exact distance, \
    and the unchecked printed matrix. No human review was performed. \
    https://github.com/cslib-community/cslib-frontier/pull/22971#issuecomment-8101106999"
  scope := "At length 15, an element of order 15 in an extension of the two-element field \
    defines the binary subfield subcode with checks at powers three and four. Its minimum \
    distance is five. The BCH bound supplies the lower bound, and the word supported on \
    coordinates 0, 3, 6, 9 and 12 attains it. In the degree-four source field the existing \
    redundancy estimate gives dimension at least seven, exercised by the GF(16) witness. \
    The printed parity-check matrix in the basis of Example 5.4 is outside this entry."
