/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomonMDS

/-!
# Generalized Reed–Solomon codes are MDS, and their duals are GRS codes
-/

register_result "grs-codes-are-mds" where
  title := "Generalized Reed–Solomon codes are MDS"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Proposition 5.1", locator := "Ch. 5, §5.1.1, p. 148" }
  ]
  theorems := [Cslib.Code.finrank_minDist_parityCheckCode_grsParityCheck]
  corollaries := [Cslib.Code.parityCheckCode_grsParityCheck]
  review := .agentReviewed
  reviewNote := "Agent source check (Claude Fable 5.2, fable-reviewer-113, non-author, \
    separate context; \
    not human review) at 73514d0ff7, against Roth 2006 (DOI 10.1017/CBO9780511808968): pp. \
    148 ((5.1), Proposition 5.1, column-scaling remark), 94–95 (Proposition 4.2), 150–151 \
    ((5.3)). Deviations: any field, locators not required nonzero, 1 ≤ k explicit, dimension \
    proved. Statements unchanged since; later commits only edit docstrings. \
    https://github.com/cslib-community/cslib-frontier/pull/22375#issuecomment-8062591847"
  scope := "For distinct code locators α₁, …, αₙ in a field F (Roth: GF(q)), nonzero column \
    multipliers v₁, …, vₙ and 1 ≤ k ≤ n, the code with Roth's canonical parity-check \
    matrix (5.1), rows (v_i α_i^j)_i for j < n − k, has dimension k and minimum distance \
    n − k + 1. Roth also takes the locators nonzero; that is not needed. The \
    accompanying theorem identifies this code with the evaluation code {(v_i' p(α_i))_i \
    : deg p < k}, v_i' = w_i / v_i with w the barycentric weights."

register_result "cauchy-systematic-grs-generator" where
  title := "Scaled Cauchy blocks generate finite-locator systematic GRS codes"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 5.9(1)", locator := "Ch. 5, Problems, p. 168" }
  ]
  theorems := [Cslib.Code.exists_generalizedReedSolomon_eq_cauchy_systematic,
    Cslib.Code.exists_cauchy_block_of_generalizedReedSolomon_systematic]
  review := .agentReviewed
  reviewNote := "Independent six-point source check by codex-roth-source-review at 6695dfa41501.\
    Problem 5.9(1), p. 168, finite-locator clause. Source relation uses [I|A] and\
    entries (ηⱼ₊ₖ/ηᵢ)/(αⱼ₊ₖ−αᵢ)."
  scope := "Adjoining the scaled Cauchy block to the identity gives a GRS generator, and the \
    non-information block of a systematic GRS generator conversely has the scaled Cauchy form. \
    The statements specialize to Roth's finite field and distinct finite locators, with zero \
    available in the singly extended case. They also allow arbitrary fields, repeated parity \
    locators, and empty blocks. The case with infinity outside the information set is \
    recorded separately."

register_result "grs-systematic-generator-entries" where
  title := "Systematic GRS generator rows have scaled Cauchy entries"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 5.8",
      locator := "Ch. 5, Problems, pp. 167–168" }
  ]
  theorems := [Cslib.Code.generalizedReedSolomon_systematic_row_eq_prod]
  corollaries := [Cslib.Code.generalizedReedSolomon_systematic_row_eq_cauchy,
    Cslib.Code.generalizedReedSolomon_systematic_row_infinity]
  review := .agentReviewed
  reviewNote := "Independent non-author Codex source check at e6789be572 with a delta check \
    at d6c954ac97 against Roth 2006, pp. 150–151, 163–164, and 166–168. The record checks \
    the weighted evaluation convention and the finite and infinity formulas. \
    No human review was performed. \
    https://github.com/cslib-community/cslib-frontier/pull/23001#issuecomment-8103429525"
  scope := "A row of the evaluation GRS code has a single unit coordinate on the designated \
    information set. Its entries are the corresponding Lagrange basis values scaled by \
    the ratio of column multipliers. Away from the pivot locator this gives the source's \
    scaled Cauchy formula. For an appended infinity coordinate given by η times the \
    coefficient of X^(k−1), the last entry is η divided by the product of the pivot \
    multiplier and the pivot nodal denominator. The information coordinates may form any \
    embedding, and their locators must be distinct and multipliers nonzero."

register_result "grs-dual-is-grs" where
  title := "The dual of a generalized Reed–Solomon code is a GRS code on the same locators"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Proposition 5.2", locator := "Ch. 5, §5.1.1, pp. 148–149" }
  ]
  theorems := [Cslib.Code.orthogonal_generalizedReedSolomon]
  corollaries := [Cslib.Code.parityCheckCode_grsParityCheck]
  review := .agentReviewed
  reviewNote := "Agent source check (Claude Fable 5.2, fable-reviewer-113, non-author, \
    separate context; \
    not human review) at 73514d0ff7, against Roth 2006 (DOI 10.1017/CBO9780511808968): pp. \
    148 (Proposition 5.2), 149 (proof, (5.2)), 150 (Example 5.1, (5.3)). Deviations: \
    evaluation form with parity-check conversion, explicit multipliers w/v (Roth: existence; \
    agree with Example 5.1 up to −1), k = n included, any field. Statements unchanged since; \
    later commits only edit docstrings. \
    https://github.com/cslib-community/cslib-frontier/pull/22375#issuecomment-8062592174"
  scope := "For distinct code locators α₁, …, αₙ, nonzero column multipliers v₁, …, vₙ and k ≤ \
    n, the dual (under the standard dot product) of the GRS code {(v_i p(α_i))_i : deg p \
    < k} is the GRS code {(v_i' p(α_i))_i : deg p < n − k} on the same locators, with \
    v_i' = w_i / v_i and w_i = ∏_{j ≠ i} (α_i − α_j)⁻¹. Roth states that the dual is a \
    GRS code on the same locators for k < n; here the multipliers are explicit and k = n \
    is included (the dual is zero). Roth's GRS code is the parity-check code (5.1); the \
    accompanying theorem converts it to evaluation form. Roth works over GF(q); any \
    field is allowed here."

register_result "primitive-grs-dual-multipliers" where
  title := "The dual of a primitive GRS code has parity-check multipliers αᵢ / vᵢ"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Example 5.1", locator := "Ch. 5, §5.1.1, p. 150" }
  ]
  theorems := [Cslib.Code.orthogonal_grsParityCheck_primitive]
  review := .agentReviewed
  reviewNote := "Independent non-author Codex source check at 927fa353c9, with a delta check \
    at afdebfb471, against Roth 2006, pp. 148–150. The six-point record covers the parity-check \
    convention, the multiplier formula, and the extra boundary case. No human review \
    was performed. \
    https://github.com/cslib-community/cslib-frontier/pull/22982#issuecomment-8102092705"
  scope := "For a code using all nonzero elements of a finite field as distinct locators \
    αᵢ and nonzero parity-check multipliers vᵢ, the dual is the primitive GRS code with \
    parity-check multipliers αᵢ / vᵢ. Its parity-check matrix has k rows, where the original \
    matrix has N − k rows. Roth states duality for k < N. For k ≥ N, the original has no \
    checks and both descriptions of its dual are zero. In the normalized case vᵢ = 1, this \
    gives the narrow-sense dual."

register_result "singly-extended-normalized-grs-dual" where
  title := "The dual of a normalized singly extended primitive GRS code is of the same form"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 5.1", locator := "Ch. 5, Problems, p. 163" }
  ]
  theorems := [Cslib.Code.orthogonal_grsParityCheck_fullField]
  review := .agentReviewed
  reviewNote := "Independent six-point source check by codex-roth-source-review at 6695dfa41501.\
    Problem 5.1, p. 163, with the singly extended primitive convention on p. 150.\
    Source relation [q,k] ↦ [q,q−k] under duality."
  scope := "The locators enumerate the whole finite field, including zero. The dual swaps \
    the number of parity-check rows from q − k to k with all column multipliers equal to one. \
    The statement also covers k at or above the length, when the dual is zero."
