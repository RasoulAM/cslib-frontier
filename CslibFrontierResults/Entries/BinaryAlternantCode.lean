/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.BinaryAlternantExamples

/-!
# Binary narrow-sense and normalized alternant codes
-/

register_result "binary-narrow-sense-alternant-dimension" where
  title := "Odd checks give the binary narrow-sense alternant dimension bound"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Example 5.5", locator := "Ch. 5, §5.5, p. 160" }
  ]
  theorems := [Cslib.Code.sub_le_finrank_alternantCode_binary_narrow]
  corollaries := [Cslib.Code.mem_alternantCode_binary_narrow_iff]
  review := .agentReviewed
  reviewNote := "Independent non-author agent source check (Codex, roth5_binary_source, \
    separate context) against Roth 2006 (DOI 10.1017/CBO9780511808968.006), p. 148 \
    (5.1), p. 150 (narrow-sense multipliers), pp. 157–158 (subfield subcode and basis \
    expansion), and p. 160 (5.11 and Example 5.5). The check compared both statements \
    and accepted the extensions detailed in scope."
  scope := "For the binary alternant code with narrow-sense parity-check multipliers equal \
    to the locators, the checks at positive odd exponents below D characterize membership. \
    For a finite extension of degree m they give dimension at least n − floor(D/2)m, \
    equivalent to Roth's redundancy bound when D is odd. Both statements also apply to \
    even D and allow repeated and zero locators. D = 0 and D = 1 give the whole space. \
    With distinct nonzero locators, the existing alternant distance theorem gives d ≥ D. \
    The observation following Example 5.5 about the D = 5 code of §3.8 is outside this entry."

register_result "binary-narrow-sense-alternant-distance-two-three" where
  title := "Adding a square check to a narrow-sense GRS code preserves its binary subfield subcode"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 5.24", locator := "Ch. 5, §5.5, p. 174" }
  ]
  theorems := [Cslib.Code.alternantCode_binary_distance_two_eq_three]
  review := .agentReviewed
  reviewNote := "Independent non-author agent source check (Codex, roth5_binary_source, \
    separate context) against Roth 2006 (DOI 10.1017/CBO9780511808968.006), pp. 148, 150 \
    (GRS parameters and narrow-sense multipliers), pp. 157–158 (subfield subcode), and \
    p. 174 (Problem 5.24). The check verified the binary equality, strict extension-field \
    inclusion, and the source parameters."
  scope := "For any N ≥ 3 distinct nonzero locators in an extension of GF(2), the \
    two-row narrow-sense GRS parity-check code is strictly contained in the one-row code. \
    Their binary subfield subcodes are equal, implying Roth's containment under the \
    coordinatewise field embedding. The exact GRS parameters follow from the existing MDS \
    theorem. N ≥ 3 makes the requested distance-three GRS code nonzero. The extension need \
    not be finite."

register_result "binary-normalized-alternant-dimension" where
  title := "One additional parity check gives the binary normalized alternant dimension bound"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Example 5.6", locator := "Ch. 5, §5.5, p. 161" }
  ]
  theorems := [Cslib.Code.sub_le_finrank_alternantCode_binary_normalized]
  corollaries := [Cslib.Code.mem_alternantCode_binary_normalized_iff]
  review := .agentReviewed
  reviewNote := "Independent non-author Codex source check at fadcd64413 against Roth 2006, \
    pp. 148–150, 157–158, and 160–161. The six-point record includes the source edition, \
    accepted extensions, and unchecked items. No human review was performed. \
    https://github.com/cslib-community/cslib-frontier/pull/22793#issuecomment-8099145657"
  scope := "For D ≥ 2, the normalized binary alternant code is the kernel with narrow-sense \
    multipliers at designed distance D − 1 intersected with the even-parity code. This \
    gives dimension at least n − (1 + floor((D − 1)/2)m), equivalent to Roth's bound for \
    even D. Zero is a valid locator in the normalized kernel and models the singly-extended \
    case. At the zero locator the positive-exponent rows vanish, even though Roth excludes \
    zero from narrow-sense GRS locators. The Lean bound also applies to odd D and repeated \
    locators, and to D = 0 and D = 1 where there are no checks. The existing alternant \
    distance bound applies with distinct locators."

register_result "binary-extended-alternant-length-sixty-four" where
  title := "The length-64 extended binary alternant code has dimension at least 36"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Example 5.7", locator := "Ch. 5, §5.5, pp. 161–162" }
  ]
  theorems := [Cslib.Code.binary_extended_alternant_length_sixty_four]
  review := .agentReviewed
  reviewNote := "Independent non-author Codex source check at c705a22c06 against Roth 2006, \
    pp. 148–150, 157–158, and 160–162. The six-point record checks the locator set, retained \
    checks, and rank and distance bounds. No human review was performed. \
    https://github.com/cslib-community/cslib-frontier/pull/22983#issuecomment-8102092719"
  scope := "The normalized code has all 64 elements of GF(64) as locators, including zero. \
    The ninth-power row lies in the roots of X^8 − X and adds at most three constraints, \
    giving dimension at least 36 at designed distance 12. The established alternant \
    distance bound gives minimum distance at least 12. The proof gives a bound on the \
    rank of the check without constructing the expanded binary matrix."
