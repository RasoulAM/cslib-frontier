/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Algebra.Polynomial.Bivariate
import CslibFrontier.Foundations.Data.Code.GuruswamiSudanRadius
import CslibFrontier.Foundations.Data.Code.HammingListDecoding
import CslibFrontier.Foundations.Data.Code.KoetterVardy
import CslibFrontier.Foundations.Data.Code.KoetterVardyJohnson
import CslibFrontier.Foundations.Data.Code.KoetterVardyRadius
import CslibFrontier.Foundations.Data.Code.WelchBerlekamp

/-!
# List decoding in Roth’s Chapter 9

The list decoders of Sudan, Guruswami–Sudan and Koetter–Vardy for a fixed list size, their decoding
radii, and the bound on the list size of an arbitrary code.
-/

register_result "roth-koetter-vardy-list-decoder" where
  title := "Sudan, Guruswami–Sudan and Koetter–Vardy decoding with a fixed list size"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Lemmas 9.2, 9.3 and 9.5–9.8, Figures 9.1, 9.2 and 9.4, and \
        Problems 9.3(1) and 9.4",
      locator := "Ch. 9, §§9.3–9.6, pp. 269–283, and Problems, pp. 291–292" }
  ]
  theorems := [
    Cslib.Code.GuruswamiSudan.exists_hardMult_interpolant_forall_mem_roots,
    Cslib.Code.GuruswamiSudan.exists_isWeightedInterpolant_natDegree_le,
    Cslib.Code.GuruswamiSudan.exists_isWeightedInterpolant_hardMult,
    Cslib.Code.GuruswamiSudan.X_sub_C_dvd_of_hardMult]
  corollaries := [
    Cslib.Code.kvRadius_one_zero,
    Cslib.Code.WelchBerlekamp.interpolates_iff_exists_isFeasible,
    Cslib.ForMathlib.Polynomial.Bivariate.exists_natDegree_add_le_of_isRoot]
  review := .agentReviewed
  reviewNote := "Six-point source check on 2027-01-01 by separate Claude Fable 5.2 agent \
    sessions, not the author (0 human reviews). Read Roth (2006), chapter 9 (DOI \
    10.1017/CBO9780511808968.010; PDF SHA-256 \
    8ed358c56e5b329ad71e0c432e2da742f1e9ede825add25a7f454b870d1150ca), \
    printed pp. 269–285, 291–292. \
    The statements are those of commit 023cfd9573a3. \
    Compared the decoder, its lemmas and the corollaries with the source, and recomputed \
    Example 9.2. \
    https://github.com/cslib-community/cslib-frontier/pull/25568#issuecomment-8279987926"
  scope := "The code has n distinct evaluation points in a field E, its words have entries in a \
    finite field F with q elements, and E is an extension of F. A codeword is the word of values \
    of a polynomial of degree at most n − D, where D ≤ n is the designed distance. This covers \
    alternant codes, and generalized Reed–Solomon codes with the generator matrix (9.1) for \
    E = F. For s < r ≤ l and t < n Θ_{l,r,s}(1 − D / n, q) there is one nonzero polynomial Q with \
    Y-degree at most l and multiplicities r at the received symbols and s at the others, and \
    every codeword within distance t gives one of its at most l roots. The cases s = 0 and \
    (r, s) = (1, 0) are the decoders of Guruswami–Sudan and Sudan. The received word \
    has its symbols in F, where Lemma 9.7 prints the larger field. The statement is about the \
    existence of Q and its roots, not about running time. The corollaries are \
    Sudan's radius, the equivalence with the Welch–Berlekamp equations and the degree bound for \
    roots."

register_result "roth-list-decoding-radius" where
  title := "List decoding of every code up to the Koetter–Vardy radius"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Proposition 9.15 and Theorem 9.16",
      locator := "Ch. 9, §9.8, p. 290" }
  ]
  theorems := [
    Cslib.Code.isListDecodable_of_lt_kvRadiusMax,
    Cslib.Code.card_mul_kvRadiusMax_le]
  corollaries := [Cslib.Code.isListDecodable_of_lt_kvRadius]
  review := .agentReviewed
  reviewNote := "Six-point source check on 2027-01-01 by separate Claude Fable 5.2 agent \
    sessions, not the author (0 human reviews). Read Roth (2006), chapter 9 (DOI \
    10.1017/CBO9780511808968.010; PDF SHA-256 \
    8ed358c56e5b329ad71e0c432e2da742f1e9ede825add25a7f454b870d1150ca), \
    printed pp. 281–284, 289–290. \
    The statements are those of commit 023cfd9573a3. \
    Compared the radius and both statements with the source. \
    https://github.com/cslib-community/cslib-frontier/pull/25568#issuecomment-8279987926"
  scope := "The code is any set of words of positive length over a finite alphabet with q letters, \
    linear or not, and the alphabet needs no group structure. If the minimum distance is at least \
    d, every ball of relative radius below Θ_l(1 − d / n, q) has at most l codewords. \
    This is the bound n Θ_l − 1, rounded up, for the largest decoding radius. Proposition 9.15 is \
    stated for the distances to any word instead of the weights."

register_result "roth-guruswami-sudan-radius" where
  title := "Comparison and limit of the Guruswami–Sudan radii"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Example 9.1 and Problems 9.5–9.7",
      locator := "Ch. 9, §§9.4–9.5, pp. 271–280, and Problems, pp. 292–293" }
  ]
  theorems := [
    Cslib.Code.gsRadius_le_succ_iff,
    Cslib.Code.gsRadius_le_succ_succ_iff,
    Cslib.Code.gsRadius_self,
    Cslib.Code.gsRadius_le_succ_left_iff,
    Cslib.Code.gsRadiusMax_le_succ,
    Cslib.Code.gsRadiusMax_le,
    Cslib.Code.le_gsRadiusMax,
    Cslib.Code.tendsto_gsRadiusMax]
  corollaries := [Cslib.Code.kvRadius_zero_right]
  review := .agentReviewed
  reviewNote := "Six-point source check on 2027-01-01 by separate Claude Fable 5.2 agent \
    sessions, not the author (0 human reviews). Read Roth (2006), chapter 9 (DOI \
    10.1017/CBO9780511808968.010; PDF SHA-256 \
    8ed358c56e5b329ad71e0c432e2da742f1e9ede825add25a7f454b870d1150ca), \
    printed pp. 271–280, 292–293. \
    The statements are those of commit 023cfd9573a3. \
    Compared the thresholds and the limit with the source and checked them by computer in exact \
    arithmetic. \
    https://github.com/cslib-community/cslib-frontier/pull/25568#issuecomment-8279987926"
  scope := "The radii are functions of a real rate R. The indices are shifted by one from the \
    source, so that Problem 9.5 is the case r = 1 of the third comparison. In Problem 9.6(2) the \
    source also allows r = l, where the equivalence fails because the two radii are equal for \
    every R. The theorem excludes this case, and gsRadius_self gives the equality. The limit is \
    for 0 ≤ R ≤ 1, with the explicit error 1 / l."

register_result "roth-koetter-vardy-johnson" where
  title := "The Koetter–Vardy radius is the inverse of the refined Johnson function"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problems 9.9 and 9.10, and the comparison after (9.19)",
      locator := "Ch. 9, §9.6, p. 283, and Problems, pp. 293–295" }
  ]
  theorems := [
    Cslib.Code.johnsonAffine_le_succ_left,
    Cslib.Code.johnsonAffine_le_succ_right,
    Cslib.Code.isLeast_refinedJohnsonBound,
    Cslib.Code.johnsonAffine_eq_iff,
    Cslib.Code.isGreatest_johnsonAffineInv,
    Cslib.Code.johnsonAffineInv_eq_kvRadius,
    Cslib.Code.kvRadiusMax_one_sub_refinedJohnsonBound,
    Cslib.Code.refinedJohnsonBound_kvRadiusMax,
    Cslib.Code.le_kvRadiusMax_of_lt_one,
    Cslib.Code.refinedJohnsonBound_mem_Icc,
    Cslib.Code.tendsto_refinedJohnsonBound,
    Cslib.Code.tendsto_kvRadiusMax,
    Cslib.Code.eventually_kvRadiusMax_eq]
  corollaries := [Cslib.Code.gsRadiusMax_le_kvRadiusMax]
  review := .agentReviewed
  reviewNote := "Six-point source check on 2027-01-01 by separate Claude Fable 5.2 agent \
    sessions, not the author (0 human reviews). Read Roth (2006), chapter 9 (DOI \
    10.1017/CBO9780511808968.010; PDF SHA-256 \
    8ed358c56e5b329ad71e0c432e2da742f1e9ede825add25a7f454b870d1150ca), \
    printed pp. 281–284, 289–290, 293–295. \
    The statements are those of commit 023cfd9573a3. \
    Compared each part with the source and checked the inverse relation by computer for 63 pairs \
    of M and q. \
    https://github.com/cslib-community/cslib-frontier/pull/25568#issuecomment-8279987926"
  scope := "The alphabet size is q ≥ 2, and the code size is M ≥ 2 where the \
    statement needs it. The inverse of the refined Johnson \
    function is stated through its argument: for θ in the interval where the function increases \
    and δ its value at θ, the inverse at δ is θ. The list size is l = M − 1. The limit for \
    long lists is for 1 / q < R < 1. For large alphabets the two radii are equal from some q on, \
    for every real R, and q is then a real variable."

register_result "roth-hamming-list-decoder" where
  title := "List decoding of Hamming codes with radius two"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 9.1", locator := "Ch. 9, Problems, p. 291" }
  ]
  theorems := [
    Cslib.Code.isListDecodable_projectiveHamming,
    Cslib.Code.two_mul_card_hammingDist_le_two]
  review := .agentReviewed
  reviewNote := "Six-point source check on 2027-01-01 by separate Claude Fable 5.2 agent \
    sessions, not the author (0 human reviews). Read Roth (2006), chapter 9 (DOI \
    10.1017/CBO9780511808968.010; PDF SHA-256 \
    8ed358c56e5b329ad71e0c432e2da742f1e9ede825add25a7f454b870d1150ca), \
    printed p. 291. \
    The statements are those of commit 023cfd9573a3. \
    Compared the bound with the source and checked it by computer for 16 pairs of q and m. \
    https://github.com/cslib-community/cslib-frontier/pull/25568#issuecomment-8279987926"
  scope := "The Hamming code has m checks over a field with q elements and the length \
    (q ^ m − 1) / (q − 1). Every ball of radius two has at most (q ^ m − q) / 2 + 1 codewords. \
    The second theorem is the bound for any code of minimum distance at least three, around a \
    word within distance one of a codeword. The equality for words of weight one in the hint is \
    not stated."
