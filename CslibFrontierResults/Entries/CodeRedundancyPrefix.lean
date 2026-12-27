/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.RedundancyMarkov
import CslibFrontier.Computability.Languages.Code.RedundancyPrefix

/-!
# Collected results: prefix codes for ℕ with redundancy log log n (Theorem 11.5(1)–(2))
-/

register_result "prefix-code-redundancy-log-log" where
  title := "There is a prefix code for ℕ with redundancy ϱ_κ(n) ~ log_r log_r n"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 11.5(1)",
      locator := "Vol. 1, Ch. 8, §11, p. 590" }
  ]
  theorems := [
    Cslib.Language.exists_isPrefixFree_tendsto_redundancy_div_logb_logb
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-22833 at PR commit \
    96c91612f6 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8; scan SHA-256 \
    10c9ada5…a83bab), printed pp. 590–591 from rendered page images: PASS; delta re-check by \
    claude-source-main-22833 at main commit 0c42ff01d7: PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/22833#issuecomment-8117637776)."
  scope := "Over every alphabet with r > 1 letters there is an injective, length-monotonic \
    κ : ℕ → X* whose image is a prefix code and whose redundancy \
    ϱ_κ(n) = |κ(n)| - ⌊log_r n⌋ - 1 satisfies ϱ_κ(n) / log_r log_r n → 1 (the chapter's \
    f ~ g, p. 590). The chapter gives no proof and cites Levenshtein ([82]), which was not \
    consulted; the proof is original: lengths ℓ(n) = a + b + 2c + 4 with a = ⌊log_r n⌋, \
    b = ⌊log_r a⌋, c = ⌊log_r b⌋ satisfy Kraft's inequality, and Kraft's converse for \
    infinite codes (also proved here) gives the code, whose redundancy is exactly \
    b + 2c + 3. The hypothesis r > 1 is the source's; for r ≤ 1 no such κ exists. Only the \
    existence statement is printed; the matching optimality (no prefix code has redundancy \
    eventually below (1 - ε) log_r log_r n) is not formalized."

register_result "markov-code-redundancy-three-halves-log-log" where
  title := "Overlap-free prefix code for ℕ over {0, 1} with ϱ_κ(n) ≲ (3/2) log₂ log₂ n; \
    |K(i, n)| = binom(n i + 1, i) / (n i + 1); K(n) is complete in the corrected sense"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 11.5(2) and the claims on K(i, n) after Theorem 11.5 (the count \
        |K(i, n)|, completeness corrected, limit computation for K(2))",
      locator := "Vol. 1, Ch. 8, §11, pp. 590–591" }
  ]
  theorems := [
    Cslib.Language.exists_isPrefixFree_isOverlapFree_redundancy_le,
    Cslib.Language.redundancy_le_of_range_eq_markovCode,
    Cslib.Language.mul_ncard_markovLayer,
    Cslib.Language.ncard_markovLayer_two,
    Cslib.Language.exists_prefix_flatten_markovCode,
    Cslib.Language.not_forall_exists_prefix_markovCode
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-22833 at PR commit \
    96c91612f6 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8; scan SHA-256 \
    10c9ada5…a83bab), printed pp. 590–591 from rendered page images: PASS; delta re-check by \
    claude-source-main-22833 at main commit 0c42ff01d7: PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/22833#issuecomment-8117637776); \
    separate-context check by claude-source-22836 at commit 3dc4008a4b of the general count \
    mul_ncard_markovLayer: PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/22836#issuecomment-8127735978)."
  scope := "Theorem 11.5(2): there is an injective, length-monotonic κ : ℕ → {0, 1}* whose image \
    is Markov's K(2), an overlap-free prefix code, with ϱ_κ(n) ≤ (1 + ε)(3/2) log₂ log₂ n \
    eventually for every ε > 0 (the chapter's ≲). For every length-monotonic κ with image K(2) \
    the explicit bound ϱ_κ(n) ≤ (3/2) log₂ log₂ n + 7 for n ≥ 8 is proved (the source assumes κ \
    injective; this is not needed). The count |K(i, n)| = binom(n i + 1, i) / (n i + 1) is \
    proved in the division-free form (n i + 1) |K(i, n)| = binom(n i + 1, i) by the cycle lemma, \
    via the Łukasiewicz characterization of K(n) (weight -1, nonnegative proper prefixes), also \
    proved here; for n = 2 it is identified with the Catalan numbers. \
    The printed completeness claim 'every word is a prefix of some word in K(n)' is false (00 \
    is a prefix of no word of K(n)) and is refuted; the corrected statement, every word is a \
    prefix of a word of K(n)*, is proved (source corrected). The chapter gives no proofs and \
    cites Markov ([95]) and Levenshtein ([84]), which were not consulted; all proofs are \
    original."
