/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Words.SquareFree
import CslibFrontier.Foundations.Combinatorics.Words.Zimin

/-!
# Combinatorics on words: Thue's square-free words, Zimin's theorem, and BEM avoidability
-/

register_result "thue-ternary-square-free-words" where
  title := "Arbitrarily long square-free words exist over a three-letter alphabet"
  topic := "combinatorics on words"
  sources := [
    { paper := Thue1906, theorem := unverified, locator := unverified },
    { paper := Leech1957, theorem := unverified, locator := unverified }
  ]
  theorems := [Cslib.Word.exists_isSquareFree_length, Cslib.Word.infinite_setOf_isSquareFree]
  review := .recorded
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review): blocked because \
    neither cited primary source, Thue1906 (no open-access scan of the 1906 Christiania original \
    found) nor Leech1957 (Math. Gazette 41(338):277-278, DOI 10.2307/3610126, paywalled), could be \
    retrieved directly. Internal Lean inspection found no defects. Not yet verified."
  scope := "Constructs arbitrarily long square-free words over Fin 3 (and proves the set of \
    ternary square-free words is infinite) by iterating Leech's 13-uniform cyclic morphism \
    (`IsSquareFree.flatMap_leechBlock`). Primary full texts of Thue1906 and Leech1957 were not \
    locally inspected, so internal theorem/page locators remain unverified."

register_result "zimin-unavoidable-patterns" where
  title := "Unavoidable word patterns via Zimin words and free-set reducibility"
  topic := "combinatorics on words"
  sources := [
    { paper := Zimin1984,
      theorem := "Theorem 1 (sigma-deletion reducibility) and Theorem 4 (Zimin word Z_n \
        reflection)",
      locator := "Math. USSR-Sbornik 47(2):353-364, 1984 (Math-Net.Ru sm2889_eng.pdf), Theorem 1 \
        p. 354 and Theorem 4 p. 363" }
  ]
  theorems := [
    Cslib.Word.isUnavoidable_iff_reflects_ziminWord,
    Cslib.Word.isUnavoidable_iff_isFreeSetReducible
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Zimin1984 \
    Math-Net.Ru English translation sm2889_eng.pdf \
    (https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&paperid=2889&what=fullteng&option_lang=eng, \
    Math. USSR-Sbornik 47(2):353-364, 1984, SHA-256 2b9dc7de0a9cdd6f, Theorem 1 p. 354 and \
    Theorem 4 p. 363; Russian original sm2889 also retrieved): verified both theorems in \
    Words/Zimin.lean and opened definitions in Avoidability.lean across all 6 points. Added \
    Theorem 4 (p. 363) alongside Theorem 1 (p. 354) and populated verified locator (Zimin.lean \
    docstring on isUnavoidable_iff_reflects_ziminWord still cites Theorem 1 only); moved \
    paywalled secondary monograph Sapir2014 (Theorem 2.5.14, DOI 10.1007/978-3-319-08031-4; \
    Vanderbilt b2.pdf returned HTTP 404, not directly inspected) out of sources into scope."
  scope := "Establishes that a finite pattern `w : List A` (with `[DecidableEq A]`) is unavoidable \
    across all finite alphabets iff the canonical Zimin word `ziminWord w.toFinset.card` (indexed \
    by the number of distinct letters occurring in `w`) reflects `w`, iff `w` reduces to `[]` by \
    iteratively deleting free sets. Matches Zimin1984 Theorem 1 (p. 354, sigma-deletion \
    reducibility) and Theorem 4 (p. 363, Zimin word Z_n reflection). Terminates free-set reduction \
    at `[]` (including the empty pattern, where `w.toFinset.card = 0` and `ziminWord 0 = []`) \
    rather than a 1-letter word (equivalent on nonempty words), and defines reflection via \
    non-erasing substitutions on occurring letters and contiguous factor containment. Textbook \
    credit: Sapir2014 (Section 2.5, Theorem 2.5.14; paywalled, not directly inspected)."

register_result "bean-ehrenfeucht-mcnulty-unavoidable-patterns" where
  title := "Bean–Ehrenfeucht–McNulty characterization of unavoidable word patterns"
  topic := "combinatorics on words"
  sources := [
    { paper := BeanEhrenfeuchtMcNulty1979, theorem := "Theorem 3.22",
      locator := "Section 3, pp. 284–285 (free letters in Definition 3.18, pp. 281–282)" }
  ]
  theorems := [Cslib.Word.isUnavoidable_iff_isBEMReducible]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    BeanEhrenfeuchtMcNulty1979 (Pacific J. Math. 85(2):261-294, MSP PDF SHA-256 7087d67d, §0 pp. \
    261-262, §3 Definition 3.18 pp. 281-282, Lemmas 3.20-3.21 pp. 282-284, Theorem 3.22 pp. \
    284-285). Verified isUnavoidable_iff_isBEMReducible and all opened definitions in \
    Avoidability.lean; all 6 points match and termination at [] vs 1-letter word is accurately \
    disclosed in scope."
  scope := "Establishes that a finite pattern `w : List A` is unavoidable iff `w` reduces to `[]` \
    by iteratively deleting a free letter or identifying two distinct occurring letters. \
    Terminates reduction at `[]` (including the empty pattern) rather than at a 1-letter word as \
    in BeanEhrenfeuchtMcNulty1979, Theorem 3.22 (equivalent on nonempty words by one final \
    free-letter deletion), using non-erasing substitutions on occurring letters and contiguous \
    factor containment."
