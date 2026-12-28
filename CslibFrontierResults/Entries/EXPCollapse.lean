/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.EXPEqMA
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.NEXPEqEXP
import CslibFrontier.Computability.Complexity.Classes.PH.Meyer

/-! # Collapses of exponential time with polynomial-size circuits -/

register_result "exp-eq-sigma-two-of-exp-subset-ppoly" where
  title := "If EXP is contained in P/poly, then EXP equals Σ₂ᵖ (Meyer)"
  topic := "circuit complexity"
  sources := [
    { paper := AroraBarak07, theorem := "Theorem 6.14",
      locator := "web draft dated 2007-01-08, Section 6.2 printed p. 107 (PDF p. 123); proof in \
        Chapter 6, Exercise 3, printed p. 113 (PDF p. 129)" }
  ]
  theorems := [Cslib.Complexity.EXP_eq_SigmaP_two_of_EXP_subset_PPoly]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Arora and \
    Barak web draft 2007-01-08 (Section 6.2 Theorem 6.14 p. 107 / PDF p. 123 and Ch. 6 Exercise \
    3 p. 113 / PDF p. 129): EXP_eq_SigmaP_two_of_EXP_subset_PPoly faithfully formalizes Meyer's \
    theorem for bit-string languages; tightened locator with Section 6.2 and Exercise 3 page \
    numbers. Pinned source: https://theory.cs.princeton.edu/complexity/book.pdf (Web draft \
    2007-01-08 21:59, 489 pp., SHA-256 da0881782a35bde6). Uninspected paywalled historical \
    credit (KarpLipton1980, STOC 1980 pp. 302-309, DOI 10.1145/800141.804678) kept out of \
    sources."
  scope := "For languages of bit strings (`encBits`): if every language in EXP is in P/poly \
    (nonuniform De Morgan circuit families of polynomial gate count), then EXP equals the \
    quantified-verifier class Σ₂ᵖ. No version for other instance encodings is stated. The proof \
    uses the succinct tableau of a multi-tape machine on exponentially padded instances. \
    Historical credit: KarpLipton1980 (paywalled, not directly inspected)."

register_result "exp-not-subset-ppoly-of-p-eq-np" where
  title := "If P equals NP, then EXP is not contained in P/poly"
  topic := "circuit complexity"
  sources := [
    { paper := AroraBarak07, theorem := "the consequence stated after Theorem 6.14",
      locator := "web draft dated 2007-01-08, printed p. 107 (PDF p. 123)" }
  ]
  theorems := [Cslib.Complexity.exists_mem_EXP_notMem_PPoly_of_P_eq_NP]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Arora and \
    Barak web draft 2007-01-08 (remark after Theorem 6.14, printed p. 107 / PDF p. 123): \
    exists_mem_EXP_notMem_PPoly_of_P_eq_NP faithfully formalizes P = NP implies EXP not subseteq \
    P/poly. Pinned source: https://theory.cs.princeton.edu/complexity/book.pdf (Web draft \
    2007-01-08 21:59, 489 pp., SHA-256 da0881782a35bde6)."
  scope := "For languages of bit strings (`encBits`): if P equals NP, then some language in EXP \
    is not in P/poly (nonuniform De Morgan circuit families of polynomial gate count). Nothing is \
    claimed without that hypothesis. The proof combines Meyer's theorem with the collapse of the \
    polynomial hierarchy under P = NP and with the strict inclusion of P in EXP, the consequence \
    of the time hierarchy theorem used here."

register_result "exp-eq-ma-of-exp-subset-ppoly" where
  title := "If EXP is contained in P/poly, then EXP equals MA"
  topic := "circuit complexity"
  sources := [
    { paper := AroraBarak07, theorem := "Lemma 16.24",
      locator := "web draft dated 2007-01-08, printed p. 294 (PDF p. 310)" },
    { paper := BabaiFortnowLund1991, theorem := "the strengthening of Theorem 6.8 for C = EXP",
      locator := "Section 6.5 of the author's version at lance.fortnow.com/papers/files/mip2.pdf" }
  ]
  theorems := [Cslib.Complexity.EXP_eq_MA_of_EXP_subset_PPoly]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Arora and \
    Barak web draft 2007-01-08 (Lemma 16.24 p. 294 / PDF p. 310) and Babai-Fortnow-Lund 1991 \
    (mip2.pdf Section 6.5 pp. 31-32, strengthening of Theorem 6.8 and Corollary 6.10): \
    EXP_eq_MA_of_EXP_subset_PPoly faithfully formalizes EXP subseteq P/poly implies EXP = MA. \
    BabaiFortnowNisanWigderson1993 remains unverified. Pinned source: \
    https://theory.cs.princeton.edu/complexity/book.pdf (Web draft 2007-01-08 21:59, 489 pp., \
    SHA-256 da0881782a35bde6); Babai-Fortnow-Lund 1991 author version \
    (https://lance.fortnow.com/papers/files/mip2.pdf, 39 pp., SHA-256 9ce427aa7c41e9ec). \
    Uninspected historical credit (BabaiFortnowNisanWigderson1993) kept out of sources."
  scope := "Hypothesis: every language of bit strings (`encBits`) in EXP is in P/poly \
    (nonuniform De Morgan circuit families of polynomial gate count). Then EXP equals MA for \
    every instance encoding. Nothing is claimed about NEXP."

register_result "nexp-eq-exp-of-nexp-subset-ppoly" where
  title := "If NEXP is contained in P/poly, then NEXP equals EXP and MA \
    (Impagliazzo–Kabanets–Wigderson)"
  topic := "circuit complexity"
  sources := [
    { paper := AroraBarak07, theorem := "Lemma 16.26",
      locator := "web draft dated 2007-01-08, printed p. 295 (PDF p. 311)" },
    { paper := ImpagliazzoKabanetsWigderson2002, theorem := "Theorem 24 and Corollary 25",
      locator := "IAS authors' version dated August 20, 2002, Section 4.1, p. 12 (MA definition in \
        Section 2.1, p. 4)" }
  ]
  theorems := [Cslib.Complexity.NEXP_eq_EXP_of_NEXP_subset_PPoly]
  corollaries := [Cslib.Complexity.NEXP_eq_MA_of_NEXP_subset_PPoly]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Arora and \
    Barak web draft 2007-01-08 (Lemma 16.26 p. 295 / PDF p. 311) and \
    Impagliazzo-Kabanets-Wigderson 2002 (IAS author PDF dated August 20, 2002, Section 4.1 p. 12 \
    Theorem 24 and Corollary 25, Section 2.1 p. 4): both NEXP_eq_EXP_of_NEXP_subset_PPoly and \
    NEXP_eq_MA_of_NEXP_subset_PPoly faithfully formalize the cited implications. Pinned source: \
    https://theory.cs.princeton.edu/complexity/book.pdf (Web draft 2007-01-08 21:59, 489 pp., \
    SHA-256 da0881782a35bde6); Impagliazzo-Kabanets-Wigderson 2002 IAS author version \
    (https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/IKW02/IKW02.pdf, dated August 20, 2002, \
    23 pp., SHA-256 01ea9e4423a03eba)."
  scope := "Hypothesis: every language of bit strings in NEXP is in P/poly (nonuniform De Morgan \
    circuit families of polynomial gate count). Then NEXP equals EXP and NEXP equals MA for every \
    instance encoding. The converse, that NEXP equal to MA puts NEXP in P/poly, is not proved \
    here."
