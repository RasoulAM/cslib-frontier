/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.RiceManyOne

/-!
# Collected results: many-one hardness form of Rice's theorem
-/

register_result "rice-many-one" where
  title := "Rice's theorem in many-one hardness and undecidability forms for multi-tape \
    Turing machines"
  topic := "computability"
  sources := [
    { paper := Odifreddi1989,
      theorem := "Theorem II.2.9 (with Definitions II.2.8, II.5.18, and III.2.1)",
      locator := "printed pp. 150-151, 228-229, and 257 (author PDF pp. 163-164, 241-242, \
        and 270)" },
    { paper := Rice1953, theorem := "Theorem 6, Corollary B (with Section 3 definitions of theta_A \
        and strong complete recursiveness)",
      locator := "Section 3 (pp. 359-360, PDF pp. 2-3) and Section 6 (pp. 364-365, PDF pp. 7-8)" }
  ]
  theorems := [
    Turing.MultiTapeTM.rice_manyOne,
    Turing.MultiTapeTM.rice_undecidable
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Odifreddi1989 \
    (CRT1.pdf, SHA-256 f5962054, Theorem II.2.9 with Theorem II.2.7 and Definitions II.2.8, \
    II.5.18, III.2.1, printed pp. 150-151, 228-229, 257, PDF pp. 163-164, 241-242, 270) and \
    Rice1953 (Trans. AMS 74(2):358-366, SHA-256 9ac76ec7, Section 3 pp. 359-360 and Section 6 \
    Theorem 6 Corollary B pp. 364-365, PDF pp. 2-3, 7-8): opened rice_manyOne, rice_undecidable, \
    langOfDesc, langPropertySet, isRE_iff_exists_langOfDesc, decodeDesc, haltingProblem, \
    MappingReducible, IsRE, and IsDecidable. All Odifreddi1989 locators match verbatim, Rice1953 \
    locator is newly verified, and the statements and scope are faithful. Pinned source: \
    Odifreddi1989 (https://www.piergiorgioodifreddi.it/wp-content/uploads/2010/10/CRT1.pdf, 680 \
    PDF pp., SHA-256 f5962054136b0725) and Rice1953 (Wayback archive of AMS Trans. 74(2):358-366, \
    https://www.ams.org/journals/tran/1953-074-02/S0002-9947-1953-0053041-6/S0002-9947-1953-\
    0053041-6.pdf, \
    9 pp., SHA-256 9ac76ec7e30cd845)."
  scope := "Native deterministic binary multi-tape Turing machines (MultiTapeTM) with total \
    description decoding decodeDesc : List Bool -> Desc and halting-domain semantics \
    langOfDesc w = {x | (decodeDesc w).Halts (x.map eBit)}, shown to coincide with \
    {L : Set (List Bool) | IsRE L encBits} by isRE_iff_exists_langOfDesc. For every nonempty \
    proper subset 𝔸 of {L | IsRE L encBits}, rice_manyOne establishes a computable mapping \
    reduction (MappingReducible (encProd encBits encBits) encBits) from either haltingProblem \
    (the pair halting set K₀, Odifreddi Theorem II.2.7, p. 150) or haltingProblemᶜ to the index \
    set langPropertySet 𝔸 = {w | langOfDesc w ∈ 𝔸}, matching the two-case reduction proof of \
    Odifreddi Theorem II.2.9 (p. 151, where the source reduces from self-halting K and states \
    index sets of r.e. classes in Definition II.5.18, pp. 228–229); rice_undecidable derives \
    ¬IsDecidable (langPropertySet 𝔸) encBits as a corollary. Odifreddi1989 and Rice1953 locators \
    were checked against open PDF copies (CRT1.pdf and AMS Trans. 74(2))."
