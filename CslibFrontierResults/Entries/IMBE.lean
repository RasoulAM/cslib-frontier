/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.Tables

/-!
# The IMBE speech coder
-/

register_result "imbe-bit-allocation" where
  title := "The bit allocation of the Project 25 IMBE vocoder"
  topic := "signal processing"
  sources := [
    { paper := TIA102BABA,
      theorem := "Table 1; equations (34), (48), (58), (59) and (64); Annexes F, G and J",
      locator := "Section 5.2, p. 18; Section 6, pp. 23-31; Annexes F and G, pp. 71-93; \
        Annex J, p. 97" }
  ]
  theorems := [
    Cslib.IMBE.amplitude_bits,
    Cslib.IMBE.eq_blockLength_iff
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-98 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked the \
    statements and tables on 2026-12-25 against TIA-102.BABA. It compared all entries of Annexes \
    F, G and J with the Lean definitions, by text extraction with samples read as page images. \
    Accepted deviation: the corrected order of the coefficients. Evidence: \
    https://github.com/cslib-community/cslib-frontier/pull/22730#issuecomment-8083734266"
  scope := "Frames of 9 to 56 spectral amplitudes. The first theorem is Table 1: the bits that \
    Annexes F and G give to the coefficients, with 6 bits for the first gain, are exactly 79 - K \
    in every frame, where K is the number of voicing decisions. The second says that the block \
    lengths of Annex J are the only solution of equations (58) and (59). Correction: equation \
    (64) counts the first coefficient of each block, but Section 6.3.2 and Annex G do not. The \
    order here is theirs. The order of the bits in the frame and the error correction are not \
    included."
