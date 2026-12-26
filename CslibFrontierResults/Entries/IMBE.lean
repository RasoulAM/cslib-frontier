/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.Coder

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

register_result "imbe-spectral-amplitudes" where
  title := "The coder of the spectral amplitudes in the Project 25 IMBE vocoder"
  topic := "signal processing"
  sources := [
    { paper := TIA102BABA,
      theorem := "Equations (60) to (74); Tables 3 and 4; Annexes E, F and G",
      locator := "Sections 6.3 and 6.4, pp. 26-34; Annexes E to G, pp. 70-93" }
  ]
  theorems := [
    Cslib.IMBE.reconstruct_gain_blockCoeff
  ]
  corollaries := [
    Cslib.IMBE.sum_sq_decode_encode_sub_le,
    Cslib.IMBE.quantize_dequantize
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-98 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked the \
    statements, tables and equations on 2026-12-25 against TIA-102.BABA. It compared all entries \
    of Annexes E, F and G and of Tables 3 and 4 with the Lean definitions, by text extraction \
    with samples read as page images, and read the equations as page images. Accepted deviations: \
    real arithmetic, any nearest level for the first gain, the inferred factors of the gain step \
    sizes, and the corrected order of the coefficients. Evidence: \
    https://github.com/cslib-community/cslib-frontier/pull/22730#issuecomment-8083734266"
  scope := "The coder of the prediction residuals of the log spectral amplitudes, as real \
    numbers. The theorem says that the inverse transforms (69) and (73) recover the residuals \
    from the coefficients (60) and (61). The source calls them inverse transforms, without a \
    proof. The corollaries are not in the source. The first bounds the energy of the error of the \
    decoded residuals by the step sizes and by the coefficients without bits, if the first gain \
    is between the first and the last level of Annex E and the other coefficients are within the \
    ranges of their quantizers. The second is about quantizing a decoded coefficient again. The \
    step sizes of Annex F are given as products of Table 3 and five constants, which were \
    inferred from the annex. The bound is for all frames with at least 6 amplitudes, but the \
    standard has 9 to 56. The order of the coefficients is corrected as in the entry on the bit \
    allocation, for equation (72) as for (64). The prediction from the previous frame, the other \
    parameters of the frame, the analysis and the synthesis are not included."
