/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.BitOrder
import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.Coder
import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.ErrorCorrection
import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.Pitch
import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.Prediction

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

register_result "imbe-prediction-recovery" where
  title := "The Project 25 IMBE decoder recovers from errors in the spectral amplitudes"
  topic := "signal processing"
  original := true
  sources := [
    { paper := TIA102BABA,
      theorem := "Equations (52) to (57) and (75) to (79) (definitions)",
      locator := "Section 6.3, pp. 26-27; Section 6.4.2, p. 35" }
  ]
  theorems := [
    Cslib.IMBE.abs_logAmplitudes_sub_le
  ]
  corollaries := [
    Cslib.IMBE.abs_logAmplitudes_sub_le_pow
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-153 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked \
    the definitions on 2026-12-26 against TIA-102.BABA, read as page images, and tested the \
    bound of the corollary numerically with its own implementation. Accepted deviations: real \
    numbers, any number of harmonics from one, and any first frame. Evidence: \
    https://github.com/cslib-community/cslib-frontier/pull/22832#issuecomment-8090051815"
  scope := "The prediction of the logarithms of the spectral amplitudes of a frame from those of \
    the previous frame. The definitions are those of the standard, which does not state the \
    results. The theorem compares two decoders that start with logarithms that differ by at \
    most e and then receive the same prediction residuals. After t frames their logarithms \
    differ by at most 2 e times the product of the prediction coefficients of these frames. The \
    corollary bounds the product by 0.7 to the power t. The number of harmonics may change in \
    every frame, but it is the same for both decoders, also in the first frame. The logarithms \
    are real numbers. The repetition of frames with too many errors, the enhancement of the \
    amplitudes and the coding of the residuals are not included."

register_result "imbe-pitch-code" where
  title := "The Project 25 IMBE decoder finds the number of harmonics from six bits"
  topic := "signal processing"
  sources := [
    { paper := TIA102BABA,
      theorem := "The statement after equation (48), with equations (31) and (45) to (47); the \
        voicing decisions of the harmonics, equations (49) to (51)",
      locator := "Section 5.1.5, p. 18; Section 6.1, pp. 23-24; Section 6.2, pp. 25-26" }
  ]
  theorems := [
    Cslib.IMBE.harmonicCount_decodePitch_of_div_eq,
    Cslib.IMBE.decodeVoicing_encodeVoicing
  ]
  corollaries := [
    Cslib.IMBE.harmonicCount_decodePitch_mem_Icc,
    Cslib.IMBE.encodePitch_le,
    Cslib.IMBE.abs_period_sub_le,
    Cslib.IMBE.encodePitch_decodePitch
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-160 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked the \
    statements and definitions on 2026-12-26 against TIA-102.BABA, with the equations read as \
    page images, and tested the equations numerically. No deviation changes the meaning of a \
    statement. Remark: the standard gives the range 9 to 56 for the number of the encoder, and \
    the Lean theorem for the number of the decoder. Evidence: \
    https://github.com/cslib-community/cslib-frontier/pull/22937#issuecomment-8098542516"
  scope := "The number of harmonics that the decoder computes from the pitch code is the number \
    that the encoder computes from the frequency before it is quantized, if the six most \
    significant bits of the code are right and the period is at least 19.5 samples. The \
    shortest period in the standard is 19.875. The number of voicing decisions, a function of \
    the number of harmonics, is then right too. The second theorem says that each harmonic gets \
    the voicing decision of its band. The standard says both without a proof, and also that \
    there are 9 to 56 harmonics and that the codes are at most 207, for periods of at most \
    123.125 samples. Two results are not in the standard: the decoded period is within a \
    quarter of a sample, for periods of at least 19.5 samples, and encoding a decoded frequency \
    gives the same code. The frequencies are exact real numbers. The estimate of the pitch and \
    the error correction are not included."

register_result "imbe-bit-order" where
  title := "The Project 25 IMBE decoder finds the quantizer values from the ordered uncoded bits"
  topic := "signal processing"
  sources := [
    { paper := TIA102BABA,
      theorem := "The order of the bits in Section 7.1, with Figure 22, and the statement that the \
        decoder rearranges the bits into the quantizer values",
      locator := "Section 7, p. 38; Section 7.1, pp. 38-40" }
  ]
  theorems := [
    Cslib.IMBE.unpackBits_packBits
  ]
  corollaries := [
    Cslib.IMBE.packBits_unpackBits,
    Cslib.IMBE.perm_bitOrder,
    Cslib.IMBE.length_bitOrder
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet non-author agent codex-22941-imbe-bit-order-source, in a context \
    separate from the code review, checked the definitions and the entry at commit 4d6bc04a8c \
    against TIA-102.BABA. It assigned the positions again for all 48 values of L and compared all \
    labels of Figure 22. Not human review. It asked for the name uncoded for the 88 bits, which \
    was a change of wording only. The tables of the bit allocation were checked in selected rows. \
    Accepted deviation: the decoder is given L. Evidence: \
    https://github.com/cslib-community/cslib-frontier/pull/22941#pullrequestreview-6516267518 \
    The authoring side made the same comparisons at commit f1b90968f3: \
    https://github.com/cslib-community/cslib-frontier/pull/22941#issuecomment-8099122691"
  scope := "For a frame with 9 to 56 amplitudes, the decoder finds each quantizer value that fits \
    in its number of bits from the 88 uncoded bits in the order of the standard. The transmitted \
    frame has 144 bits, after the error correction. The decoder knows the number of amplitudes. \
    The order contains each bit of the values exactly once. In the other direction, for a fixed \
    number of amplitudes, the encoder gives any 88 uncoded bits back from the decoded values; \
    this is not in the standard. The encryption, the error correction, the bit modulation and \
    the interleaving are not included."

register_result "imbe-error-correction" where
  title := "The Project 25 IMBE decoder inverts the bit modulation and corrects bit errors"
  topic := "signal processing"
  sources := [
    { paper := TIA102BABA,
      theorem := "Equations (81) to (94) with the inversion of the bit modulation by the decoder; \
        the minimum separation of 3 symbols in Annex H",
      locator := "Section 7, p. 37 (the errors that the decoder must correct); Sections 7.3 to \
        7.5, pp. 41-45; Annex H, p. 94" }
  ]
  theorems := [
    Cslib.IMBE.decodeVectors_of_weight_le,
    Cslib.IMBE.three_le_symbol_dist
  ]
  corollaries := [
    Cslib.IMBE.decode_of_burst,
    Cslib.IMBE.decodeVectors_deinterleave_interleave,
    Cslib.IMBE.seven_le_weight_golayEncode,
    Cslib.IMBE.three_le_weight_hammingEncode
  ]
  scope := "The first theorem says that, if the first vector has at most three errors, the \
    decoder finds each vector with at most three errors in the Golay code or at most one error in \
    the Hamming code. It thus finds the seed of the bit modulation and removes the modulation. The \
    second says that two bits of the same vector are at least three symbols apart. The standard \
    says both without a proof. A corollary is not in the standard: the decoder corrects all errors \
    within three consecutive symbols, except in the last vector, which has no protection. A \
    missing bit of the received list is read as zero. The decoder of each code searches for the \
    nearest codeword; the standard does not fix a method. The estimate of the number of errors, \
    the repetition of frames and the encryption are not included."
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-166 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked the \
    definitions and the entry at commit cf4bb6e954 against the standard: both generator \
    matrices, all 144 entries of Annex H, equations (84) to (94), and a simulation written from \
    the standard. The later commits change imports, comments, examples and this note. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/22984#issuecomment-8102153976"
