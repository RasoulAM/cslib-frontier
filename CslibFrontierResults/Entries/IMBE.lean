/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.AdaptiveSmoothing
import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.BitOrder
import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.ClosedLoop
import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.Coder
import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.Enhancement
import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.ErrorCorrection
import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.Frame
import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.FrameRepeat
import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.Pitch
import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.PitchRefinement
import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.PitchTracking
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

register_result "imbe-pitch-tracking" where
  title := "Pitch tracking in the Project 25 IMBE encoder"
  topic := "signal processing"
  original := true
  sources := [
    { paper := TIA102BABA,
      theorem := "The initial pitch estimate, equations (10) to (23) and Flow Charts 2 to 4 \
        (definitions)",
      locator := "Sections 5.1.2 to 5.1.4, pp. 12-16; Annex K, pp. 99-103" }
  ]
  theorems := [
    Cslib.IMBE.isLeast_forwardError,
    Cslib.IMBE.initialPitch_error_le
  ]
  corollaries := [
    Cslib.IMBE.initialPitch_mem,
    Cslib.IMBE.initialPitch_error_eq,
    Cslib.IMBE.forwardPitch_mem,
    Cslib.IMBE.apply_forwardPitch_le,
    Cslib.IMBE.bestNear_le,
    Cslib.IMBE.bestPeriod_le
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked the \
    definitions, all registered statements and the entry against the page images of the standard, \
    also by a simulation written from the flow charts: in full at commit 2b2549a46af9, and the \
    later changes at commit b2c3ef36e470. Records: \
    https://github.com/cslib-community/cslib-frontier/pull/23421#issuecomment-8127840890 and \
    https://github.com/cslib-community/cslib-frontier/pull/23421#issuecomment-8127868728"
  scope := "The standard gives the algorithm; the theorems are not in it. The error functions of \
    the frames are any real functions, and periods are counted in half samples. The first theorem \
    says that a search over one frame at a time finds the least forward cumulative error over all \
    allowed periods of the next two frames. The second says that the cumulative error of the \
    estimate is at most 0.48, or at most 3.5 times the forward cumulative error of any period. The \
    estimate is one of the 203 periods of the standard if that of the frame before is. That \
    estimate and the sum of the errors of the two frames before are parameters. Among periods with \
    the same error the shortest one is taken, and a fraction of a period between two half samples \
    is rounded up, as in the flow charts. The conditions (18) and (19) compare products, as in the \
    flow charts; the text has quotients, which is the same for positive errors. How the error \
    function is computed from the speech, the refinement of the estimate and the running time are \
    not included."

register_result "imbe-pitch-refinement" where
  title := "Pitch refinement in the Project 25 IMBE encoder"
  topic := "signal processing"
  original := true
  sources := [
    { paper := TIA102BABA,
      theorem := "The pitch refinement, equations (24) to (30) and Flow Chart 12 \
        (definitions)",
      locator := "Section 5.1.5, pp. 16-17; Annex K, pp. 117-118" }
  ]
  theorems := [
    Cslib.IMBE.encodePitch_refinedPitch_le,
    Cslib.IMBE.refinementError_refinedPitch_eq_zero
  ]
  corollaries := [
    Cslib.IMBE.exists_refinedPitch_eq,
    Cslib.IMBE.period_refinementCandidate_mem_Icc,
    Cslib.IMBE.abs_period_refinementCandidate_sub_le,
    Cslib.IMBE.lastBin_mem_Icc,
    Cslib.IMBE.refinementError_synthetic
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked the \
    definitions, the statements and the entry against the page images of the standard, also by a \
    simulation of the candidates: in full at commit efd5a8a7339c, and the later changes at \
    commit 73954935b53f. Records: \
    https://github.com/cslib-community/cslib-frontier/pull/23468#issuecomment-8129320061 and \
    https://github.com/cslib-community/cslib-frontier/pull/23468#issuecomment-8129331402"
  scope := "The standard gives the algorithm; the theorems are not in it. The spectrum is any \
    sequence of complex numbers and the initial estimate any of the 203 periods of the standard. \
    The first theorem says that the refined frequency has one of the 208 valid codes. The second \
    says that if the spectrum is harmonic for one of the ten candidates, with any amplitudes, the \
    refined frequency has the error zero; it need not be that candidate. The window is \
    nonnegative, not zero and supported on 221 samples. The corollaries say that the refined \
    frequency is the candidate with the least error, and the one with the shortest period among \
    several, that the periods of all candidates are between 19.875 and 123.125 samples and within \
    9/8 samples of the initial estimate, that the sum of the error ends between the bins 99 and \
    117, and that a harmonic spectrum has the error zero at its own frequency. Speech is not \
    exactly harmonic, and nothing is claimed about the accuracy of the pitch for it. Rounding and \
    the running time are not included."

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
    nearest codeword; the standard does not fix a method. The estimate of the number of errors and \
    the repetition of frames have the entry imbe-frame-repeat. The encryption is not included."
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-166 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked the \
    definitions and the entry at commit cf4bb6e954 against the standard: both generator \
    matrices, all 144 entries of Annex H, equations (84) to (94), and a simulation written from \
    the standard. The agent fable-source-checker-168 checked the later change of the vectors to \
    one structure at commit 9e09f249ee. Records: \
    https://github.com/cslib-community/cslib-frontier/pull/22984#issuecomment-8102153976 and \
    https://github.com/cslib-community/cslib-frontier/pull/23002#issuecomment-8103515377"

register_result "imbe-frame" where
  title := "The Project 25 IMBE decoder finds the quantizer values of a transmitted frame"
  topic := "signal processing"
  sources := [
    { paper := TIA102BABA,
      theorem := "The decoder reverses the bit manipulations of the encoder, Figures 20 and 21; \
        it finds the number of harmonics from the pitch code",
      locator := "Section 6.1, p. 24; Section 7, pp. 37-45; Annex H, p. 94" }
  ]
  theorems := [
    Cslib.IMBE.decodeFrame_encodeFrame
  ]
  corollaries := [
    Cslib.IMBE.receivedCount_of_burst,
    Cslib.IMBE.testBit_decodeFrame_of_burst
  ]
  scope := "The encoder gives the 144 transmitted bits of the quantizer values of a frame. The \
    theorem says that the decoder finds each value that fits in its number of bits, from the \
    transmitted bits alone, if the pitch code is one of the 208 codes of the standard and the \
    encoder uses the number of harmonics of this code. The standard says this without a proof. \
    The corollaries are not in the standard: if all the wrong bits are in three consecutive \
    symbols, the decoder finds the number of harmonics and all the bits of the values except \
    those in the last vector, which has no protection. The estimate of the number of errors and \
    the repetition of frames have the entry imbe-frame-repeat. The encryption is not included."
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-168 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked the \
    definitions and the entry at commit 9e09f249ee against the standard, by reading each step \
    and by a simulation of the whole path written from the standard; the bit counts of the \
    values were taken from the library. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23002#issuecomment-8103515377"

register_result "imbe-frame-repeat" where
  title := "Frame repeats and muting of the Project 25 IMBE decoder"
  topic := "signal processing"
  original := true
  sources := [
    { paper := TIA102BABA,
      theorem := "Equations (95) to (104) and the muting rule of Section 7.8 (definitions); \
        the initial estimate of the error rate in Annex A",
      locator := "Section 7.6, pp. 45-46; Section 7.7, pp. 46-47; Section 7.8, p. 47; \
        Annex A, p. 64" }
  ]
  theorems := [
    Cslib.IMBE.totalErrors_le,
    Cslib.IMBE.not_isMuted_run_of_length_le,
    Cslib.IMBE.not_isMuted_run_of_clean,
    Cslib.IMBE.not_isRepeat_of_burst
  ]
  corollaries := [
    Cslib.IMBE.errorRate_run_lt,
    Cslib.IMBE.isMuted_run_replicate,
    Cslib.IMBE.exists_totalErrors_eq_fifteen,
    Cslib.IMBE.params_next_of_burst
  ]
  scope := "The definitions follow the text of Sections 7.6 to 7.8. None of the theorems is in \
    the standard. The decoder corrects at most 15 errors in a frame, because the Golay and \
    Hamming codes are perfect, so the estimate of the error rate stays below 0.1095. From the \
    initial estimate 0 of Annex A the decoder does not mute in the first 31 frames, and a frame \
    with 15 corrected errors received 32 times makes it mute. From any estimate it reaches, five \
    frames without corrected errors end the muting. For a frame sent by the encoder with \
    one of the 208 valid pitch codes, whatever its number of harmonics, all errors within three \
    consecutive symbols cause no frame repeat. Equation (98) writes the estimate without an \
    index; the definitions use that of the current frame, which Section 7.6 names as \
    controlling the frame repeat. \
    The model parameters are of any type, and a repeated or muted frame keeps those of the \
    previous frame; the comfort noise of the muting is not modelled. The estimate is a real \
    number, updated after every frame, also a repeated or muted one. Flow Chart 9 differs from \
    the text: its repeat test is a total of at least 11 and a first count of at least 2, it \
    splits the invalid pitch codes into three branches, and it has tests for a fourth \
    consecutive invalid frame and for an estimate of at least 0.085. The flow chart is not \
    formalized."
  review := .recorded

register_result "imbe-adaptive-smoothing" where
  title := "The adaptive smoothing of the Project 25 IMBE decoder"
  topic := "signal processing"
  original := true
  sources := [
    { paper := TIA102BABA,
      theorem := "Equations (111) to (116) (definitions)",
      locator := "Section 8, p. 48; Section 9, pp. 48-50" }
  ]
  theorems := [
    Cslib.IMBE.sum_smoothAmplitude,
    Cslib.IMBE.smoothAmplitude_eq_self,
    Cslib.IMBE.smoothVoicing_eq_self
  ]
  corollaries := [
    Cslib.IMBE.amplitudeLimit_eq_or_le,
    Cslib.IMBE.le_amplitudeLimit,
    Cslib.IMBE.lt_voicingThreshold
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked the \
    definitions, the statements and the entry at commit 8922ec157748 against the page images of \
    the standard, and by a simulation of 100000 frames. Later changes are to the wording only. \
    Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23472#issuecomment-8129589314"
  scope := "The definitions follow the text of the standard. None of the theorems is in it. \
    The sum of the smoothed amplitudes is the smaller of the sum of the amplitudes and the limit \
    (115), if the limit is not negative. The limit is 20480 for a good frame, and otherwise it \
    is that of the previous frame plus 6000 minus 300 for each corrected error. The decoder \
    corrects at most 15 errors in a frame, so in this case the limit grows by at least 1500, and \
    it never falls below 20480 once it has reached it. So a frame whose amplitudes have a sum \
    below 20480 is not scaled, whatever the number of errors, if the limit of the previous frame \
    is at least 20480. The threshold (112) for the voicing is above 44.7, because the local \
    energy (111) is at least 10000, so the decoded voicing of a harmonic with an amplitude of at \
    most 44.7 is kept. Annex A has no initial value for the limit, which a first frame with more \
    than six corrected errors needs if it is not repeated. The theorems on the limit assume that \
    the previous one is at least 20480, as it is after every good frame. They are about one \
    frame, and do not say whether the limit is updated in a repeated or muted frame; Flow Chart \
    9 computes it only in the other frames. Nothing is claimed about the quality of the speech."

register_result "imbe-closed-loop" where
  title := "The errors of the Project 25 IMBE amplitude coder do not build up over the frames"
  topic := "signal processing"
  original := true
  sources := [
    { paper := TIA102BABA,
      theorem := "The coder of the spectral amplitudes with prediction from the decoded frame \
        before, equations (52) to (57) and (75) to (79) (definitions)",
      locator := "Sections 6.3 and 6.4, pp. 26-35" },
    { paper := GershoGray1992,
      theorem := "Theorem 7.3.1 (background; the first corollary is its case for this coder)",
      locator := "Section 7.3, p. 209" }
  ]
  theorems := [
    Cslib.IMBE.sum_sq_decode_encode_amplitudeCoder_sub_le
  ]
  corollaries := [
    Cslib.IMBE.decode_encode_amplitudeCoder_sub,
    Cslib.IMBE.decode_amplitudeCoder,
    Cslib.IMBE.abs_decode_amplitudeCoder_sub_le
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked all \
    registered statements, the definitions and the entry at commit 68117465874d against the \
    sources: the page images of the book and of pp. 27 and 35 of the standard, and the text of \
    its pp. 26 and 34. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23376#issuecomment-8126339414 \
    It then checked the changed statements and the scope at commit 35302b7f1273. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23376#issuecomment-8126356916"
  scope := "The standard describes the coder; the error bounds are not in it. The first \
    corollary is the case of Theorem 7.3.1 of Gersho and Gray for this coder; the theorem itself \
    has the entry predictive-quantization. The theorem bounds the energy of the error of the \
    decoded logarithms of the amplitudes, in every frame whose prediction residuals are within \
    the ranges of the quantizers. The bound depends on the step sizes and on the coefficients \
    without bits in this frame, and there is no condition on the other frames. The number of \
    harmonics is at least six and may change in every frame. Frame zero is the state before the \
    first coded frame. The standard starts it with all amplitudes one and 30 harmonics; here it \
    is arbitrary. The last corollary adds an error that dies out if the decoder starts with \
    other amplitudes than the encoder. All values are real numbers. Channel errors, the \
    repetition of frames and the coding of the number of harmonics are not included."

register_result "imbe-amplitude-enhancement" where
  title := "The amplitude enhancement of the Project 25 IMBE decoder keeps the energy"
  topic := "signal processing"
  sources := [
    { paper := TIA102BABA,
      theorem := "The enhancement of the spectral amplitudes, equations (105) to (110)",
      locator := "Section 8, pp. 47-48" }
  ]
  theorems := [
    Cslib.IMBE.amplitudeEnergy_enhance,
    Cslib.IMBE.enhance_mem_Icc
  ]
  corollaries := [
    Cslib.IMBE.weightRatio_pos,
    Cslib.IMBE.mul_harmonicCount_lt_pi,
    Cslib.IMBE.enhance_const_mul
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked the \
    definitions, all registered statements and the entry against the page images of Section 8, \
    and tested them numerically on random frames: in full at commit 8cc3a3e32897, and the later \
    changes at commit c38efc6af377. Records: \
    https://github.com/cslib-community/cslib-frontier/pull/23441#issuecomment-8128551967 and \
    https://github.com/cslib-community/cslib-frontier/pull/23441#issuecomment-8128569845"
  scope := "The standard gives the formulas and says that the scaling removes the difference in \
    energy; it has no proofs, and the other results are not in it. The amplitudes are real \
    numbers. The first theorem says that the enhanced amplitudes have the same sum of squares as \
    the decoded ones, for any amplitudes and any frequency. The second says that the enhanced \
    amplitude of each of the harmonics 1 to L is between 5/12 and 12/5 times the decoded one, if \
    that is not negative. Both use only that the weights are limited to the interval from 0.5 to \
    1.2. The first corollary says that the quotient under the fourth root in (107) and its \
    denominator are positive if some amplitude is not zero and all harmonics are below half the \
    sampling rate. The second says that the number of harmonics of the standard satisfies the \
    last condition for every frequency. The third says that louder amplitudes give the same \
    enhanced amplitudes, louder by the same factor, which may be zero. The local energy (111), \
    the smoothing of the amplitudes and any claim about how the speech sounds are not included."
