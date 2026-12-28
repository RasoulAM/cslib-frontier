/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.SpeechCoding.HalfRate.Coder
import CslibFrontier.Algorithms.Lean.SpeechCoding.HalfRate.Prediction
import CslibFrontier.Algorithms.Lean.SpeechCoding.HalfRate.Quantizer

/-!
# The half-rate vocoder of Project 25
-/

register_result "half-rate-amplitude-coder" where
  title := "The error of the spectral amplitude coder of the Project 25 half-rate vocoder"
  topic := "signal processing"
  original := true
  sources := [
    { paper := TIA102BABA1,
      theorem := "Equations (16) to (39) and Annex C (definitions)",
      locator := "Section 4.3, pp. 7-9; Section 4.4, pp. 10-11; Annex C, p. 27" }
  ]
  theorems := [
    Cslib.HalfRate.reconstruct_averageCoeff,
    Cslib.HalfRate.sum_sq_reconstruct_sub
  ]
  corollaries := [
    Cslib.HalfRate.blockLength_spec,
    Cslib.HalfRate.sum_sq_reconstruct_sub_le,
    Cslib.HalfRate.reconstruct_add_single
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked all \
    registered statements, the definitions, the table of Annex C and the entry at commit \
    eba1919edd0d against the page images of the standard, and by simulation. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23533#issuecomment-8131681080 It then \
    checked the later changes at commit 5567292756e6. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23533#issuecomment-8131681679"
  scope := "The definitions are those of the standard, which does not state the results. The \
    transforms are for any four blocks with at least two residuals each. Without quantization \
    the decoder recovers the residuals. For any quantized values, the squared error of the \
    decoded residuals is the sum over the blocks of the length times the mean squared error of \
    the two block averages plus twice the squared error of the higher order coefficients. \
    Correction: equation (37) is off by one against Section 4.3.2; the decoder here uses the \
    higher order coefficients from the third, as the encoder does. The equation also stops at \
    the fourth coefficient, while the encoder uses the third to the sixth. The corollaries say \
    that, for 9 to 56 amplitudes, the lengths in Annex C add up to the number of amplitudes, are \
    at least two and are at most a quarter of the sum of this number and 13; they bound the \
    error by the longest block; and they give the effect of the element that is not transmitted. \
    The codebooks of Annexes D to G are in the result `half-rate-quantizers`."

register_result "half-rate-prediction-recovery" where
  title := "The decoder of the Project 25 half-rate vocoder recovers from errors in the amplitudes"
  topic := "signal processing"
  original := true
  sources := [
    { paper := TIA102BABA1,
      theorem := "Equations (26) and (40) to (45) (definitions)",
      locator := "Section 4.4.1, p. 10; Section 4.4.3, pp. 11-12" }
  ]
  theorems := [
    Cslib.HalfRate.abs_logAmplitudes_sub_le
  ]
  corollaries := [
    Cslib.HalfRate.mean_decodeLog,
    Cslib.HalfRate.decodeLog_add_const
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked all \
    registered statements, the definitions, the table of Annex C and the entry at commit \
    eba1919edd0d against the page images of the standard, and by simulation. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23533#issuecomment-8131681080 It then \
    checked the later changes at commit 5567292756e6. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23533#issuecomment-8131681679"
  scope := "The definitions are those of the standard, which does not state the results. The \
    theorem compares two decoders with different logarithms of the amplitudes and different \
    gains that then receive the same residuals and differential gains. After t frames, t at \
    least one, their logarithms differ by at most 0.65 to the power t times the length of an \
    interval that contains the differences for the harmonics of frame zero, plus 0.5 to the \
    power t times the difference of the gains. Every frame has at least one harmonic, and their \
    number may change. For at least one harmonic, the corollaries say that the mean of the \
    decoded logarithms is the gain minus half the binary logarithm of the number of harmonics, \
    and that a constant in the residuals has no effect. All frames are voice frames that are \
    decoded; repeated, silence, tone and erasure frames are not included."

register_result "half-rate-quantizers" where
  title := "The amplitude codes of the Project 25 half-rate vocoder: re-encoding and boundedness"
  topic := "signal processing"
  original := true
  sources := [
    { paper := TIA102BABA1,
      theorem := "Quantizers and their inverses, and Annexes D to G (definitions)",
      locator := "Section 4.3, pp. 7-9; Section 4.4, pp. 9-12; Annexes D to G, pp. 28-40" }
  ]
  theorems := [
    Cslib.HalfRate.encode_decode,
    Cslib.HalfRate.abs_logAmplitudes_code_le
  ]
  corollaries := [
    Cslib.HalfRate.nodup_head,
    Cslib.HalfRate.abs_decode_le
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked all \
    registered statements, the definitions and every entry of the seven tables at commit \
    07c1f7fb8fea against the standard, with its own extraction and by simulation. It asked for a \
    correction of the section number in the locator, which was made afterwards. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23669#issuecomment-8136436485 It then \
    checked the corrections and the later changes at commit 38f86f9a9919. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23669#issuecomment-8136491078"
  scope := "The definitions and the tables are those of the standard, which does not state the \
    results. Equation (37) is read as in the result `half-rate-amplitude-coder`: the decoder puts \
    the vector at the coefficients 3 to 6, where the encoder took it. The first theorem says that \
    the encoder, applied to the differential gain and the prediction residuals that the decoder \
    finds from the seven codes of a frame, gives the same codes. The code of a block with two \
    amplitudes must be zero, as in the encoder. The residuals are for any four blocks with at \
    least two amplitudes each. The second theorem says that, for any codes in all frames after \
    frame zero, also wrong ones, the binary logarithms of the decoded amplitudes, plus half the \
    binary logarithm of the number of harmonics, are at most 77 in absolute value, plus two terms \
    for the state of frame zero that decrease as 0.65 to the power t and 0.5 to the power t. The \
    bound is not sharp. Every frame has at least one harmonic. Outside 9 to 56 harmonics, the \
    residuals are those of a convention for the block lengths and not of the standard. The \
    corollaries say that the first elements of the vectors in each table are different, and that \
    no decoded residual is more than 11 in absolute value. The computations are with real \
    numbers. The standard does not say which entry to take if several are as near, and the \
    results hold for any choice. All frames are voice frames that are decoded; repeated, silence, \
    tone and erasure frames are not included."
