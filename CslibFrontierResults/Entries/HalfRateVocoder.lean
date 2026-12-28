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
    The codebooks of Annexes D to G and the search in them are not included."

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
