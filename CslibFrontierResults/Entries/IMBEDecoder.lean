/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.Decoder

/-!
# The decoder of the full-rate vocoder of Project 25, from bits to amplitudes
-/

register_result "imbe-decoder" where
  title := "The Project 25 IMBE decoder is bounded for all bits and recovers from any frames"
  topic := "signal processing"
  original := true
  sources := [
    { paper := TIA102BABA,
      theorem := "The decoder of the spectral amplitudes, with the frame repeats and the muting \
        (definitions)",
      locator := "Section 6.4, pp. 32-35; Sections 7.6 to 7.8, pp. 45-47" }
  ]
  theorems := [
    Cslib.IMBE.abs_logs_run_le,
    Cslib.IMBE.abs_logs_run_sub_le
  ]
  corollaries := [
    Cslib.IMBE.abs_logs_run_sub_le_of_burst
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked the \
    definitions, the registered statements and the entry at commit dc50b1c17252, which is \
    6bcd95b48ccb after a rebase, against the standard, and by simulation from received bits. \
    Record: https://github.com/cslib-community/cslib-frontier/pull/23720#issuecomment-8139475130 \
    It then checked at commit 4518f4221633 that the later changes keep the statements and the \
    definitions. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23720#issuecomment-8139475458"
  scope := "The definitions join the rules of the standard for the error correction, the repeated \
    and muted frames, the quantizers and the prediction. The standard does not state the results. \
    The first theorem says that, from the start of the decoder and for any received frames, also \
    wrong ones, the number of harmonics for the prediction is from 9 to 56 and the binary \
    logarithms of the decoded amplitudes are at most 148 in absolute value. The second says that \
    two decoders converge: they receive any frames from the start, after which neither estimate \
    of the error rate is above 0.0875, and then the same frames, each with a valid pitch code, at \
    most one corrected error in the first code vector and at most 11 corrected errors in all. \
    After the first of these frames the numbers of harmonics are equal, and after n more the \
    binary logarithms of the amplitudes differ by at most 207.2 times 0.7 to the power n. The \
    corollary says that this also holds if each of the common frames is a sent frame with a valid \
    pitch code whose wrong bits, if any, are in three consecutive symbols. The bounds are not \
    sharp. The amplitudes are those before the enhancement. The voicing decisions, the \
    enhancement, the smoothing and the speech synthesis are not included. The rules for repeated \
    and muted frames are those of the text, not of the flow chart. The computations are with real \
    numbers."
