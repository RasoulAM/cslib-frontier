/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.SpeechCoding.HalfRate.FrameRepeat

/-!
# Frame repeats and muting in the half-rate vocoder of Project 25
-/

register_result "half-rate-frame-repeats" where
  title := "Frame repeats and muting in the Project 25 half-rate vocoder"
  topic := "signal processing"
  original := true
  sources := [
    { paper := TIA102BABA1,
      theorem := "The frame types, the error estimation, the frame repeats and the muting, Table 4 \
        and equations (55) to (64) (definitions)",
      locator := "Section 4.1, p. 5; Sections 5.5 to 5.7, pp. 17-18; Section 7, pp. 19-21" }
  ]
  theorems := [
    Cslib.HalfRate.four_le_errors₀_or_decode_of_burst,
    Cslib.HalfRate.not_isInvalid_of_burst,
    Cslib.HalfRate.DecoderState.four_le_invalidCount_of_isMuted,
    Cslib.HalfRate.DecoderState.not_isMuted_run_of_clean
  ]
  corollaries := [
    Cslib.HalfRate.isInvalid_iff_of_burst_tone,
    Cslib.HalfRate.DecoderState.params_next_of_burst,
    Cslib.HalfRate.DecoderState.params_next_of_burst_three,
    Cslib.HalfRate.errors₀_le,
    Cslib.HalfRate.errors₁_le,
    Cslib.HalfRate.errors_deinterleave_interleave,
    Cslib.HalfRate.DecoderState.errorRate_run_le,
    Cslib.HalfRate.DecoderState.errorRate_run_lt,
    Cslib.HalfRate.DecoderState.errorRate_run_le_of_le_four
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked the \
    definitions, all statements registered at that time and the entry at commit d970cee99397 \
    against the page images of the standard, and by calculation and simulation. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23566#issuecomment-8133109623 It then \
    checked the later changes, with the two corollaries on the parameters, at commit \
    be15d138b08a. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23566#issuecomment-8133109993 It \
    checked the test for an erasure frame with the invalid tone indices, and the result on tone \
    frames in one direction, at commit 45053c57348a. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23572#issuecomment-8133285647 It then \
    checked that result in both directions at commit 79c76d7d2bf1. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23572#issuecomment-8136945253"
  scope := "The definitions are those of the standard, which gives the rules but does not \
    state the results. The first theorem says that, if all the wrong bits of a received frame \
    are in three consecutive symbols, the decoder finds four errors in the first word, which \
    makes the frame invalid, or it finds both protected vectors. The second says that, if they \
    are in two consecutive symbols, a voice frame is not invalid; a corollary says that a tone \
    frame is then invalid exactly if its index is. The third says that, if the estimate of the \
    error rate starts at zero, only four consecutive invalid frames mute the decoder in the \
    first 20 frames. The fourth says that nine or more valid frames without errors end the \
    muting, from an estimate of at most 0.14896. The corollaries say which parameters the \
    decoder uses after these bursts, and bound the numbers of errors and the estimate. The count \
    of consecutive invalid frames is over all received frames; the standard speaks of voice \
    frames. A frame whose first six bits are ones is a tone frame, and it is an erasure frame \
    only if its index is invalid. The noise of a muted frame and the speech synthesis are not \
    included."
