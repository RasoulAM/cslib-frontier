/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.SpeechCoding.HalfRate.FrameRepeat
import CslibFrontier.Algorithms.Lean.SpeechCoding.HalfRate.TieBreaking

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

register_result "half-rate-tie-breaking" where
  title := "Project 25 half-rate decoders can disagree about muting, because of ties"
  topic := "signal processing"
  original := true
  sources := [
    { paper := TIA102BABA1,
      theorem := "The Golay codes, the bit modulation, the error estimation and the muting, \
        equations (47) to (58) (definitions)",
      locator := "Section 5, p. 13; Sections 5.2 to 5.7, pp. 15-18" }
  ]
  theorems := [
    Cslib.HalfRate.exists_muted_and_not_muted,
    Cslib.HalfRate.abs_errorRateOf_sub_lt
  ]
  corollaries := [
    Cslib.HalfRate.IsFirstDecoder.eq_of_errors₀_lt
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-ties (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked all \
    registered statements, the definitions and the entry at commit 600137db452a against the page \
    images of the standard, and by simulation with its own implementation. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/25011#issuecomment-8249164651 It then \
    checked the later changes of the documentation and the entry at commit 5c7abed92612. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/25011#issuecomment-8249165057"
  scope := "The standard does not fix a method to decode the Golay codes and does not state the \
    results. The first theorem and the corollary compare decoders that find, for each first word \
    of a frame, the message of any nearest codeword. The number of errors in the second word is \
    then the distance to its code after the modulation for this message is removed. The first \
    theorem says that there are 41 valid voice frames and one more frame after which, from the \
    start, the estimate of the error rate of one such decoder is above the threshold 0.096 for \
    muting, while the decoder that takes the smallest message is not muted, neither for its \
    estimate nor for the number of consecutive invalid frames. The second says that the \
    estimates of two decoders differ by less than 0.06384 after any frames, if they start equal; \
    it holds for any choice of the first message, also if its codeword is not a nearest one. The \
    corollary says that decoders that take a nearest codeword find the same message if the first \
    word has fewer than four errors. How often ties happen is not included, and neither are \
    decoders with soft decisions, which the standard recommends. The standard also allows a \
    decoder to detect four errors in the first word without correcting them; only the second \
    theorem includes such decoders."
