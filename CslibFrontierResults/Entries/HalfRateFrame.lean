/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.SpeechCoding.HalfRate.Frame

/-!
# The frames of the half-rate vocoder of Project 25
-/

register_result "half-rate-frames" where
  title := "The frames of the Project 25 half-rate vocoder and the bursts that its decoder corrects"
  topic := "signal processing"
  original := true
  sources := [
    { paper := TIA102BABA1,
      theorem := "The bit prioritization, the error control coding, the bit modulation and the \
        interleaving, equations (47) to (54) and Tables 5 to 8 (definitions)",
      locator := "Sections 5 to 5.4, pp. 13-17; Annex H, p. 41" }
  ]
  theorems := [
    Cslib.HalfRate.decodeFrame_encodeFrame,
    Cslib.HalfRate.testBit_decodeFrame_of_burst
  ]
  corollaries := [
    Cslib.HalfRate.decode_of_burst,
    Cslib.HalfRate.decodeVectors_of_weight_le,
    Cslib.HalfRate.exists_burst_three,
    Cslib.HalfRate.eight_le_weight_extGolayEncode,
    Cslib.HalfRate.nearestErrors_extGolayEncode,
    Cslib.HalfRate.perm_bitOrder
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked the \
    definitions, all statements registered at that time and the entry at commit a4be8a237c85 \
    against the page images of the standard, and by simulation. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23552#issuecomment-8132507684 It then \
    checked the later changes, with two more corollaries and the shared packing functions, at \
    commit 39ea275dac3f. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23552#issuecomment-8132508016"
  scope := "The definitions are those of the standard, which describes the encoder and the \
    decoder but does not state the results. The first theorem says that, without errors, the \
    decoder finds each of the nine quantizer values that fits in its number of bits. The second \
    says that, if all the wrong bits of the received frame are in two consecutive symbols, the \
    decoder finds each of the 24 protected bits. The corollaries give the same for the vectors, \
    and a frame with a burst of three symbols for which this decoder finds a wrong first vector. \
    This frame depends on the choice of the smallest message if several codewords are as near; \
    the standard does not fix a decoding method. The minimum distance of the [24,12] Golay code \
    is at least eight. The decoder counts up to four errors in the word of this code exactly and \
    corrects up to three; it then also corrects up to three in the word of the [23,12] code. The \
    meaning of the values, the frames that are not voice frames, the estimation of the error \
    rate and the repetition of frames are not included."
