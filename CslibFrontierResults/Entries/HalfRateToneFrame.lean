/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.SpeechCoding.HalfRate.ToneFrame

/-!
# The tone frames of the half-rate vocoder of Project 25
-/

register_result "half-rate-tone-frames" where
  title := "The tone frames of the Project 25 half-rate vocoder"
  topic := "signal processing"
  original := true
  sources := [
    { paper := TIA102BABA1,
      theorem := "The frame types, the tone indices and the format of a tone frame, Tables 4, 9 \
        and 10 (definitions)",
      locator := "Section 4.1, p. 5; Section 7, pp. 19-21" }
  ]
  theorems := [
    Cslib.HalfRate.unpack_toneVectors_zero,
    Cslib.HalfRate.tone_of_burst
  ]
  corollaries := [
    Cslib.HalfRate.unpack_toneVectors_zero_mem_iff,
    Cslib.HalfRate.unpack_toneVectors_zero_of_dtmf,
    Cslib.HalfRate.isTone_toneVectors,
    Cslib.HalfRate.toneIndex_toneVectors,
    Cslib.HalfRate.toneAmplitude_toneVectors,
    Cslib.HalfRate.IsTone.le_unpack
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked the \
    definitions, all registered statements and the entry at commit 45053c57348a against the \
    standard, and by simulation. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23572#issuecomment-8133285647"
  scope := "The definitions are those of the standard, which describes the format of the \
    frames but does not state the results. The first theorem gives the value b 0 of a tone \
    frame: it is 120 plus three bits of the tone index. The first two corollaries say that it is \
    126 or 127, the second test of the standard for a tone frame, only for the indices with two \
    certain bits, and that it is 120 for each DTMF tone. So the two tests of the standard, which \
    it calls equivalent, are not. The second theorem says that, if all the wrong bits of a \
    received tone frame are in two consecutive symbols, the decoder finds that it is a tone \
    frame, its index, and the amplitude up to its least significant bit. The other corollaries \
    say that the decoder finds the index and the amplitude from the vectors, and that no voice \
    frame passes the first test. The standard does not say how the decoder uses the four copies \
    of the index; here it takes the first. The frequencies of the tones, their detection and \
    their synthesis are not included."
