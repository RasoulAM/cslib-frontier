/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.SpeechCoding.HalfRate.Decoder

/-!
# The decoder of the half-rate vocoder of Project 25, from bits to amplitudes
-/

register_result "half-rate-decoder" where
  title := "The Project 25 half-rate decoder is bounded for all bits and recovers from any frames"
  topic := "signal processing"
  original := true
  sources := [
    { paper := TIA102BABA1,
      theorem := "The decoder of the spectral amplitudes, with the frame types, the frame repeats \
        and the muting (definitions)",
      locator := "Section 4.1, p. 5; Section 4.4, pp. 9-12; Sections 5.5 to 5.7, pp. 17-18" }
  ]
  theorems := [
    Cslib.HalfRate.abs_logs_run_le,
    Cslib.HalfRate.abs_logs_run_sub_le
  ]
  corollaries := [
    Cslib.HalfRate.exists_sublist_params_run,
    Cslib.HalfRate.abs_logs_run_sub_le_of_burst
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked the \
    definitions, the registered statements and the entry at commit 91c8c0c8fc1e against the \
    standard, and by simulation of decoded values. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23715#issuecomment-8139044017 It then \
    checked the second corollary and the later changes at commit 9f8e63b05cab, also by simulation \
    from received bits. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23715#issuecomment-8139044377"
  scope := "The definitions join the rules of the standard for the error correction, the invalid \
    frames, the codebooks and the prediction. The standard does not state the results. The first \
    theorem says that, from the start of the decoder and for any received frames, also wrong \
    ones, the number of harmonics for the prediction is from 9 to 56, the gain is at most 13.75 \
    in absolute value, and the binary logarithms of the decoded amplitudes, plus half the binary \
    logarithm of the number of harmonics, are at most 77 in absolute value. The second says that \
    two decoders converge: they receive any frames from the start, after which neither estimate \
    of the error rate is above 0.096, and then the same valid voice frames, with at most four \
    errors found in each. After the first of these frames the numbers of harmonics are equal, and \
    after n more the binary logarithms of the amplitudes differ by at most 336 times 0.65 to the \
    power n. The first corollary says that the state after any frames is the state after some of \
    them, which are all valid voice frames. The second says that the decoders also converge if \
    each of the common frames is a sent voice frame whose wrong bits, if any, are in two \
    consecutive symbols. The bounds are not sharp. The state is that of the last voice frame that \
    the decoder used, on which the prediction depends. The amplitudes of a silence frame, the \
    voicing decisions, the enhancement of the amplitudes, the tones and the speech synthesis are \
    not included. Equation (37) is read as in the result `half-rate-amplitude-coder`. The \
    computations are with real numbers."
