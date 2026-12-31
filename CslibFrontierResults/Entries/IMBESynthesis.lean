/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.SynthesisPhases
import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.UnvoicedSynthesis
import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.VoicedSynthesis

/-!
# The synthesis of the IMBE speech coder
-/

register_result "imbe-voiced-synthesis" where
  title := "The voiced synthesis of the Project 25 IMBE vocoder is continuous between frames"
  topic := "signal processing"
  original := true
  sources := [
    { paper := TIA102BABA,
      theorem := "Equations (127) to (140); Annex I (definitions)",
      locator := "Section 11.3, pp. 60-62; Annex I, pp. 95-96" }
  ]
  theorems := [
    Cslib.IMBE.voicedSpeech_frameLength
  ]
  corollaries := [
    Cslib.IMBE.phaseTrack_freqShift,
    Cslib.IMBE.abs_freqShift_le_of_phaseTrack_eq
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-150 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked \
    the definitions on 2026-12-26 against TIA-102.BABA, read as page images, compared all 211 \
    values of Annex I with the formula of the window, and tested the theorems numerically with \
    its own implementation. Accepted deviations: real numbers, a formula for the window, no \
    limits on the parameters, and formulas for all integers n in place of the samples of one \
    frame. Evidence: \
    https://github.com/cslib-community/cslib-frontier/pull/22815#issuecomment-8089372185"
  scope := "The definitions are those of the standard, which does not state the results. The \
    theorem says that the formula of the voiced signal of one frame, continued to its end, \
    gives the first sample of the next frame, for any parameters of the three frames involved: \
    any amplitudes, phases, voicing decisions, fundamental frequencies and numbers of \
    harmonics. The corollaries are about the harmonics that are made as one cosine. The first \
    says that the correction (138) of the frequency makes the phase end at that of the current \
    frame up to whole turns, and the second that no correction of smaller size does. The \
    synthesis window is given by a formula, which was compared with all 211 values of Annex I \
    outside Lean. The samples are real numbers. The phases are parameters, so the noise \
    sequence (141) is not included, and neither are the unvoiced synthesis and the enhancement \
    of the amplitudes."

register_result "imbe-synthesis-phases" where
  title := "A steady voice in the Project 25 IMBE vocoder is synthesized as one periodic function"
  topic := "signal processing"
  original := true
  sources := [
    { paper := TIA102BABA,
      theorem := "Equations (117) and (127) to (141); Annex A (definitions)",
      locator := "Section 11.2, p. 58; Section 11.3, pp. 60-62; Annex A, p. 64" }
  ]
  theorems := [
    Cslib.IMBE.voicedSpeech_withPhases
  ]
  corollaries := [
    Cslib.IMBE.steadyPhase_eq_mul,
    Cslib.IMBE.abs_freqShift_withPhases_le
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-24800 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked all \
    registered statements, the definitions and the entry at commit 079c93e52245 against the page \
    images of the standard, and by simulation with its own implementation. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/24800#issuecomment-8248968082 It then \
    checked the later changes of the documentation and the entry at commit f501babb02b8. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/24800#issuecomment-8248992782"
  scope := "The phases of the harmonics in the decoder, which the sender does not transmit. The \
    definitions are those of the standard, which does not state the results. The theorem is about \
    frames that all have the same fundamental frequency, number of harmonics and amplitudes, and \
    only voiced harmonics. It says that the voiced signals of these frames are samples of one sum \
    of cosines, with the multiples of the fundamental as frequencies and the multiples of one \
    phase as phases. The frames before them and the noise are arbitrary. The other results are \
    for any frames: the steady phases (139) are multiples of that of the first harmonic, and the \
    correction (138) moves the phase over a frame by at most half a turn times the sum of the \
    unvoiced parts of the two frames. The parameters and samples are real numbers. The noise \
    samples are parameters, below 53125 in the last result, so the noise sequence (117) is not \
    part of the statements. Equation (140) does not say which frame's number of harmonics limits \
    the lowest quarter, which has no offset; here it is that of the current frame. The unvoiced \
    synthesis is not included."

register_result "imbe-unvoiced-synthesis" where
  title := "The energy of a frame of unvoiced speech in the Project 25 IMBE vocoder"
  topic := "signal processing"
  original := true
  sources := [
    { paper := TIA102BABA,
      theorem := "Equations (117) to (120) and (122) to (126) (definitions)",
      locator := "Section 11.2, pp. 58-59; Annex I, pp. 95-96" }
  ]
  theorems := [
    Cslib.IMBE.sum_norm_unvoicedFrame_sq
  ]
  corollaries := [
    Cslib.IMBE.conj_unvoicedFrame,
    Cslib.IMBE.noise_eq_iff,
    Cslib.IMBE.overlapAdd_error_eq
  ]
  review := .recorded
  scope := "The unvoiced speech of the decoder, made from noise, using the signed Option-valued \
    harmonic assignment (which returns none for non-positive fundamental frequencies). The \
    definitions are those of the standard, which does not state the results. The theorem gives \
    the energy of the 256 samples of a frame before overlap and add: the sum over the unvoiced \
    harmonics of the number of bins times the squared scaled amplitude, divided by 128. It has \
    two conditions: every unvoiced band that has a bin has one where the transform of the noise \
    is nonzero, and the last band ends below bin 128. The other results are that the samples are \
    real, that the noise generator has the full period 53125, which is an instance of the \
    criterion of Hull and Dobell (1962), and that overlap and add is the least squares estimate \
    from two frames, a method for which the standard refers to Griffin and Lim (1984). The \
    samples are real numbers. The coefficient of the windows, equation (121), is a parameter. \
    That the last band of the standard ends below bin 128 is not checked in Lean."
