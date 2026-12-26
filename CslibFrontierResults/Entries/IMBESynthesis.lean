/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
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
