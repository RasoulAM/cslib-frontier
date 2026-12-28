/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.SpeechCoding.HalfRate.Pitch

/-!
# The pitch and voicing codes of the half-rate vocoder of Project 25
-/

register_result "half-rate-pitch-voicing" where
  title := "The pitch and voicing codes of the Project 25 half-rate vocoder"
  topic := "signal processing"
  original := true
  sources := [
    { paper := TIA102BABA1,
      theorem := "The codes of the fundamental frequency and of the voicing decisions, equations \
        (4) to (7) and the tables of Annexes A and B (definitions)",
      locator := "Sections 4.1 and 4.2, pp. 4-6; Annex A, p. 25; Annex B, p. 26" }
  ]
  theorems := [
    Cslib.HalfRate.abs_frequency_sub_le,
    Cslib.HalfRate.decodeVoicing_eq
  ]
  corollaries := [
    Cslib.HalfRate.exists_isPitchCode,
    Cslib.HalfRate.isPitchCode_frequency_iff,
    Cslib.HalfRate.harmonicCount_eq,
    Cslib.HalfRate.harmonicCount_mem_Icc,
    Cslib.HalfRate.voicingIndex_lt,
    Cslib.HalfRate.decodeVoicing_of_le
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked the \
    definitions, both tables, all registered statements and the entry at commit ecfb526def25 \
    against the standard, and in exact arithmetic. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23577#issuecomment-8133595942"
  scope := "The tables are those of the standard, which does not state the results. The first \
    theorem says that, if the period is between 19.875 and 123.125 samples, the range that the \
    standard gives, the closest frequency of the table differs from the frequency to be encoded \
    by at most 0.9 percent. The second says that, if the voicing decisions of all harmonics are \
    those of one of the first 17 vectors, the decoder finds the decision of each harmonic whose \
    amplitude is not zero, from any vector whose distance is at most that of this one, such as \
    the one that the encoder takes. The corollaries say that each frequency has a code and that \
    a frequency of the table has only its own, and give a formula for the number of harmonics in \
    the table, its range, that each harmonic of a code has an element of the voicing vectors, \
    and that the vectors from 16 are unvoiced. Equation (5) of the standard leaves out the \
    number of the harmonic, and the frequencies of its Annex A are in cycles per sample; the \
    implementation notes give the reading that is used. The estimation of the pitch and of the \
    voicing decisions, and the frames that are not voice frames, are not included."
