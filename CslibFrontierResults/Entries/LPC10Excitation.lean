/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.SpeechCoding.LPC10.Excitation
import CslibFrontier.Algorithms.Lean.SpeechCoding.LPC10.Parameters

/-!
# The voiced excitation of the speech codec LPC-10
-/

register_result "lpc10-excitation" where
  title := "LPC-10 voiced excitation: the harmonics and the energy of overlapping pulses"
  topic := "signal processing"
  original := true
  sources := [
    { paper := FEDSTD1015,
      theorem := "The excitation and the emphasis filters (definitions)",
      locator := "Section 3.2.3, p. 2; Sections 3.8.1 and 3.8.4, p. 8" }
  ]
  theorems := [
    Cslib.LPC10.sum_excitation_mul_fourierChar,
    Cslib.LPC10.sum_excitation_sq_mem_Icc,
    Cslib.LPC10.abs_autocorrelation_pulse_le,
    Cslib.LPC10.isLeast_isGreatest_norm_emphasis
  ]
  corollaries := [
    Cslib.LPC10.mem_Icc_of_mem_pitchTable,
    Cslib.LPC10.sum_pulse_sq,
    Cslib.DiscreteTime.sum_add_mul_fourierChar
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, passed the \
    registered statements, the definitions, the 40 values and the entry at commit a5ed1e564427, \
    in its third round. It read the page images of the standard in the first round and recomputed \
    the numbers in the first two. It took the pitch table from the library, which it had checked \
    for the entry `lpc10-stable-synthesis`. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23745#issuecomment-8141475186"
  scope := "The excitation values and the rule for the values that remain at the end of a period \
    are those of Section 3.8.1. The standard does not state the results. The first two theorems \
    are about a period with at least 20 samples that is as long as the one before it, with any \
    change of a nonzero amplitude; all pitch periods of the standard have at least 20 samples, by \
    the first corollary. The first theorem says that the transform of the excitation in the \
    period, at each harmonic of the pitch, is the amplitude times the transform of the whole \
    pulse. The second says that the energy of the period is from 97.9 to 100 percent of the \
    energy of the pulse, which the second corollary gives. The third says that the \
    autocorrelation of the pulse at each lag except 0 is at most 3.8 percent of this energy. The \
    fourth says that the smallest gain of the preemphasis and the de-emphasis together is 1/4 and \
    the largest is 31/28. The third corollary is the general fact behind the first theorem: the \
    sum of two periods of a signal samples its transform at the harmonics. The synthesis filter \
    with this excitation, the unvoiced excitation, the voicing transition, the interpolation \
    between frames and all analysis are not included. The numbers are exact."
