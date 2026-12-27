/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.HarmonicFit
import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.PitchError

/-!
# The analysis of the IMBE speech coder
-/

register_result "imbe-harmonic-fit" where
  title := "The harmonic fit of the Project 25 IMBE vocoder is optimal"
  topic := "signal processing"
  sources := [
    { paper := GriffinLim1988,
      theorem := "Equations (5) and (8)",
      locator := "Section III, p. 1226" },
    { paper := TIA102BABA,
      theorem := "Equations (25) to (28), (30), (35) and (36)",
      locator := "Section 5.1.5, p. 17; Section 5.2, pp. 18-19" }
  ]
  theorems := [
    Cslib.IMBE.fitError_amplitude_le
  ]
  corollaries := [
    Cslib.IMBE.eq_amplitude_of_window_nonneg,
    Cslib.IMBE.voicing_mem_Icc
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-139 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked \
    the statements and definitions on 2026-12-26 against TIA-102.BABA and against Griffin and \
    Lim, read as page images, and tested them numerically with the window of Annex C. Accepted \
    deviations: sums over bins in place of the integrals of Griffin and Lim, and an arbitrary \
    spectrum and window. Evidence: \
    https://github.com/cslib-community/cslib-frontier/pull/22757#issuecomment-8085564650"
  scope := "The spectrum of a frame is compared with multiples of the moved transform of the \
    window, one multiple for each harmonic. The theorem says that the amplitudes (28) of the \
    standard have the least squared error in the bands of any consecutive harmonics. Griffin \
    and Lim state this for integrals over frequency, and the standard has the sums over bins \
    that are used here. The corollaries are not in the sources. The first says that no other \
    amplitudes have the least error, for a nonnegative window that is supported on the 221 \
    samples of the standard and not zero, and for bands at least one bin wide. The window of \
    Annex C and the fundamental frequencies of the standard satisfy this, which was checked \
    outside Lean. The second says that the voicing measure is between 0 and 1. Correction: the \
    denominator of equation (36) is printed with the spectrum at the frequency ω, in a sum over \
    the bins m. It is read as the spectrum at m, as in (35). The spectrum is \
    an arbitrary sequence, so the transform (29) of the speech is not used. The estimation of \
    the pitch, the threshold for the voicing measure and the estimation of the spectral \
    amplitudes that are coded are not included."

register_result "imbe-pitch-error" where
  title := "The pitch error function of the Project 25 IMBE vocoder"
  topic := "signal processing"
  original := true
  sources := [
    { paper := TIA102BABA,
      theorem := "The error function, equations (5) to (8) (definitions)",
      locator := "Section 5.1.1, p. 12" }
  ]
  theorems := [
    Cslib.IMBE.integral_pitchResidual,
    Cslib.IMBE.integral_pitchScale,
    Cslib.IMBE.isLeast_pitchResidual
  ]
  corollaries := [
    Cslib.IMBE.pitchResidual_two_mul,
    Cslib.IMBE.pitchError_const_mul
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked the \
    definitions, all registered statements and the entry against the page image of Section 5.1.1, \
    and tested them numerically with the window of Annex B: in full at commit 54420df6431c, and \
    the later changes at commit 394a77f5eed9. Records: \
    https://github.com/cslib-community/cslib-frontier/pull/23428#issuecomment-8128247578 and \
    https://github.com/cslib-community/cslib-frontier/pull/23428#issuecomment-8128267835"
  scope := "The standard gives the formula; the theorems are not in it. Periods are counted in \
    half samples, and the speech after the low-pass filter (9) is an arbitrary sequence. The \
    standard lists the window for the times -150 to 150 only. The definitions take a window on \
    all integers, and the results on whole periods assume that it is zero at the other times. \
    The first two theorems give the means of the numerator and the denominator of (5) for \
    samples of equal mean square whose products have mean zero, and a window normalized as in \
    (6). The two means are equal for every period. This says nothing about the mean of the \
    quotient. The third says that the numerator is the least weighted squared error of a signal \
    with the given period. It assumes a whole number of samples as period, all multiples of the \
    period in place of those up to 150 samples, and a window that gives equal weight to all \
    residue classes modulo the period. The window of the standard satisfies the last condition \
    only approximately. The first corollary has the numerator without that condition, and the \
    second says that the error function does not depend on the loudness of the speech. The \
    filter, the values of the window and the tracking of the pitch over the frames are not \
    included."
