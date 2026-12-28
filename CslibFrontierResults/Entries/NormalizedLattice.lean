/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.SpeechCoding.LPC10.Synthesis

/-!
# The normalized lattice filter and the synthesis filter of LPC-10
-/

register_result "normalized-lattice" where
  title := "A uniform bound for the normalized lattice filter with changing coefficients"
  topic := "signal processing"
  original := true
  sources := [
    { paper := Smith2010,
      theorem := "The normalized scattering junction (definition)",
      locator := "Appendix C, Normalized Scattering Junctions, Figure C.22" },
    { paper := SmithRocchesso1997,
      theorem := "Energy in time-varying normalized waveguide networks",
      locator := "Section 4.1, p. 19" }
  ]
  theorems := [
    Cslib.LinearPrediction.Lattice.sum_next_sq,
    Cslib.LinearPrediction.Lattice.exists_abs_response_le,
    Cslib.LinearPrediction.Lattice.filter_response
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, passed the \
    registered statements, the definitions and the entry at commit 7310200e3248, in its second \
    round. It read the two pages of Smith and Sections 4, 4.1 and 4.2 of the report in the first \
    round, and it tested the statements by simulation. It did not read the paper of Gray and \
    Markel. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23762#issuecomment-8142498928"
  scope := "The sources give the rotation of one stage, with coefficients that depend on the \
    time. The chain of stages with one delay for each stage is the normalized ladder filter of \
    Gray and Markel, written out here. The first theorem is the energy balance of one sample, for \
    all reflection coefficients of magnitude at most 1; the sources state it in words for \
    networks of this kind. The second says that the output is bounded for each bounded input and \
    all stored values at the start in a bounded range, if all coefficients have magnitude at most \
    a constant less than 1. The bound is the same for all sequences of coefficients. The sources \
    do not state this result in this form. It gives the existence of a bound, not its value. The \
    third says that with constant coefficients and no stored values at the start, the prediction \
    error filter turns the output into the input times the product of the numbers sqrt(1 - k^2). \
    The effect of rounding is not included."

register_result "lpc10-changing-filter" where
  title := "LPC-10 synthesis with changing coefficients: bounded lattice, unbounded direct form"
  topic := "signal processing"
  original := true
  sources := [
    { paper := FEDSTD1015,
      theorem := "The tables of the reflection coefficients and the synthesis filter (definitions)",
      locator := "Section 3.6, pp. 4-7; Section 3.8, p. 8" }
  ]
  theorems := [
    Cslib.LPC10.exists_abs_lattice_response_le,
    Cslib.LPC10.exists_filter_alternating_unbounded
  ]
  corollaries := [
    Cslib.LPC10.IsReflection.abs_le,
    Cslib.LPC10.isReflection_alternating
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, passed the \
    registered statements, the definitions and the entry at commit 7310200e3248, in its second \
    round. It read the page images of Sections 3.6 and 3.8 of the standard in the first round. It \
    took the tables of RC(3) to RC(10) from the library, which it had checked for the entry \
    `lpc10-stable-synthesis`. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23762#issuecomment-8142498928"
  scope := "The tables are those of the standard, which does not say how to build the synthesis \
    filter and does not state the results. The first theorem says that the output of the \
    normalized lattice with 10 stages, started with no stored values, is bounded for each bounded \
    input, with the same bound for all sequences of coefficients that are decoded values or zero. \
    The second gives a sequence of such coefficients, by the second corollary, for which the \
    direct form of order 10 has an output that grows at least by the factor 4/3 in every two \
    samples after a single pulse. The coefficients of this example change at each sample, which \
    is faster than in a receiver that changes them once in a frame or pitch period; the standard \
    does not say when they change. The first theorem allows any times of change. Coefficients \
    interpolated between decoded values are not included, but the bound of `normalized-lattice` \
    applies to them. The de-emphasis, the excitation and the effect of rounding are not included."
