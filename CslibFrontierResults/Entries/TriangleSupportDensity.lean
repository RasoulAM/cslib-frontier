/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Convex.TriangleSupportDensity

register_result "triangle-support-dense-span" where
  title := "Uniform density of triangle support functions"
  topic := "convex geometry"
  sources := [
    { paper := OpenAI2026EuclideanSpectrum,
      theorem := "Lemma 5.4, Approximation by triangle support functions",
      locator := "openai/math 3344da5, build/ew.tex#L251-L255" }
  ]
  theorems := [
    Cslib.TriangleSupport.dense_span_continuousSupport
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    OpenAI2026EuclideanSpectrum (openai/math commit 3344da5, build/ew.tex#L251-L255 and paper.pdf \
    p. 26): verified Lemma 5.4 verbatim and opened onSphere, continuousSupport, and \
    dense_span_continuousSupport in TriangleSupport.lean and TriangleSupportDensity.lean; \
    statement matches uniform density on C(U, R) cleanly. Pinned source: \
    https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/\
    preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/\
    ew.tex \
    (commit 3344da5; tex SHA-256 c32803ed338b4a1a; paper.pdf SHA-256 7800f8d812fefb03)."
  scope := "On the sphere of any finite-dimensional real inner product space, the linear \
    span of support functions of triangles is uniformly dense in the continuous \
    real functions. Ordered triples of vertices include segments and points."
