/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Geometry.Orthogonal.PeriodicVertexFan

/-! # Degree-three periodic vertex normalization -/

register_result "periodic-degree-three-normalization" where
  title := "Degree-three vertex normalization in planar orthogonal periodic drawings"
  topic := "computational geometry"
  sources := [
    { paper := Tromino2025, theorem := "Lemma 2.3",
      locator := "arXiv:2509.07906v1, section 2.2, Lemma 2.3 and Figures 5–6" }
  ]
  theorems := [Cslib.Orthogonal.PeriodicDrawing.exists_degreeThree_normalization]
  scope := "One or two periods, with a finite list of named protovertices and indexed protoedges. \
    The chosen edge end is specified at each degree-three protovertex and used in all its copies. \
    The construction replaces the local neighborhoods in an orthogonal drawing while preserving \
    real planarity, locality when present, and the original graph. The integer period and vertex \
    placements scale by 32, so the rational placements are preserved. The construction allows \
    vertices of degree four as well as the paper's maximum-degree-three input."
