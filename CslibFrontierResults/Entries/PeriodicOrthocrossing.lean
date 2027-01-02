/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Geometry.Orthogonal.PeriodicTrackDrawing

/-! # Local periodic orthocrossing drawings -/

register_result "periodic-local-orthocrossing" where
  title := "Local periodic orthocrossing drawings on a linear grid"
  topic := "computational geometry"
  sources := [
    { paper := Tromino2025, theorem := "Theorem 2.1",
      locator := "arXiv:2509.07906v1, section 2.1, Theorem 2.1 and Figures 2–3" }
  ]
  theorems := [
    Cslib.Orthogonal.PeriodicTrackDrawing.exists_local_orthocrossing_drawing,
    Cslib.Orthogonal.PeriodicTrackDrawing.exists_local_orthogonal_orthocrossing_drawing
  ]
  scope := "One or two periods, with indexed edges in a local finite presentation. The routes \
    are continuously simple, including closed loops, and remain in their endpoint cells. Every \
    meeting of distinct lifted edges is a shared endpoint or a proper orthogonal crossing. \
    A triple contact can occur only at a shared endpoint. All vertices, bends and crossings lie \
    on the integer grid of period at most 16·(|V|+|E|+1). The degree-at-most-four version also \
    has only horizontal and vertical segments."
