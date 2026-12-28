/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Topology.Ultralimit.Approximation

/-!
# Collected results: ultralimits of constant families and of convergent metric spaces
-/

register_result "ultralimit-constant-proper" where
  title := "The ultralimit of a constant family at a proper space is the space itself"
  topic := "metric geometry"
  sources := [
    { paper := BridsonHaefliger1999,
      theorem := "I.5.55 Remarks, first sentence",
      locator := "Chapter I.5, p. 79" }
  ]
  theorems := [Cslib.Ultralimit.exists_isometryEquiv_const]
  review := .agentReviewed
  reviewNote := "Agent source check (not human review) by fable-reviewer-186, a non-author \
    agent in a separate context, on 2026-12-27 against Bridson–Haefliger 1999 (PDF SHA-256 \
    d30290bc): read printed pp. 72–79 from page images and the definition of isometry on p. 2 \
    from the OCR text. The first sentence of Remarks I.5.55 (p. 79), with Definitions I.5.47 \
    (p. 78) and I.5.50 (p. 79), matches the theorem, which is more general in the ultrafilter \
    and the index type."
  scope := "For a proper metric space Y, a base point p and any ultrafilter on any index type, the \
    map sending y to the class of the constant family at y is an isometry of Y onto the pointed \
    ultralimit of the constant family. The source states this for sequences and non-principal \
    ultrafilters on the natural numbers, and does not name the base points; the constant base \
    point p is used here. The rest of I.5.55, that the ultralimit of a countably \
    infinite discrete space is uncountable and discrete, is registered under \
    `ultralimit-constant-discrete-uncountable`."

register_result "ultralimit-constant-discrete-uncountable" where
  title := "The non-principal ultralimit of a constant infinite {0, 1}-discrete space is \
    uncountable and discrete"
  topic := "metric geometry"
  sources := [
    { paper := BridsonHaefliger1999,
      theorem := "I.5.55 Remarks, sentences 2–3",
      locator := "Chapter I.5, p. 79" }
  ]
  theorems := [
    Cslib.Ultralimit.dist_eq_one_of_ne,
    Cslib.Ultralimit.not_countable_const_of_discrete
  ]
  review := .recorded
  scope := "If `ω`-almost every factor carries the `{0, 1}`-valued discrete metric, their pointed \
    ultralimit carries the `{0, 1}`-valued discrete metric (`dist_eq_one_of_ne`, over any \
    ultrafilter on any index type). For any infinite `{0, 1}`-valued discrete pseudometric space \
    Y and any non-principal ultrafilter on the natural numbers, the pointed ultralimit of the \
    constant sequence at Y is uncountable (`not_countable_const_of_discrete`), and an inline \
    concrete witness on `List Unit` proves completeness of the `{0, 1}`-discrete metric and \
    non-existence of an isometry, showing properness in `exists_isometryEquiv_const` cannot \
    be weakened to completeness. The source states this for a countably infinite set with the \
    discrete metric; the theorem holds for every infinite set."

register_result "ultralimit-approximating-spaces" where
  title := "Ultralimits of convergent metric spaces are isometric to the limit"
  topic := "metric geometry"
  original := true
  sources := []
  theorems := [
    Cslib.Ultralimit.IsApproximation.exists_isometryEquiv,
    Cslib.Ultralimit.exists_isometryEquiv_of_eventually_approx,
    Cslib.Ultralimit.nonempty_isometryEquiv_of_tendsto_toGHSpace
  ]
  scope := "Independent formulations of the classical fact that ultralimits extend \
    Gromov–Hausdorff limits (BridsonHaefliger1999, Exercise I.5.52, p. 79); no source coverage is \
    claimed. If maps from pointed spaces to a proper space Y have distortion tending to zero on \
    balls and come close to every point of Y, a complete ultralimit is isometric to Y. For \
    sequences and non-principal ultrafilters on the natural numbers, such maps are only needed \
    separately for each radius and error, and the base point goes to the base point. For compact \
    spaces converging in Mathlib's Gromov–Hausdorff space along any ultrafilter, the ultralimit is \
    isometric to the limit. Exercise I.5.52 instead assumes proper spaces with a pointed \
    Gromov–Hausdorff limit, read as convergence of closed balls about the base points \
    (Definition I.5.43, p. 76); its convergence is not compared with the one used here."
