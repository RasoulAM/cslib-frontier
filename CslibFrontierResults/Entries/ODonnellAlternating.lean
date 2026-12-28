/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Alternating

/-!
# Collected results: strictly layered Boolean circuits
-/

register_result "odonnell-alternating-layers" where
  title := "Layered circuits, their size and bottom width, and the depth-two normal forms"
  topic := "circuit complexity"
  sources := [
    { paper := ODonnell2014, theorem := "Definitions 4.26 and 4.27",
      locator := "arXiv:2105.10386v1, §4.5, printed pp. 103–104" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.Unbounded.Alternating.exists_circuit,
    Cslib.Circuits.Boolean.Unbounded.Alternating.eval_ofNormalForm_true,
    Cslib.Circuits.Boolean.Unbounded.Alternating.eval_ofNormalForm_false,
    Cslib.Circuits.Boolean.Unbounded.Alternating.size_ofNormalForm,
    Cslib.Circuits.Boolean.Unbounded.Alternating.width_ofNormalForm
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against ODonnell2014 \
    (arXiv:2105.10386v1, SHA-256 624b33577351, Section 4.5, Definitions 4.26 and 4.27, printed pp. \
    103-104). Verified Layers, size_ofNormalForm, width_ofNormalForm, \
    eval_ofNormalForm_true/false, and exists_circuit: all 6 points match."
  scope := "Depth d ≥ 2, one output, alternating AND/OR layers reading only the preceding \
    layer, and two literals per variable. Size counts interior gates and width is the maximum \
    first-layer fan-in. Each DNF or CNF with distinct variables per term or clause embeds at \
    depth two with unchanged value, size and width. Every layered circuit compiles into the \
    general model with AND/OR depth at most d and AND/OR cost equal to size plus one. \
    Exactly n additional gates negate the inputs. The converse layering observation on \
    p. 104 lies outside these two definitions."
