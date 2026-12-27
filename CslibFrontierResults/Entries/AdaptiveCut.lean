/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.AdaptiveNechiporuk

/-!
# Adaptive cuts in Boolean decision trees
-/

register_result "adaptive-decision-tree-cut" where
  title := "Counting labelings computed by adaptive trees with prescribed query sets"
  topic := "circuit complexity"
  original := true
  sources := []
  theorems := [
    Cslib.DecisionTree.card_computed_le_of_cut,
    Cslib.DecisionTree.exists_not_computed_of_cut
  ]
  corollaries := [Cslib.Circuits.Boolean.exists_not_computed_of_leafSizeIn]
  scope := "A finite family of Boolean labelings may use a different tree per seed. Each path \
    makes one query from each prescribed level. A prefix of length p on at least 2^p D rows \
    costs one query choice per level. The suffix costs a full binary tree. Multiplying these \
    counts by the maximum number of seeds agreeing on D rows bounds the number of computable \
    seeds. The corollary fixes one fan-in-two formula per level and permits different restrictions \
    outside a block Y at different nodes. It allows up to ten leaves in Y beyond the first two \
    per formula, summed over all levels."
