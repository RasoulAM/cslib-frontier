/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.TreeReconstruction.Graft

register_result "tree-graft" where
  title := "Grafting two nonnegative limbs preserves old cuts and adds two pendant cuts"
  topic := "metric geometry"
  original := true
  sources := []
  theorems := [Cslib.Algorithms.Lean.TreeReconstruction.WeightedTree.graft_spec]
  scope := "Rooted binary trees with distinct leaf labels and nonnegative rational lengths. \
    Inspired by Maclagan–Sturmfels (2014 draft), Lemma 4.3.6, p. 173. The old leaf already \
    marks the attachment point. No edge subdivision or recursive reconstruction is claimed."
