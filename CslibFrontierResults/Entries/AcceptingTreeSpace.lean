/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Alternation.AcceptingSpace

/-!
# Collected result: logarithmic accepting-tree space for deterministic-time deciders
-/

register_result "cks-dtime-accepting-tree-space" where
  title := "Chandra–Kozen–Stockmeyer Theorem 3.4: native decider case"
  topic := "space complexity"
  sources := [
    { paper := ChandraKozenStockmeyer1981, theorem := "Definition 2.5 and Theorem 3.4",
      locator := "JACM 28(1), printed p. 120 (PDF p. 7) and p. 122 (PDF p. 9); \
        proof printed pp. 124–125 (PDF pp. 11–12)" }
  ]
  theorems := [Cslib.Complexity.DTIME_subset_acceptingTreeASPACE]
  scope := "If T(n) ≥ n, a binary multitape decider with a common affine T(n) bound on both \
    verdicts has a binary alternating recognizer with an accepting tree in radius \
    O(Nat.size (T n) + 1) on every positive input. The statement concerns encoded instances; \
    it specifies no behavior outside the encoding's image. No time-constructibility hypothesis. \
    The space bound charges visited work cells in one accepting tree, not all branches. \
    The paper allows time-bounded recognition on positives only, counts nonblank cells, \
    and varies the alphabet to allow arbitrary positive space coefficients. The full \
    recognizer case and any constructibility-free bound on every branch are not claimed."
