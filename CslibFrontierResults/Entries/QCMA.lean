/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.QMA.MA

/-!
# Collected results: ordinary quantum verification of classical witnesses
-/

register_result "aharonov-naveh-ordinary-qcma" where
  title := "MA ⊆ QCMA ⊆ QMA"
  topic := "quantum complexity"
  sources := [
    { paper := AharonovNaveh2002,
      theorem := "Claim 1",
      locator := "arXiv:quant-ph/0210077v1, §2, p. 3 (Definition 4 and Claim 1)" }
  ]
  theorems := [Cslib.Complexity.QCMA_subset_QMA]
  corollaries := [Cslib.Complexity.MA_subset_QCMA]
  scope := "Ordinary decision classes for arbitrary injective bit-string encodings, with \
    completeness 2/3 and soundness 1/3. The quantum verifier uses the library's polynomial-time \
    uniform Hadamard–Toffoli circuit family. The final measurement ignores an untouched basis \
    label in place of measuring the witness at the start. QMA soundness quantifies over all unit \
    witnesses. No gate-set equivalence, promise variant, or oracle result is asserted."
