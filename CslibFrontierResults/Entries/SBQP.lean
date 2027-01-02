/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.SBQP

/-!
# Small-bounded quantum computation and counting
-/

register_result "sbqp-eq-a0pp" where
  title := "SBQP equals A₀PP"
  topic := "quantum complexity"
  sources := [
    { paper := Kuperberg2015, theorem := "Proposition 2.13",
      locator := "arXiv:0908.0512v2, §2.5, pp. 8–9; definition preceding Lemma 2.12" }
  ]
  theorems := [Cslib.Complexity.SBQP_eq_A0PP]
  scope := "Total decision languages under an injective bit-string encoding. SBQP uses \
    polynomial-time length-uniform Hadamard, NOT, CNOT and Toffoli circuits and Kuperberg's \
    strict two-sided comparison with an FP fixed-point threshold, not the length-only \
    normalization in Lemma 2.12. A₀PP uses differences of verifier counts and a signed binary \
    FP threshold rather than a shifted classical success probability."
