/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.ValiantSeriesParallel
import CslibFrontier.Computability.Complexity.FineGrained.BoundedTreewidthCircuitLB

/-! # Conditional `E^NP` lower bound for Valiant series-parallel circuits under `¬NSETH` -/

register_result "nseth-valiant-series-parallel-circuit-lb" where
  title := "Conditional E^NP lower bound for linear-size Valiant series-parallel circuits \
    under ¬NSETH"
  topic := "fine-grained complexity"
  sources := [
    { paper := CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016, theorem := "Theorem 1(2)",
      locator := "ITCS 2016, Section 4, printed pp. 263-264 / PDF pp. 3-4 (ECCC TR15-148, Theorem \
        4.1(2), pp. 6-7, and Appendix B, pp. 18-20)" }
  ]
  theorems := [
    Cslib.Complexity.exists_mem_ENP_notMem_valiantSPLinearSize_of_not_NSETH
  ]
  corollaries := [
    Cslib.Circuits.exists_circuit_valiantSP_separator
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016 (ITCS 2016, Section 4, Theorem 1(2), \
    printed pp. 263-264 / PDF pp. 3-4; also checked ECCC TR15-148 Theorem 4.1(2) pp. 6-7 and \
    Appendix B pp. 18-20): verified NSETH, ENP, IsValiantSPCircuit, ValiantSPLinearSize, \
    exists_circuit_valiantSP_separator, and \
    exists_mem_ENP_notMem_valiantSPLinearSize_of_not_NSETH; all 6 points match. Pinned source: \
    Carmosino et al. ITCS 2016 camera-ready PDF \
    (https://people.csail.mit.edu/virgi/6.s078/papers/nseth.pdf, pp. 261-270, SHA-256 \
    1daefd6bf4bf5e30) and ECCC TR15-148 (Wayback archive, SHA-256 078124da384d9cd0)."
  scope := "Formalizes ¬NSETH → ∃ L ∈ ENP encBits, L ∉ ValiantSPLinearSize (fullInterpretation \
    (k := 2)) on native multi-tape Turing machine verifiers (NondeterministicSETH) and full-binary \
    B₂ circuits of linear size ≤ c * (n + 1) admitting a not-necessarily-injective non-crossing \
    level labeling on all input and gate wires (IsValiantSPCircuit). On main, NSETH is refuted \
    unconditionally via CountingNativeEndpoint.not_SETH and SETH_of_NSETH; this conditional \
    implication itself does not depend on that root."
