/-
Copyright (c) 2026 Dan Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Borkhus
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Magnification.SparseWitnessNE

/-!
# Collected results: sparse magnification from `NE` circuit upper bounds (Atserias–Müller)
-/

register_result "atserias-muller-sparse-ne-magnification" where
  title := "Atserias–Müller (after Chen–McKay–Murray–Williams): if NE has circuits of size n^c, \
    every 2^(n^γ)-sparse language in NTIME[2^(n^γ)] has circuits of size n^(1+δ) for \
    γ (c + 1) < δ"
  topic := "circuit complexity"
  sources := [
    { paper := AtseriasMuller2025,
      theorem := "Theorem 12 (warm-up magnification, attributed to Chen, McKay, Murray and \
        Williams, CCC 2019)",
      locator := "arXiv:2503.24061v1, Section 2, pp. 6–7; q-sparse, Section 1.1, p. 2" }
  ]
  theorems := [Cslib.Magnification.sizeAtTop_of_NE_subset]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Atserias and \
    Muller (arXiv:2503.24061v1, Section 1.1 p. 2 and Section 2 Theorem 12 pp. 6-7): \
    sizeAtTop_of_NE_subset faithfully formalizes Theorem 12 (contrapositive form) with exact \
    quantifiers c, delta > 0, and gamma * (c + 1) < delta, using eventual circuit size SizeAtTop \
    and constant-absorbing NTIME. Pinned source: https://arxiv.org/pdf/2503.24061v1 \
    (arXiv:2503.24061v1, 24 pp., SHA-256 d9d62db075e2e5ff)."
  scope := "For real γ and δ with 0 < δ and γ (c + 1) < δ, and every language Q over Bool that \
    has at most sparseBound γ n = ⌊2^(n^γ)⌋ members of each length n ≥ 1 (and at most one of \
    length 0) and lies in NTIME encBits (n ↦ 2^⌊n^γ⌋): if every language of NE encBits has \
    De Morgan circuits of size at most m^c at all large lengths m, then Q has circuits of size \
    at most ⌊n^(1+δ)⌋ at all large lengths n. Size counts gates, constants included. Both the \
    hypothesis and the conclusion use eventual circuit size (Circuits.Boolean.SizeAtTop) rather \
    than size at every length, matching the source's asymptotic reading. The witness language \
    uses fixed-width addresses (n, t, j, p) with an all-true sentinel past the t listed rows \
    instead of the source's flat position in the concatenated list."
