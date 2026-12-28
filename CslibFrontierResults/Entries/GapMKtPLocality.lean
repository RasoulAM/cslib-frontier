/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Kolmogorov.MKtP.Locality

/-! # `Gap-MKtP` in a local Formula-XOR class -/

register_result "gap-mktp-local-xor-formulas" where
  title := "Chen–Hirahara–Oliveira–Pich–Rajgopal–Santhanam: Gap-MKtP has oracle Formula-XOR \
    formulas with N oracle gates of fan-in poly(s) and adaptivity 1"
  topic := "meta-complexity"
  sources := [
    { paper := ChenHiraharaOliveiraPichRajgopalSanthanam2020,
      theorem := "Proposition 63, [OPS19] Gap-MKtP bullet",
      locator := "arXiv:1911.08297v1 (52 pp. full version matching TR19-168), Appendix A.2, \
        p. 52; Section 2.5, Definition 11, p. 13" }
  ]
  theorems := [
    Cslib.Kolmogorov.localXorFormulaClass_gapMKtP_linear,
    Cslib.Kolmogorov.localXorFormulaClass_gapMKtP
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against CHOPRS2020 \
    (arXiv:1911.08297v1, Appendix A.2, Proposition 63 [OPS19] Gap-MKtP bullet, p. 52; Section 2.5, \
    Definition 11, p. 13): faithful. All Definition 11 parameters ([N, poly(s), 1] and Formula-XOR \
    size N*poly(s)) match the source, with the stronger threshold range and lack of EXP oracle \
    claim clearly documented in scope. Pinned source: https://arxiv.org/pdf/1911.08297.pdf \
    (arXiv:1911.08297v1, 52 pp. full version matching TR19-168, SHA-256 e3851494208edda6)."
  scope := "Unconditional, nonuniform. For all thresholds s₁ ≤ s₂ (functions of the input length \
    N, no gap needed), one fixed oracle and, at each length N, an oracle formula over parities of \
    the input with at most N oracle gates and adaptivity 1 separates Kt ≤ s₁ from Kt > s₂. Each \
    oracle gate has fan-in at most 7·s₁(N) + 12, the source's poly(s), and there are at most \
    N·(7·s₁(N) + 12) + 1 leaves, constants counted. The second theorem has fan-in at most \
    s₁(N) + 6·size(N) + 6 (size is the bit length) and at most N·(s₁(N) + 6·size(N) + 6) + 1 \
    leaves. The source assumes a constructive s ≤ 2^(βn), which is not needed here. No complexity \
    bound on the oracle is claimed, as Definition 11 allows, so this is not the EXP oracle used by \
    the Oliveira–Pich–Santhanam magnification theorem."
