/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.PCP.TwoProverGame.AlmostSynchronous
import CslibFrontier.Computability.PCP.TwoProverGame.AlmostSynchronousReduction
import CslibFrontier.Computability.PCP.TwoProverGame.SynchronousCorrelation

/-! # Spectral rounding of almost-synchronous strategies -/

register_result "almost-synchronous-projective-spectral-mixture" where
  title := "Vidick: finite projective mixture of almost-synchronous symmetric strategies"
  topic := "nonlocal games"
  sources := [
    { paper := Vidick2022, theorem := "Theorem 3.1",
      locator := "arXiv:2103.02468v3, pp. 11 and 14–16, equations (19)–(20)" }
  ]
  theorems := [
    Cslib.PCP.QuantumStrategy.exists_projective_spectral_mixture,
    Cslib.PCP.QuantumStrategy.partialTraceRight_pureState_ofSpectralCut,
    Cslib.PCP.QuantumStrategy.spectralCutDensity_isDensityMatrix
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Vidick 2022 \
    (arXiv:2103.02468v3, SHA-256 89e6584d, Thm. 3.1 pp. 11 and 14-16, eqs. (19)-(20)). Verified \
    all three theorems in AlmostSynchronous.lean and Schmidt/SpectralRounding definitions match \
    Theorem 3.1 with explicit bound 9*delta + 10*sqrt(2*delta)."
  scope := "A finite symmetric tensor-product strategy in its joint Schmidt basis, with arbitrary \
    finite outcome and question sets and a question law given by a PMF. The cut probabilities and \
    totally mixed component densities depend only on the original spectrum. The weighted reduced \
    densities recover the original reduced state exactly. The projective components are \
    synchronous. Their average squared state-dependent error is at most 9δ + 10√(2δ). The defect δ \
    is one minus the average diagonal answer agreement. The finite convex sum follows the remark \
    after Theorem 3.1. This entry covers the symmetric-strategy theorem."

register_result "almost-synchronous-arbitrary-projective-spectral-mixture" where
  title := "Vidick: finite projective mixtures for either marginal of an arbitrary strategy"
  topic := "nonlocal games"
  sources := [
    { paper := Vidick2022, theorem := "Corollary 3.2",
      locator := "arXiv:2103.02468v3, p. 12" }
  ]
  theorems := [
    Cslib.PCP.QuantumStrategy.exists_alice_projective_spectral_mixture,
    Cslib.PCP.QuantumStrategy.exists_bob_projective_spectral_mixture
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Vidick 2022 \
    (arXiv:2103.02468v3, SHA-256 89e6584d, Corollary 3.2 p. 12). Verified \
    exists_alice_projective_spectral_mixture and exists_bob_projective_spectral_mixture and \
    synchronyDefect definitions match Corollary 3.2 with explicit bound 18*delta + 20*sqrt(delta)."
  scope := "Pure finite-dimensional tensor-product strategies with possibly unequal local \
    dimensions. For either party the spectrum and basis can be chosen before the question PMF. \
    A finite mixture of synchronous projective strategies on spectral subspaces recovers that \
    party's reduced state exactly in the original local basis. The average squared state-dependent \
    measurement error is at most 18δ + 20√δ, where δ is the diagonal synchrony defect."

register_result "almost-synchronous-correlation-mixture" where
  title := "Vidick: approximation by a mixture of synchronous correlations"
  topic := "nonlocal games"
  sources := [
    { paper := Vidick2022, theorem := "Corollary 3.3",
      locator := "arXiv:2103.02468v3, pp. 12–13, equation (21)" }
  ]
  theorems := [Cslib.PCP.QuantumStrategy.exists_synchronous_correlation_mixture]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Vidick 2022 \
    (arXiv:2103.02468v3, SHA-256 89e6584d, Corollary 3.3 pp. 12-13, eq. (21)). Verified \
    exists_synchronous_correlation_mixture and Naimark dilation definitions match Corollary 3.3 \
    (strictly generalizing to arbitrary POVMs) with explicit bound 2*sqrt(2*delta) + \
    4*sqrt(18*delta + 20*sqrt(delta))."
  scope := "Finite tensor-product strategies with arbitrary POVMs and possibly unequal local \
    dimensions. The mixture is chosen for a fixed question marginal before choosing the joint \
    law with that marginal on both sides. The projective components have normalized trace \
    correlations. The mixture differs from the original joint answer probabilities by at most \
    2√(2δ) + 4√(18δ + 20√δ) in the question-averaged \
    sum of absolute differences, for diagonal synchrony defect δ under the common marginal."
