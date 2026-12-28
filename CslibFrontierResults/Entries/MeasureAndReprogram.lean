/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Quantum.QROM.MeasureReprogram

/-!
# Collected results: Measure-and-Reprogram in the QROM

Result registry entry accompanying `CslibFrontier.Crypto.Quantum.QROM.MeasureReprogram`.
-/

open Cslib.Crypto.QROM

register_result "dfms2019-measure-and-reprogram" where
  title := "Measure-and-reprogram bound and non-adaptive single-round Fiat–Shamir QROM soundness"
  topic := "cryptography"
  sources := [
    { paper := DFMS2019,
      theorem := "Lemma 1, Theorem 2 (with Footnote 13 clean (2q+1)^2 bound), Theorem 8, and \
        Corollary 13",
      locator := "arXiv:1902.07556v4 (27 July 2020, 21 pp.), Section 2.2 Lemma 1 (pp. 5-7), \
        Section 2.3 Theorem 2 and Footnote 13 (p. 7), Section 3.3 Theorem 8 (pp. 9-10), and \
        Section 3.4 Corollary 13 (p. 11)" }
  ]
  theorems := [
    dfms19_measure_and_reprogram
  ]
  corollaries := [
    dfms19_pointwise_le,
    dfms19_fiat_shamir_soundness
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against DFMS2019 \
    (https://arxiv.org/pdf/1902.07556v4.pdf, arXiv:1902.07556v4, 27 July 2020, 21 pp., SHA-256 \
    36e305e50d5f): verified dfms19_measure_and_reprogram, dfms19_pointwise_le, and \
    dfms19_fiat_shamir_soundness against Section 2.2 Lemma 1 (pp. 5-7), Section 2.3 Theorem 2 and \
    Footnote 13 (p. 7), Section 3.3 Theorem 8 (pp. 9-10), and Section 3.4 Corollary 13 (p. 11)."
  scope := "Proves the exact 2q+1 single-point reprogramming telescoping identity \
    (dfms19_telescope_runAt, dfms19_telescope), the pointwise (2q + 1)^2 Cauchy-Schwarz bound \
    (dfms19_pointwise_le), the expected real-QROM measure-and-reprogram bound over uniform \
    H : ι -> α for nonempty finite α (dfms19_measure_and_reprogram), and the non-adaptive \
    single-round Fiat-Shamir false-statement soundness corollary (2q + 1)^2 * ε from statistical \
    challenge soundness (dfms19_fiat_shamir_soundness). Model scope relative to DFMS2019: \
    formalizes purely unitary sequential single-query oracle algorithms QuantumOracleAlg over \
    finite ι, V, W and nonempty finite α with a single final classical readout (outX, outZ) (no \
    intermediate measurements, parallel query rounds, or adaptive multi-round online witness \
    extraction); mrSimProb is an algebraic average over the 2q + 1 reprogramming branches rather \
    than a packaged two-stage interactive quantum simulator."
