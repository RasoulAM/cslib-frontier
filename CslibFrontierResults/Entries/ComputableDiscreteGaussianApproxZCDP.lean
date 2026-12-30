/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.ComputableDiscreteGaussianApproxZCDP

/-!
# Collected results: midpoint-symmetric Rényi contraction and `sampleZ` approx-zCDP bridge
-/

register_result "computable-samplez-approx-zcdp-bridge" where
  title := "Midpoint-symmetric discrete Gaussian Rényi contraction and approximate-zCDP TV-slack \
    bridge for computableDiscreteGaussian"
  topic := "differential privacy"
  original := true
  sources := []
  theorems := [
    Cslib.Privacy.renyiDiv_filter_discreteGaussian_le,
    Cslib.Privacy.approxZeroConcentratedDP_of_closeTo_discreteGaussian,
    Cslib.Privacy.approxZeroConcentratedDP_computableDiscreteGaussian,
    Cslib.Privacy.approxZeroConcentratedDP_adaptiveComposition_computableDiscreteGaussian,
    Cslib.Privacy.differentiallyPrivate_exact_computableDiscreteGaussian
  ]
  corollaries := [
    Cslib.Privacy.renyiMoment_filter_discreteGaussian_le
  ]
  review := .agentReviewed
  reviewNote := "6-point statement, originality, and soundness check (SOURCE PASS; \
    separate-context agent check, not human review) by tholop-source-samplez-approx-zcdp at \
    commit f73db89f875328e5982e115244c15074348b3d03 (meaning hash 3c0fcc92adde0ed4; full \
    6-point report in PR description): confirmed original := true, sources := [] \
    appropriateness, exact mechanism identity with IsPPTOn-certified computableDiscreteGaussian, \
    non-vacuity (genuinely adaptive 2-round witness with δ < 1 / 2), and standard-axiom purity \
    across all 6 registered theorems."
  scope := "Library-original synthesis (original := true, sources := []) proving that \
    midpoint-symmetric conditioning of 1-D discrete Gaussians contracts every finite-order Rényi \
    divergence D_α (1 < α), transferring arbitrary CloseTo approximations of discreteGaussian \
    into ApproxZeroConcentratedDP with the exact ideal zCDP parameter ρ = Δ² / (2 σ²) and \
    explicit cutoff-radius R ≥ Δ / 2 failure slack, and specializing to computableDiscreteGaussian \
    (1 ≤ sSq, 8 * (2 * tail + 6) ≤ 2 ^ prec) to yield (π Δ² / sSq, sampleZApproxZCDPDelta)-approx \
    zCDP, k-round adaptive sequential composition via ApproxZeroConcentratedDP.adaptiveComposition \
    (additive ρ_i and multiplicative survival failure 1 - ∏ (1 - δ_i)), and a sharper single-shot \
    (ε, discreteGaussianDelta + (1 + exp ε) · sampleZTVSlack)-DP guarantee via CKS20 Theorem 7."
