/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.DirectProductDiscrepancy

/-! # Lee–Shraibman–Špalek `γ₂` multiplicativity and direct product theorem for discrepancy -/

register_result "lee-shraibman-spalek-direct-product-discrepancy" where
  title := "Exact tensor multiplicativity of γ₂ and γ₂* and the discrepancy-method Strong \
    Direct Product Theorem"
  topic := "communication complexity"
  sources := [
    { paper := LeeShraibmanSpalek2008,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Communication.PublicCoin.ecomplexityFun_tuplePow_dotProduct_lower_bound,
    Cslib.Communication.PublicCoin.Solves.successProb_tuplePow_quadForm_le
  ]
  corollaries := [
    Cslib.Communication.gamma2Norm_kronecker,
    Cslib.Communication.gamma2Dual_kronecker,
    Cslib.Communication.gamma2Norm_tensorPow,
    Cslib.Communication.gamma2Dual_tensorPow,
    Cslib.Communication.discrepancy_xorSubsetPow_le_gamma2Dual_pow,
    Cslib.Communication.discrepancy_xorPow_le_mul_discrepancy_pow,
    Cslib.Communication.PublicCoin.Solves.successProb_tuplePow_le_gamma2Dual,
    Cslib.Communication.PublicCoin.Solves.successProb_tuplePow_le_discrepancy
  ]
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified): all \
    definitions (gamma2Norm, gamma2Dual, weightedSign, pmfPow, tuplePow, xorPow) and ten \
    registered theorems/corollaries have no visible internal Lean defects, but \
    LeeShraibmanSpalek2008 (IEEE CCC 2008 pp. 71-80) is paywalled and could not be retrieved. Not \
    human review."
  scope := "Proves exact Kronecker-product and k-fold tensor-power multiplicativity for the \
    factorization norm γ₂ and its dual γ₂* via strong conic duality (Hahn–Banach separation on \
    the PSD cone) and real contraction Kronecker stability, the multiplicative direct product \
    bound discrepancy (pmfPow ν k) (xorPow f k) ≤ (4 * K_G * discrepancy ν f)^k, and the \
    discrepancy-method Strong Direct Product Theorem for depth-≤c public-coin protocols \
    computing tuplePow f k (s ≤ (81 / 128)^(k / 4) + \
    2^c * (4 * K_G * discrepancy ν f)^(k / 4 + 1)), \
    with explicit tight instantiations for Inner Product IP_n^k (Ω(k · n)), Hadamard functions \
    H^k, and GF(2) quadratic forms (quadForm Q)^k. This is the discrepancy-method SDPT \
    (non-trivial when 4 * K_G * discrepancy ν f < 1), not a general randomized communication \
    SDPT."
