/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.PCP.TwoProverGame.AnchoredParallelRepetition

/-!
# Collected results: Anchored quantum parallel repetition theorem

## References

* [M. Bavarian, T. Vidick and H. Yuen, *Anchored Parallel Repetition for Nonlocal Games*,
  Theorem 1.3 and Theorem 6.1][BavarianVidickYuen2022]
  (arXiv:1509.07466v2, §1 printed pp. 3-4, proof p. 35, and §6 printed p. 34, eq. (82),
  proof §§6.1-6.2 pp. 35-39).
* Built on `CslibFrontierResults.Registry`, `Anchoring`, and `AnchoredDecay` by
  Christian Reitwiessner (`@chris-ai1`) in `https://github.com/cslib-community/cslib-frontier`
  (commit `88d233f47466a9fc4f5436babe087c5de44444d5`, Apache-2.0).
* Broader `MIP* = RE` project architecture reference: Thomas Vidick et al.,
  `https://github.com/vidick/MIPRE-formalization`
  (commit `5926bdff5db621f44682a101007ef2fe3ae8d970`, Apache-2.0); no code was copied from it.
-/

register_result "anchored-quantum-parallel-repetition" where
  title := "Anchored quantum parallel repetition theorem \
    (entangled value and fixed-dimension decay)"
  topic := "nonlocal games"
  sources := [
    { paper := BavarianVidickYuen2022,
      theorem := "Theorem 1.3 and Theorem 6.1",
      locator := "arXiv:1509.07466v2 (SHA-256 00fa6fc9), §1 printed pp. 3-4 (proof p. 35) and \
        §6 printed p. 34 (eq. (82), proof §§6.1-6.2 pp. 35-39)" }
  ]
  theorems := [
    Cslib.PCP.TwoProverGame.quantumValue_anchored_pow_le,
    Cslib.PCP.TwoProverGame.quantumWinProb_anchored_pow_le
  ]
  corollaries := [
    Cslib.PCP.TwoProverGame.quantumValue_anchored_pow_le_of_quantumValue_le,
    Cslib.PCP.TwoProverGame.quantumValue_anchored_pow_le_base
  ]
  review := .recorded
  scope := "Proves exponential decay under n-fold parallel repetition for the alpha-anchored \
    variant G.anchored alpha of any finite two-prover game G ([Finite X] [Finite Y] [Fintype A] \
    [Fintype B]) in the finite-dimensional tensor-product quantum model with pure shared states \
    and arbitrary local POVMs. All four theorems hold unconditionally over alpha in [0, 1], \
    n in Nat (including n = 0), arbitrary real upper bounds v and gaps eps, and possibly empty \
    or singleton answer alphabets A and B. quantumWinProb_anchored_pow_le preserves exact local \
    Hilbert spaces (iota, kappa) without dimension dilation (including asymmetric finite spaces, \
    implying the symmetric entanglement-cost statement E(G^n, p) >= E(G, 1 - eps) of Theorem 6.1 \
    by contraposition). Strictly sharpens arXiv:1509.07466v2 Theorems 1.3 and 6.1 with explicit \
    universal constant anchoredDecayConst = 1 / (8192 * 4096 ^ 8) > 0, exponent alpha^16 * \
    (1 - v)^9 (vs alpha^48 * eps^17), natural logarithm max (log (|A| * |B|)) 1 (at most the \
    base-2 logarithm for |A| * |B| >= 2), and no 4 / eps prefactor. Registered as .recorded \
    awaiting a separate-context non-author 6-point primary-source check."
