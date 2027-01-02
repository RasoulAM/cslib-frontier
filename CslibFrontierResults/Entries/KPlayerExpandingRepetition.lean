/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.PCP.KPlayerGame.ConnectionGraph
import CslibFrontier.Computability.PCP.KPlayerGame.ExpandingRepetition
import CslibFrontier.Probability.MarkovChain.PoincareRounding

/-!
# Collected results: Exponential parallel repetition for expanding multiplayer games
-/

register_result "dhvy-expanding-multiplayer-parallel-repetition" where
  title := "Dinur-Harsha-Venkat-Yuen exponential parallel repetition for expanding, free, \
    anchored, and connected k-player games"
  topic := "nonlocal games"
  sources := [
    { paper := DinurHarshaVenkatYuen2017,
      theorem := "Section 1.2 Definition 2, Theorem 6, and Corollary 7; Section 2 Claim 11, \
        Lemma 12, and Lemma 13; Appendix A.1-A.3",
      locator := "arXiv:1610.08349v2 (2017-06-26, SHA-256 cfb1c450), §1.2 pp. 5-8, §2.2-2.5 \
        pp. 10-14, App. A.1-A.3 pp. 15-18" }
  ]
  theorems := [
    Cslib.PCP.KPlayerGame.value_pow_le_exp_of_connectionSpectralGap,
    Cslib.PCP.KPlayerGame.value_pow_le_exp_of_isFreeGame,
    Cslib.PCP.KPlayerGame.value_pow_le_exp_of_anchored,
    Cslib.PCP.KPlayerGame.value_pow_anchored_le_exp,
    Cslib.PCP.KPlayerGame.value_pow_le_exp_of_isConnected,
    Cslib.PCP.KPlayerGame.value_pow_le_exp_of_isConnected_uniform
  ]
  corollaries := [
    Cslib.PCP.KPlayerGame.connectionSpectralGap_eq_one_div_card_of_isFreeGame,
    Cslib.PCP.KPlayerGame.pow_div_two_mul_sq_le_connectionSpectralGap_anchored,
    Cslib.PCP.KPlayerGame.div_support_ncard_le_connectionSpectralGap_of_isConnected,
    Cslib.PCP.KPlayerGame.inv_card_mul_support_ncard_cube_le_connectionSpectralGap_of_uniform,
    Cslib.PCP.KPlayerGame.connectionSpectralGap_ghzGame,
    Cslib.PCP.KPlayerGame.not_isConnected_ghzGame,
    Cslib.Probability.MarkovChain.exists_global_dist_le_sqrt_two_mul_div_spectralGap,
    Cslib.PCP.KPlayerGame.edgeDist_le_of_punctured_dist,
    Cslib.PCP.KPlayerGame.exists_local_factorization_puncturedCondLaw,
    Cslib.PCP.KPlayerGame.sum_dist_puncturedCondLaw_le,
    Cslib.PCP.KPlayerGame.sum_edgeDist_puncturedCondLaw_le
  ]
  review := .recorded
  scope := "Proves the Dinur-Harsha-Venkat-Yuen exponential parallel repetition theorem for all \
    finite k-player one-round games G : KPlayerGame P Q A with nonempty player set [Nonempty P], \
    G.value <= 1 - eps, and (k - 1)-connection spectral gap 0 <= lam <= G.connectionSpectralGap \
    (DinurHarshaVenkatYuen2017, Theorem 6 and Corollary 7): \
    (G.pow n).value <= exp (-(1 / 80000) * eps^5 * lam^2 * n / max 1 (log |Pi i, A i|)) for \
    every n : Nat. Four verified errata in arXiv:1610.08349v2 are corrected and documented: \
    (1) connectionSpectralGap uses the exact normalized-Laplacian Dirichlet form with the 1/2 \
    factor omitted from printed eq. (1) on p. 6; (2) printed Section 2.5 eq. (4) on p. 14 omits \
    the log |A| factor in its n-threshold, and we replace Proposition 10 by threshold-free \
    fourth-root Holenstein coordinate induction valid for all n : Nat; (3) Appendix A.2 Lemma 15 \
    for alpha-anchored games is replaced by an exact canonical-paths bound \
    alpha^|P| / (2 * |P|^2) <= connectionSpectralGap (G.anchored alpha) valid for all \
    alpha < 1 (fixing the printed 8k / alpha^k typo, omitted 1/k factor, and small-alpha \
    failure of (l + 1)(1 - alpha)^l <= 2); and (4) Appendix A.3 for (k - 1)-connected games is \
    replaced by the exact canonical-paths bound rho / |supp(G.questions)| (and \
    (|P| * |supp|^3)^{-1} for uniform support), fixing the counterexample on uniform path graphs \
    to printed lambda >= rho_min. Also establishes the exact spectral gap 1 / |P| for arbitrary \
    finite free games with nontrivial question support via Efron-Stein variance tensorization \
    (without uniform discretization) and proves connectionSpectralGap ghzGame = 0 \
    (not_isConnected_ghzGame). Does not formalize general non-expanding multiplayer games \
    (handled separately)."
