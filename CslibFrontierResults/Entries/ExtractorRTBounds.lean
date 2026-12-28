/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.Extractor.RTBounds

/-!
# Radhakrishnan–Ta-Shma disperser and extractor lower bounds

Result registry entry accompanying `CslibFrontier.Probability.Extractor.RTBounds`.
-/

open Cslib.Probability

register_result "radhakrishnan-tashma-extractor-lower-bounds" where
  title := "Radhakrishnan–Ta-Shma non-asymptotic disperser and seeded extractor lower bounds"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := RadhakrishnanTaShma2000,
      theorem := "Definitions 1.2–1.3, 1.6–1.7, Propositions 1.4, 1.8, Theorem 1.5(a) \
        (both the 1 / M ≤ ε < 1 / 2 branch and the 1 / 2 ≤ ε < 1 branch, the latter proved \
        for all 0 ≤ ε < 1; eq. (2.2)), \
        Theorem 1.5(b) (disperser entropy-loss bound), Theorem 1.9(a) \
        (0 < ε < 1 / 2; non-strict threshold), and Theorem 1.9(b) (all 1 ≤ K)",
      locator := "Author-hosted SIAM PDF RT.siam00.pdf \
        (SHA-256 14ebb0eb038656e4e7599d48253f6dcf9ce01d87efc6a72ee3632291100179dc, \
        SIAM J. Discrete Math. 13(1), 2–24, 2000): Def. 1.2 p. 3, Def. 1.3 & Prop. 1.4 \
        pp. 3–4, Thm. 1.5(a)–(b) p. 4 (§2.1 eq. (2.2) p. 6; App. A pp. 15–16), Defs. 1.6–1.7 & \
        Prop. 1.8 pp. 4–5, Thm. 1.9(a)–(b) p. 5 (§2.2.2 p. 8; §2.2.3 pp. 9–10)" }
  ]
  theorems := [
    isExtractor_isDisperser,
    disperser_choose_bound,
    disperser_seed_lower_bound_t,
    disperser_seed_lower_bound,
    disperser_seed_lower_bound_high_error,
    disperser_entropy_loss_lower_bound,
    extractor_seed_lower_bound,
    extractor_entropy_loss_lower_bound,
    extractor_entropy_loss_log_lower_bound
  ]
  corollaries := [
    strongExtractor_seed_lower_bound,
    strongExtractor_entropy_loss_lower_bound,
    strongExtractor_entropy_loss_log_lower_bound
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    RadhakrishnanTaShma2000 SIAM PDF RT.siam00.pdf (SHA-256 14ebb0eb038656e4): verified all 12 \
    theorems and corollaries including the #13959 additions against Defs. 1.2-1.3, 1.6-1.7, Props. \
    1.4 and 1.8, and Theorems 1.5(a)-(b) and 1.9(a)-(b) (printed pp. 3-10, 15-16); all statements, \
    locators, and non-strict threshold notes match faithfully. Pinned source: \
    RadhakrishnanTaShma2000: SIAM J. Discrete Math. 13(1):2-24 (2000), author PDF \
    https://www.cs.tau.ac.il/~amnon/Papers/RT.siam00.pdf (23 pp., SHA-256 14ebb0eb038656e4). Prior \
    PR #13685 source checks against RT.siam00.pdf at 5be64c9ada3ecb6a319758c372babaa0c9de8f53 \
    (https://github.com/cslib-community/cslib-frontier/pull/13685#issuecomment-7594399806) and \
    29492a59ef4a86c365be019d15e5e9b97d3e21ae \
    (https://github.com/cslib-community/cslib-frontier/pull/13685#pullrequestreview-6295510760)."
  scope := "Non-asymptotic finite-type disperser and seeded weak/strong extractor lower bounds \
    over explicit finite types Input (size N), Seed (size D), Output (size M). Uses non-strict \
    thresholds (≤) in IsDisperser and IsExtractor rather than RT's strict (<) thresholds, and \
    takes arbitrary K : ℕ for disperser bounds and 1 ≤ K with k ≤ Real.logb 2 K (i.e., 2 ^ k ≤ K) \
    for extractor bounds. For dispersers, disperser_choose_bound matches eq. (2.2) \
    (N * C(M - D, t) ≤ (K - 1) * C(M, t)); disperser_seed_lower_bound proves \
    D ≥ log (N / K) / (32 * ε) for 1 / M ≤ ε < 1 / 2 under 2 * D ≤ M \
    (disperser_seed_lower_bound_t retains 2 * (⌊ε * M⌋₊ + 1) ≤ M); \
    disperser_seed_lower_bound_high_error proves D > log (N / K) / log (2 / (1 - ε)) for all \
    0 ≤ ε < 1 under D ≤ (1 - ε) * M / 2, covering the complementary 1 / 2 ≤ ε < 1 branch of \
    Theorem 1.5(a); and disperser_entropy_loss_lower_bound proves D * K / M ≥ log (1 / ε) / 64 \
    under 2 * K ≤ N and 4 * D ≤ M (deriving 0 < ε, matching Theorem 1.5(b)). For extractors \
    (Theorem 1.9(a)), extractor_seed_lower_bound proves D ≥ log (N / K) / (864 * ε²) over \
    0 < ε < 1 / 2 assuming 2 * K ≤ N and 2 * D ≤ M (ε = 1 / 2 fails under non-strict IsExtractor \
    via ext x () = true with D = 1, M = 2). For entropy loss (Theorem 1.9(b)), \
    extractor_entropy_loss_lower_bound proves M ≤ 262144 * K * D * ε² for all 1 ≤ K under \
    4 * K ≤ N, 2 * D ≤ M, ε ≤ 1 / 2, and extractor_entropy_loss_log_lower_bound proves \
    log₂ M ≤ k + log₂ D - 2 log₂ (1 / ε) + 19 for all 0 ≤ k under 8 * 2 ^ k ≤ N (via Bernoulli \
    symmetrization, Khintchine–Kahane, and Chernoff (2 / e)^K for 24 ≤ K, plus single-element \
    swaps 1 / 2 ≤ (2 * K - 1) * ε for 1 ≤ K < 24). Strong-extractor bounds (strongExtractor_*) \
    are proved as corollaries via s ↦ (s, ext x s) assuming 2 ≤ M."
