/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.NOF.Disjointness

/-!
# Unconditional `Ω_k(N ^ (1 / (k + 1)))` multiparty NOF set disjointness lower bound
-/

register_result "nof-disjointness-polynomial-lower-bound" where
  title := "Unconditional Ω_k(N ^ (1 / (k + 1))) multiparty NOF set disjointness lower bound"
  topic := "communication complexity"
  sources := [
    { paper := ChattopadhyayAda2008,
      theorem := "Section 1.1, Corollary (k-party NOF disjointness lower bound; fixed-k \
        Ω_k(N^{1/(k+1)}) for all N, explicit k-dependent parameters on the n * m^r grid)",
      locator := "arXiv:0801.3624v3 (20 Feb 2008, SHA-256 892c1154), §1.1 Corollary p. 3" },
    { paper := LeeShraibman2009,
      theorem := "Section 6.1 Corollary 24 (R_{1/4}(DISJ_{k,n}) = Ω(n^{1/(k+1)} / 2^{2^k}), \
        fixed-k Ω_k(N^{1/(k+1)}) for all N, explicit k-dependent parameters on the n * m^r grid)",
      locator := "arXiv:0712.4279v2 (9 Jun 2009, SHA-256 7421a5e1), §6.1 Corollary 24 pp. 19–20" }
  ]
  theorems := [
    Cslib.Communication.NOF.PublicCoin.disjPattern_lower_bound,
    Cslib.Communication.NOF.PublicCoin.disjointness_lower_bound_quarter,
    Cslib.Communication.NOF.PublicCoin.disjointness_lower_bound_one_third,
    Cslib.Communication.NOF.PublicCoin.disjointness_poly_lower_bound,
    Cslib.Communication.NOF.PublicCoin.disjointness_superpolylog
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source and statement audit by reviewer-t1-1c-shard7 on \
    2026-12-11 at commit 6234d7e3c2 (not human review). Checked NOF.view, intersect, \
    disjointness, PublicCoin.ecomplexityFun (ℕ∞ codomain), and all five registered theorems \
    against ChattopadhyayAda2008 arXiv:0801.3624v3 (20 Feb 2008, \
    https://arxiv.org/pdf/0801.3624, 15 pp., SHA-256 892c1154, §1.1 Corollary p. 3) and \
    LeeShraibman2009 arXiv:0712.4279v2 (9 Jun 2009, https://arxiv.org/pdf/0712.4279, 23 pp., \
    SHA-256 7421a5e1, §5.2 Theorem 23 pp. 18–19 & §6.1 Corollary 24 pp. 19–20). Computational \
    Complexity 18(2) journal pagination was not inspected."
  scope := "For every k ≥ 2 players in the public-coin multiparty number-on-forehead (NOF) model \
    with worst-case per-input error 1/3 (and explicit 1/4-error pattern-tensor parameters on the \
    n * m^r grid), proves an existentially quantified constant B > 0 depending only on k such \
    that every protocol of depth c computing disjointness k N satisfies N ≤ B * (c + 1) ^ (k + 1) \
    (fixed-k Ω_k(N^{1/(k+1)}) for all N, without exposing an explicit 1 / 2^{2^k} denominator for \
    all N), and hence (Nat.log 2 N) ^ p < ecomplexityFun (1 / 3) (disjointness k N) for all \
    sufficiently large N. The pattern-tensor argument follows LeeShraibman2009 §5.2, pp. 18–19. \
    Given an orthogonal dual polynomial ψ, disjPattern_lower_bound bounds public-coin protocol \
    depth directly, with a 2^{2^k} threshold factor in place of 2^{2^{k-1}}. Both bounds in \
    LeeShraibman2009 Theorem 23 concern approximate cylinder intersection norms (μ^α and μ^∞) \
    and are outside scope, as is ChattopadhyayAda2008 Theorem 1.1 for the all-one-column \
    extraction function G_k^{f'}."
