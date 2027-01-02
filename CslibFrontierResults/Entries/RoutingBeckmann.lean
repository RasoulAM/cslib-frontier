/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.GameTheory.Congestion.AtomicSplittable
import CslibFrontier.GameTheory.Congestion.CapacityAugmentation
import CslibFrontier.GameTheory.Congestion.WardropNoRegret

/-!
# Collected results: selfish routing, pricing, capacity augmentation, and no-regret flow
-/

open Cslib.GameTheory

register_result "wardrop-variational-inequality" where
  title := "Variational inequality characterization of Wardrop equilibria"
  topic := "game theory"
  sources := [
    { paper := Roughgarden2007Routing,
      theorem := "Proposition 18.20",
      locator := "Section 18.4.1, p. 474" }
  ]
  theorems := [
    NonatomicCongestionGame.isWardrop_iff_variationalInequality
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Roughgarden \
    (NRTV 2007, Ch. 18, Proposition 18.20, Section 18.4.1, p. 474): exact bidirectional match to \
    the edge-flow variational inequality characterization of Wardrop equilibria. Pinned source: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "Finite-path, finite-resource multicommodity nonatomic congestion games with real path \
    flows. Proves both directions of the edge-flow variational inequality characterization; takes \
    no separate nonemptiness hypothesis, since feasibility of f already supplies the rerouted \
    flows in the converse implication."

register_result "beckmann-potential-characterization" where
  title := "Beckmann's potential characterizes Wardrop equilibria as global minimizers"
  topic := "game theory"
  sources := [
    { paper := Roughgarden2007Routing,
      theorem := "Proposition 18.11",
      locator := "Section 18.3.1, p. 470" }
  ]
  theorems := [
    NonatomicCongestionGame.isWardrop_iff_isMinOn_beckmannPotential
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Roughgarden, \
    Algorithmic Game Theory (Cambridge, 2007), Ch. 18, Section 18.3.1, Eq. (18.3) and Proposition \
    18.11 (pp. 469-470; model in Section 18.2.1, pp. 462-463). Matches Proposition 18.11 verbatim \
    (slightly generalizing graph paths to finite resource sets and dropping unused latency \
    nonnegativity). Pinned source: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "Finite-path, finite-resource multicommodity nonatomic congestion games with continuous \
    nondecreasing latencies on [0, ∞): a feasible flow is a Wardrop equilibrium iff it globally \
    minimizes Beckmann's integral potential ∑_e ∫_0^{f_e} c_e(x) dx over all feasible flows."

register_result "wardrop-existence-uniqueness" where
  title := "Existence and essential uniqueness of Wardrop equilibria"
  topic := "game theory"
  sources := [
    { paper := Roughgarden2007Routing,
      theorem := "Theorem 18.8",
      locator := "Section 18.3.1, p. 468 (proof p. 470)" }
  ]
  theorems := [
    NonatomicCongestionGame.exists_isWardrop,
    NonatomicCongestionGame.isWardrop_latency_eq,
    NonatomicCongestionGame.isWardrop_cost_eq
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Roughgarden \
    (NRTV 2007, Ch. 18, Theorem 18.8, Section 18.3.1, p. 468, proof p. 470): all three theorems \
    match Theorem 18.8(a)-(b) and the p. 468 equal-cost consequence, with minimal separated \
    continuity and monotonicity hypotheses. Pinned source: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "Finite-path, finite-resource multicommodity nonatomic congestion games. Under \
    nonnegative demand rates, at least one path per positive-demand commodity, and continuous \
    latencies on [0, ∞), a Wardrop equilibrium exists; under nondecreasing latencies on [0, ∞), \
    all Wardrop equilibria induce identical edge latencies and identical total social cost."

register_result "pigou-linear-price-of-stability" where
  title := "Pigou's linear network has unique Wardrop equilibrium and price of stability 4/3"
  topic := "game theory"
  sources := [
    { paper := RoughgardenTardos2007,
      theorem := "Example 17.1",
      locator := "Section 17.2.1, pp. 447–448 (CUP 2007; p. 445 in the author chapter PDF)" }
  ]
  theorems := [
    NonatomicCongestionGame.pigouNetwork_id_isWardrop_iff,
    NonatomicCongestionGame.pigouNetwork_id_priceOfStability
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    Roughgarden-Tardos (NRTV 2007, Ch. 17, Example 17.1 and Figure 17.1, Section 17.2.1, pp. \
    447-448): both theorems match the unique Wardrop equilibrium ![1, 0] of cost 1, optimal flow \
    ![1/2, 1/2] of cost 3/4, and price of stability 4/3. Pinned source: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "Two-link unit-rate Pigou network with latencies x and 1: ![1/2, 1/2] minimizes total \
    cost at 3/4, while every Wardrop equilibrium equals ![1, 0] and costs (4/3) * (3/4) = 1."

register_result "beckmann-potential-poa-bound" where
  title := "Potential-function price-of-anarchy upper bound for nonatomic selfish routing"
  topic := "game theory"
  sources := [
    { paper := Roughgarden2007Routing,
      theorem := "Theorem 18.16",
      locator := "Section 18.4.1, p. 472" }
  ]
  theorems := [
    NonatomicCongestionGame.IsWardrop.cost_le_mul_of_le_mul_integral
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Roughgarden, \
    Algorithmic Game Theory (Cambridge, 2007), Ch. 18, Section 18.4.1, Theorem 18.16 (p. 472). \
    Matches Theorem 18.16 cleanly in multiplicative form G.cost f <= gamma * G.cost g (avoiding \
    0/0) for continuous nondecreasing latencies on [0, infinity) and gamma >= 0. Pinned source: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "Finite-path, finite-resource multicommodity nonatomic congestion games with continuous \
    nondecreasing latencies on [0, ∞) satisfying x * c_e(x) ≤ γ * ∫_0^x c_e(y) dy for x ≥ 0 and \
    γ ≥ 0: every Wardrop equilibrium costs at most γ times every feasible flow."

register_result "beckmann-potential-poa-polynomial" where
  title := "Potential-function price-of-anarchy bound d + 1 for degree-d polynomial latencies"
  topic := "game theory"
  sources := [
    { paper := Roughgarden2007Routing,
      theorem := "Corollary 18.17",
      locator := "Section 18.4.1, p. 473" }
  ]
  theorems := [
    NonatomicCongestionGame.IsWardrop.cost_le_succ_mul_of_mem_polynomialLatencies
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Roughgarden, \
    Algorithmic Game Theory (Cambridge, 2007), Ch. 18, Section 18.4.1, Corollary 18.17 (p. 473). \
    Matches Corollary 18.17 verbatim in multiplicative form G.cost f <= (d + 1) * G.cost g for \
    degree-d polynomials with nonnegative coefficients. Pinned source: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "Finite-path, finite-resource multicommodity nonatomic congestion games whose latencies \
    are polynomials of degree at most d with nonnegative coefficients: every Wardrop equilibrium \
    costs at most (d + 1) times every feasible flow."

register_result "marginal-cost-pricing" where
  title := "Socially optimal flows coincide with marginal-cost Wardrop equilibria"
  topic := "game theory"
  sources := [
    { paper := Roughgarden2007Routing,
      theorem := "Corollary 18.10",
      locator := "Section 18.3.1, pp. 468–469 (with Proposition 18.9)" }
  ]
  theorems := [
    NonatomicCongestionGame.isOptimal_iff_isWardrop_of_hasDerivWithinAt_mul
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Roughgarden \
    (NRTV 2007, Ch. 18, Corollary 18.10 and Proposition 18.9, Section 18.3.1, pp. 468-469): \
    theorem matches Corollary 18.10 under slightly weaker differentiability hypotheses on x * \
    c_e(x) within [0, infty), clearly documented in scope. Pinned source: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "Finite-path, finite-resource multicommodity nonatomic congestion games. When each \
    edge cost contribution x ↦ x * c_e(x) is convex on [0, ∞) and has derivative mc e within \
    [0, ∞) (without requiring c_e itself to be differentiable at 0, so latencies such as c_e(x) \
    = √x with unused edges f_e = 0 are admitted), a flow minimizes total latency iff it is a \
    Wardrop equilibrium of G.withLatency mc (and unfolding IsWardrop gives the path-sum \
    characterization of Proposition 18.9). The companion theorem \
    isOptimal_iff_isWardrop_withMarginalCost specializes mc e(x) = c_e(x) + x * c'_e(x) by the \
    product rule when c_e itself has derivative c'_e within [0, ∞)."

register_result "pigouvian-marginal-cost-taxes" where
  title := "Pigouvian marginal-cost taxes induce socially optimal flows as Wardrop equilibria"
  topic := "game theory"
  sources := [
    { paper := Roughgarden2007Routing,
      theorem := "Theorem 18.27",
      locator := "Section 18.5.1, p. 478" }
  ]
  theorems := [
    NonatomicCongestionGame.IsOptimal.isWardrop_withTaxes_pigouvianTax,
    NonatomicCongestionGame.IsOptimal.cost_eq_of_isWardrop_withTaxes
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Roughgarden \
    (NRTV 2007, Ch. 18, Theorem 18.27 and following remark, Section 18.5.1, p. 478): both theorems \
    match Theorem 18.27 and the p. 478 remark dropping convexity and reducing the price of anarchy \
    to 1. Pinned source: https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf \
    (SHA-256 83084d9996024ca9)."
  scope := "Finite-path, finite-resource multicommodity nonatomic congestion games. For any \
    socially optimal flow f* where each c_e has derivative c'_e within [0, ∞) at f*_e (without \
    requiring convexity), constant per-unit Pigouvian edge taxes τ_e = f*_e * c'_e(f*_e) make f* \
    a Wardrop equilibrium of (G, r, c + τ). When each c_e is also nondecreasing on [0, ∞) \
    (without requiring strict monotonicity), every Wardrop equilibrium of the taxed game has the \
    exact same total cost and is socially optimal for G."

register_result "pigou-bound-concave-latencies" where
  title := "The Pigou bound of nonnegative nondecreasing concave latencies is 4/3"
  topic := "game theory"
  sources := [
    { paper := Roughgarden2007Routing,
      theorem := "Exercise 18.6",
      locator := "Exercises, p. 485" }
  ]
  theorems := [
    pigouBound_concaveLatencies
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Roughgarden \
    (NRTV 2007, Ch. 18, Exercise 18.6, p. 485, and Definition 18.18, p. 473): exact match giving \
    pigouBound concaveLatencies = 4/3; dropping continuity at 0 only enlarges C while the \
    continuous linear witness still attains 4/3. Pinned source: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "Exact Pigou bound pigouBound concaveLatencies = ENNReal.ofReal (4 / 3) for the class \
    of nonnegative, nondecreasing, concave latency functions on [0, ∞)."

register_result "pigou-bound-polynomial-asymptotics" where
  title := "Polynomial Pigou bound grows asymptotically as d / ln d"
  topic := "game theory"
  sources := [
    { paper := Roughgarden2007Routing,
      theorem := "Exercise 18.1",
      locator := "Exercises, p. 484" }
  ]
  theorems := [
    tendsto_toReal_pigouBound_polynomialLatencies_mul_log_div
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Roughgarden \
    (NRTV 2007, Ch. 18, Exercise 18.1, p. 484, with Example 18.3, p. 464, and p. 475): exact match \
    proving the sharp (1 + o(1)) * d / ln d limit for the degree-d polynomial Pigou bound. Pinned \
    source: https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "Exact asymptotic limit (pigouBound (polynomialLatencies d)).toReal * (Real.log d / d) \
    → 1 as d → ∞."

register_result "selfish-routing-capacity-augmentation" where
  title := "Selfish routing beats centralized routing at twice the traffic"
  topic := "game theory"
  sources := [
    { paper := Roughgarden2007Routing,
      theorem := "Theorem 18.29",
      locator := "Section 18.5.2, p. 479" }
  ]
  theorems := [
    NonatomicCongestionGame.IsWardrop.cost_le_of_scaleRate_two
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Roughgarden \
    (NRTV 2007, Ch. 18, Theorem 18.29, Section 18.5.2, p. 479): exact match proving C(f) <= C(f*) \
    for any Wardrop equilibrium f at rate r and feasible flow f* at rate 2r under nonnegative \
    nondecreasing latencies. Pinned source: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "Finite-path, finite-resource multicommodity nonatomic congestion games with arbitrary \
    nonnegative nondecreasing latencies on [0, ∞): any Wardrop equilibrium at rate r costs at \
    most any feasible flow at rate 2r."

register_result "selfish-routing-link-speedup" where
  title := "Doubling link speed offsets the inefficiency of selfish routing"
  topic := "game theory"
  sources := [
    { paper := Roughgarden2007Routing,
      theorem := "Corollary 18.30",
      locator := "Section 18.5.2, p. 480" }
  ]
  theorems := [
    NonatomicCongestionGame.IsWardrop.speedup_two_cost_le
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Roughgarden \
    (NRTV 2007, Ch. 18, Corollary 18.30, Section 18.5.2, p. 480, and Exercise 18.8(a), p. 485): \
    exact match for the factor-2 link speedup latency c_e(x / 2) / 2 and total-cost comparison. \
    Pinned source: https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf \
    (SHA-256 83084d9996024ca9)."
  scope := "Finite-path, finite-resource multicommodity nonatomic congestion games with arbitrary \
    nonnegative nondecreasing latencies on [0, ∞): any Wardrop equilibrium of G.speedup 2 (with \
    latencies c_e(x / 2) / 2) costs at most any feasible flow of G."

register_result "selfish-routing-capacity-augmentation-refinements" where
  title := "Sharp (1 + δ)r capacity augmentation, atomic counterexample, and affine δ = 1/4"
  topic := "game theory"
  sources := [
    { paper := Roughgarden2007Routing,
      theorem := "Exercise 18.8",
      locator := "Exercises, p. 485 (with Example 18.28, p. 479)" }
  ]
  theorems := [
    NonatomicCongestionGame.IsWardrop.cost_le_inv_mul_of_scaleRate,
    NonatomicCongestionGame.exists_pigouNetwork_pow_isWardrop_scaleRate_cost_lt,
    NonatomicCongestionGame.affine_scaleRate_bound_iff,
    CongestionGame.exists_atomic_pureNash_socialCost_gt_doubled
  ]
  review := .recorded
  reviewNote := "Prior separate-context non-author AI primary-source check (Gemini, 2026-12-27, \
    commit f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    Roughgarden (NRTV 2007, Ch. 18, Exercise 18.8(b)-(e), p. 485, and Example 18.28, p. 479) \
    checked the earlier four-theorem entry (pinned source: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf, SHA-256 \
    83084d9996024ca9). The upgraded directed-network exists_atomic_pureNash_socialCost_gt_doubled \
    (four-vertex, five-arc simple DAG via FiveArcNetwork, explicit Equiv between Bool and all \
    legal Multidigraph.IsDipath paths, polynomialLatencies 4 with continuous/monotone/nonnegative \
    latencies, pure Nash cost 112 vs. copy-symmetric doubled cost 100 with doubled loads) awaits \
    a separate non-author primary-source delta check."
  scope := "Refinements of Theorem 18.29: (c) general (1 / δ) bound for rate (1 + δ) r with \
    δ > 0; (d) tightness of 1 / δ: for every ε > 0 some degree-d Pigou network has a Wardrop \
    equilibrium of cost 1 at rate 1 and a feasible flow of cost below δ + ε at rate 1 + δ; \
    (e) exact threshold δ ≥ 1/4 for nonnegative affine latencies; and (b) explicit four-vertex, \
    five-arc simple directed acyclic network (three unit-weight players vs. six doubled players, \
    explicit Equiv between Bool and the subtype of legal Multidigraph.IsDipath paths for every \
    player, degree-4 nonnegative-coefficient polynomial latencies polynomialLatencies 4 that are \
    continuous, nonnegative, and nondecreasing on [0, ∞) and instantiated as 80, 0, x^4, 0, 17 \
    on the named concrete witness atomicAugmentCounterexample / atomicAugmentDoubled, and \
    copy-symmetric doubled profile s_star with exact doubled loads) where a pure Nash equilibrium \
    at rate r has social cost 112 > 100 at rate 2r."

register_result "atomic-splittable-player-splitting-paradox" where
  title := "Splitting a player in atomic splittable routing can strictly decrease equilibrium cost"
  topic := "game theory"
  sources := [
    { paper := Roughgarden2007Routing,
      theorem := "Exercise 18.9",
      locator := "Exercises, pp. 485-486 (with Section 18.6.2, p. 483)" }
  ]
  theorems := [
    AtomicSplittableGame.isOptimal_splitFlow_iff,
    AtomicSplittableGame.isDipath_splittingParadox_iff,
    AtomicSplittableGame.splitting_strictly_decreases_equilibrium_cost
  ]
  review := .recorded
  reviewNote := "Recorded with primary-source locator verified against Roughgarden (NRTV 2007, \
    Ch. 18, Section 18.6.2, p. 483, and Exercise 18.9, pp. 485-486; pinned CUP 2007 PDF, \
    SHA-256 83084d9996024ca9). Awaits a separate non-author primary-source check."
  scope := "Multicommodity atomic splittable selfish routing games. Proves generally that \
    splitting a player of demand r into two players of demand r / 2 preserves optimal flows and \
    optimal social cost (isOptimal_splitFlow_iff), and exhibits the four-vertex, five-arc \
    two-commodity affine directed acyclic network splittingParadoxGame (sharing FiveArcNetwork, \
    with full simple s_k-t dipath bijection certified by isDipath_splittingParadox_iff and \
    latencies x, 0, 2x, 0, 2) where optimal cost remains 5 / 2 while splitting player 0 \
    strictly lowers every equilibrium's cost from 64 / 25 to 124 / 49 (reducing PoA from \
    128 / 125 to 248 / 245)."

register_result "braess-wheatstone-paradox" where
  title := "Braess's four-node Wheatstone paradox increases equilibrium cost by a factor of 4/3"
  topic := "game theory"
  sources := [
    { paper := Roughgarden2007Routing,
      theorem := "Example 18.4",
      locator := "Section 18.2.1, pp. 464–465" }
  ]
  theorems := [
    NonatomicCongestionGame.braessInitial_isWardrop_iff,
    NonatomicCongestionGame.braessAugmented_isWardrop_iff,
    NonatomicCongestionGame.braessAugmented_isOptimal_half,
    NonatomicCongestionGame.braess_paradox
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Roughgarden \
    (NRTV 2007, Ch. 18, Example 18.4 and Figure 18.2, Section 18.2.1, pp. 464-465): all four \
    theorems match the initial and augmented Wheatstone networks, unique Wardrop equilibria, \
    social optimum, and 4/3 cost-increase ratio. Pinned source: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "On the four-node Wheatstone network with unit traffic rate, braessInitial has unique \
    Wardrop equilibrium ![1/2, 1/2] of cost 3/2, whereas braessAugmented (adding the zero-cost \
    cross edge) has optimal flow ![1/2, 1/2, 0] of cost 3/2 and unique Wardrop equilibrium \
    ![0, 0, 1] of cost 2 = (4/3) * (3/2)."

register_result "braess-paradox-bound" where
  title := "Adding paths increases Wardrop cost by at most the Pigou bound (4/3 for affine)"
  topic := "game theory"
  sources := [
    { paper := Roughgarden2007Routing,
      theorem := "Remark 18.22",
      locator := "Section 18.4.1, p. 475" }
  ]
  theorems := [
    NonatomicCongestionGame.IsWardrop.cost_le_toReal_pigouBound_mul_restrictPaths,
    NonatomicCongestionGame.HasAffineLatencies.cost_le_four_thirds_restrictPaths
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Roughgarden, \
    Algorithmic Game Theory (Cambridge, 2007), Ch. 18, Section 18.4.1, Remark 18.22 (p. 475; using \
    Theorem 18.21 and Definition 18.18 on pp. 473-474). Both theorems match Remark 18.22 cleanly \
    for path-restricted subnetworks (giving both the general Pigou bound and the 4/3 affine \
    bound). Pinned source: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "Zero-extension Function.extend ι f₁ 0 embeds any path-restricted subnetwork \
    G.restrictPaths ι (ι : P₁ ↪ P₂) into G with identical edge flows and cost, so adding paths \
    or edges increases Wardrop equilibrium cost by at most (pigouBound C).toReal (4/3 for \
    nonnegative affine latencies)."

register_result "wardrop-no-regret-convergence" where
  title := "Time-averaged no-regret routing with affine latencies is an ε-Wardrop equilibrium"
  topic := "game theory"
  sources := [
    { paper := BlumMansour2007AGT,
      theorem := "Theorem 4.18",
      locator := "Section 4.7, pp. 96-99 (Theorem 4.18 on p. 97)" }
  ]
  theorems := [
    NonatomicCongestionGame.HasAffineLatencies.isApproxWardrop_timeAverageFlow,
    NonatomicCongestionGame.HasAffineLatencies.isApproxWardrop_timeAverageFlow_unit
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Blum-Mansour \
    (NRTV 2007, Chapter 4, Section 4.7, Theorem 4.18, pp. 96-97): all 6 points match \
    isApproxWardrop_timeAverageFlow and isApproxWardrop_timeAverageFlow_unit. Pinned source: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9). Locator note: Section 4.7 spans pp. 96-99 (model on p. 96, Theorem 4.18 \
    on p. 97, bounded-slope discussion on pp. 97-98)."
  scope := "Multicommodity and single-commodity unit-rate nonatomic congestion games with \
    nonnegative affine latencies over positive horizons T > 0 (enforced in HasAvgRegretLe): \
    whenever daily feasible flows have average external regret at most ε, their time-averaged \
    flow timeAverageFlow f T is feasible and ε-Wardrop with no degradation in ε. Original \
    nonlinear time-average extensions and the \
    quadratic counterexample in WardropNoRegret.lean are intentionally omitted from this entry, \
    as is the per-day fraction convergence of Section 4.7 (pp. 96-99; discussion on pp. 97-98), \
    which WardropNoRegret.lean proves for Lipschitz latencies \
    (card_isApproxWardrop_ge_of_lipschitz, card_daily_user_approx_wardrop_ge_of_lipschitz)."
