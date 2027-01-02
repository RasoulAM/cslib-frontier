/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.GameTheory.Congestion.GeneralCostSharing
import CslibFrontier.GameTheory.NetworkFormation.Witnesses

/-!
# Result registry entries for network formation and fair connection games
-/

register_result "fair-cost-sharing-smoothness-poa" where
  title := "Price of anarchy at most k and (k, 0)-smoothness for fair cost-sharing congestion games"
  topic := "game theory"
  sources := [
    { paper := Roughgarden2015,
      theorem := "Definition 2.1 and Theorem 3.2",
      locator := "author's version of 14 July 2015" },
    { paper := TardosWexler2007,
      theorem := "Section 19.3.1-19.3.2 and Exercise 19.9",
      locator := "Chapter 19, Section 19.3.1-19.3.2, pp. 495-498, and Exercise 19.9, p. 513" }
  ]
  theorems := [
    Cslib.GameTheory.CongestionGame.isSmooth_fairCostSharing,
    Cslib.GameTheory.CongestionGame.socialCost_fairCostSharing_le_card_mul_of_isPureNash,
    Cslib.GameTheory.CongestionGame.expected_socialCost_fairCostSharing_le_card_mul
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Roughgarden \
    (July 14, 2015, robust.pdf, Def 2.1 p. 4, derivation (3)-(5) p. 5, Thm 3.2 p. 13) and \
    Tardos-Wexler (NRTV 2007, Ch. 19, Section 19.3.1-19.3.2 pp. 495-498, Exercise 19.9 p. 513): \
    all three theorems match (k, 0)-smoothness, pure Nash PoA <= k, and CCE robust PoA <= k. \
    Pinned sources: https://timroughgarden.org/papers/robust.pdf (SHA-256 a8bc13cd44373dbb); \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "Over k-player fair cost-sharing congestion games (fairCostSharing resources c over \
    [Fintype ι], [DecidableEq ι], [DecidableEq E]) with nonnegative resource costs \
    (∀ e, 0 ≤ c e): proves (k, 0)-smoothness ([Roughgarden2015] Definition 2.1) and deduces \
    socialCost s ≤ k * socialCost s' for every pure Nash equilibrium s and every coarse correlated \
    equilibrium σ against arbitrary strategy profiles s' ([Roughgarden2015] Theorem 3.2)."

register_result "fair-connection-potential" where
  title := "Rosenthal's exact harmonic potential and sandwich bounds for fair connection games"
  topic := "game theory"
  sources := [
    { paper := TardosWexler2007,
      theorem := "Lemmas 19.7 and 19.8",
      locator := "Section 19.3.1, p. 496 (undirected remark Section 19.5.2, p. 509)" }
  ]
  theorems := [
    Cslib.GameTheory.FairConnectionGame.isExactPotential_potential,
    Cslib.GameTheory.FairConnectionGame.socialCost_le_potential,
    Cslib.GameTheory.FairConnectionGame.potential_le_harmonic_mul_socialCost,
    Cslib.GameTheory.UndirectedFairConnectionGame.isExactPotential_potential
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Tardos and \
    Wexler (NRTV 2007, Ch. 19, Section 19.3.1 Lemmas 19.7-19.8 p. 496 and Section 19.5.2 p. \
    509): all four exact harmonic potential and H_k sandwich bound theorems match cleanly; added \
    page numbers to TardosWexler2007 locator. Paywalled historical credit omitted from sources: \
    Rosenthal1973 (IJGT 2:65-67). Pinned source: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "Directed multigraph fair connection games (FairConnectionGame ι V E with arbitrary \
    parallel arcs and zero-cost arcs) and undirected simple-graph fair connection games \
    (UndirectedFairConnectionGame ι V over Sym2 V edges) with [Fintype ι], [DecidableEq ι], and \
    finite edge/vertex sets: embeds into CongestionGame.fairCostSharing, proving Rosenthal's \
    potential Φ s = ∑ e, edgeCost e * harmonic (edgeLoad s e) (historical credit: Rosenthal \
    1973) is an exact potential and satisfies socialCost s ≤ Φ s ≤ H k * socialCost s for \
    nonnegative edge costs ([TardosWexler2007] §19.3.1, Lemmas 19.7 and 19.8, p. 496; \
    undirected remark §19.5.2, p. 509)."

register_result "fair-connection-fip-nash-existence" where
  title := "Finite improvement property and pure Nash equilibrium existence in fair connection \
    games"
  topic := "game theory"
  sources := [
    { paper := TardosWexler2007,
      theorem := "Theorem 19.9",
      locator := "Section 19.3.1, p. 497 (undirected remark Section 19.5.2, p. 509)" }
  ]
  theorems := [
    Cslib.GameTheory.FairConnectionGame.hasFIP,
    Cslib.GameTheory.FairConnectionGame.exists_isPureNash,
    Cslib.GameTheory.UndirectedFairConnectionGame.exists_isPureNash
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Tardos and \
    Wexler (NRTV 2007, Ch. 19, Section 19.3.1 Theorem 19.9 p. 497 and Section 19.5.2 p. 509): \
    all three FIP and directed/undirected pure Nash existence theorems match Theorem 19.9 \
    cleanly; populated Theorem 19.9 and page locator on TardosWexler2007. Paywalled historical \
    credit omitted from sources: Rosenthal1973 (IJGT 2:65-67). Pinned source: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "Directed and undirected finite fair connection games under G.TerminalsConnected \
    (every player i can reach sink i from source i via a simple path): establishes the finite \
    improvement property HasFIP and existence of a pure Nash equilibrium from finite simple-path \
    strategy sets and Rosenthal's exact harmonic potential Φ ([TardosWexler2007] §19.3.1, \
    Theorem 19.9, p. 497; undirected remark §19.5.2, p. 509; historical credit: Rosenthal 1973)."

register_result "fair-connection-pos-harmonic" where
  title := "Price of stability at most H_k for directed and undirected fair connection games"
  topic := "game theory"
  sources := [
    { paper := AnshelevichDKTWR2008,
      theorem := "Theorem 2.1 (FOCS 2004 preliminary version)",
      locator := "FOCS 2004 PDF Section 2, Theorem 2.1, p. 4" },
    { paper := TardosWexler2007, theorem := "Theorem 19.10", locator := "§19.3.1" }
  ]
  theorems := [
    Cslib.GameTheory.FairConnectionGame.exists_isPureNash_socialCost_le_harmonic_mul,
    Cslib.GameTheory.FairConnectionGame.exists_isPureNash_socialCost_le_harmonic_mul_steinerCost,
    Cslib.GameTheory.FairConnectionGame.exists_reflTransGen_isPureNash_socialCost_le_harmonic_mul,
    Cslib.GameTheory.UndirectedFairConnectionGame.exists_isPureNash_socialCost_le_harmonic_mul
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Tardos-Wexler \
    (NRTV 2007, Section 19.3.1, Theorem 19.10, p. 497) and Anshelevich et al. FOCS 2004 (Section \
    2, Theorem 2.1, p. 4): all 6 points match all four registered harmonic price-of-stability \
    theorems. Published SICOMP 2008 pagination is paywalled and was not directly inspected. Pinned \
    sources: https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9); https://www.cs.cornell.edu/home/kleinber/focs04-game.pdf (SHA-256 \
    e390d149958896c7)."
  scope := "Directed multigraph and undirected simple-graph fair connection games with finitely \
    many edges/vertices, nonnegative edge costs (∀ e, 0 ≤ G.edgeCost e), and connected terminals \
    (G.TerminalsConnected): proves existence of a pure Nash equilibrium s (and finite \
    better-response reachability from any profile s₀) satisfying socialCost s ≤ H k * OPT against \
    all profiles and all centralized Steiner subnetworks F (IsSteinerSubgraph F), matching \
    [TardosWexler2007] §19.3.1 Theorem 19.10. Does not tighten the general-k undirected bound \
    below H_k (#3035)."

register_result "fair-connection-poa-smoothness" where
  title := "Price of anarchy at most k and (k, 0)-smoothness for fair connection games"
  topic := "game theory"
  sources := [
    { paper := Roughgarden2015,
      theorem := "Definition 2.1 and derivation (3)-(5)",
      locator := "Section 2.1, pp. 4-5 (author's version of 14 July 2015)" },
    { paper := TardosWexler2007,
      theorem := "Section 19.3.1 prose and Exercise 19.9",
      locator := "Chapter 19, Section 19.3.1, pp. 495-496, and Exercise 19.9, p. 513" }
  ]
  theorems := [
    Cslib.GameTheory.FairConnectionGame.isSmooth,
    Cslib.GameTheory.FairConnectionGame.socialCost_le_card_mul_of_isPureNash,
    Cslib.GameTheory.FairConnectionGame.socialCost_le_card_mul_steinerCost_of_isPureNash,
    Cslib.GameTheory.UndirectedFairConnectionGame.socialCost_le_card_mul_of_isPureNash
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Roughgarden \
    (July 14, 2015, robust.pdf, Section 2.1 Def. 2.1 p. 4 and derivation (3)-(5) p. 5) and \
    Tardos-Wexler (NRTV 2007, Ch. 19, Section 19.3.1 pp. 495-496 and Exercise 19.9 p. 513): all \
    four smoothness and pure Nash PoA <= k theorems are sound. Removed spurious Roughgarden2015 \
    Theorem 3.2 (CCE extension) from sources, populated TardosWexler2007 locators, and noted in \
    scope that UndirectedFairConnectionGame has no separate registered isSmooth theorem (while \
    FairConnection.lean:356 docstring still cites Theorem 3.2). Pinned sources: \
    https://timroughgarden.org/papers/robust.pdf (SHA-256 a8bc13cd44373dbb); \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "Directed multigraph and undirected simple-graph fair connection games with nonnegative \
    edge costs: proves (k, 0)-smoothness on directed FairConnectionGame ([Roughgarden2015] \
    Definition 2.1, p. 4, applied here to fair cost-sharing where Roughgarden2015 p. 6 treats \
    nondecreasing-latency congestion games) and deduces pure Nash PoA socialCost s ≤ \
    k * socialCost s' (and k * steinerCost F) via derivation (3)-(5) (p. 5) for directed \
    FairConnectionGame and undirected UndirectedFairConnectionGame ([TardosWexler2007] \
    §19.3.1, pp. 495-496, and Exercise 19.9, p. 513). UndirectedFairConnectionGame has no \
    separate registered isSmooth theorem, and coarse correlated equilibrium extensions are not \
    registered in this entry."

register_result "fair-connection-broadcast-pos-tight" where
  title := "Tightness of the H_k price-of-stability bound on directed single-sink networks"
  topic := "game theory"
  sources := [
    { paper := AnshelevichDKTWR2008,
      theorem := "Section 1, Figure 1 (FOCS 2004 preliminary version)",
      locator := "FOCS 2004 PDF Section 1, Figure 1, p. 2" },
    { paper := RoughgardenTardos2007, theorem := "Example 17.3", locator := "Figure 17.3" },
    { paper := TardosWexler2007,
      theorem := "Figure 19.3(b) (referencing Example 17.3)",
      locator := "§19.3.1" }
  ]
  theorems := [
    Cslib.GameTheory.isPureNash_broadcastNetwork_iff,
    Cslib.GameTheory.exists_forall_isPureNash_broadcastNetwork_mul_lt,
    Cslib.GameTheory.isPureNash_broadcastDirect_zero,
    Cslib.GameTheory.isPureNash_broadcastShared_zero
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    Roughgarden-Tardos (NRTV 2007, Example 17.3 and Figure 17.3, pp. 449-450), Tardos-Wexler (NRTV \
    2007, Section 19.3.1, Figure 19.3(b), pp. 495-496), and Anshelevich et al. FOCS 2004 (Section \
    1, Figure 1, p. 2): all 6 points match the four registered broadcast-network theorems. \
    Published SICOMP 2008 pagination is paywalled and was not directly inspected. Pinned sources: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9); https://www.cs.cornell.edu/home/kleinber/focs04-game.pdf (SHA-256 \
    e390d149958896c7)."
  scope := "Explicit (k + 2)-vertex directed single-sink broadcastNetwork k ε retaining zero-cost \
    feeder arcs source i → hub, shared trunk of cost 1 + ε, and private bypasses of cost \
    1 / (i + 1) ([RoughgardenTardos2007] Example 17.3 / Figure 17.3): for k ≥ 1 and any r < H k, \
    finds ε > 0 whose unique pure Nash equilibrium has cost > r * (1 + ε); at ε = 0 both the \
    all-direct (cost H k) and all-shared (cost 1) profiles are pure Nash equilibria."

register_result "undirected-broadcast-pos-one" where
  title := "Price of stability 1 in the undirected broadcast network counterpart"
  topic := "game theory"
  sources := [
    { paper := RoughgardenTardos2007,
      theorem := "Exercise 17.2 (modifying Example 17.3 and Figure 17.3)",
      locator := "Chapter 17, Exercises, p. 459 (referencing Section 17.2.2, pp. 449-450)" }
  ]
  theorems := [
    Cslib.GameTheory.isPureNash_undirectedViaLastProfile,
    Cslib.GameTheory.socialCost_undirectedViaLastProfile_le
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    Roughgarden-Tardos (NRTV 2007, Ch. 17, Exercise 17.2, p. 459, and Example 17.3 / Figure 17.3, \
    pp. 449-450): both theorems match the undirected counterpart of Example 17.3 and prove that \
    routing everyone through the 1/k edge is an optimal pure Nash equilibrium, giving price of \
    stability 1. Pinned source: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "Undirected simple-graph counterpart undirectedBroadcastNetwork k ε on Sym2 edges for \
    k ≥ 1 and ε ≥ 0: routing every player via source (k - 1) — sink yields a pure Nash \
    equilibrium globally minimizing social cost at 1 / k (PoS = 1)."

register_result "fair-connection-parallel-poa-tight" where
  title := "Tightness of the price of anarchy k on two-node parallel links"
  topic := "game theory"
  sources := [
    { paper := RoughgardenTardos2007,
      theorem := "Example 17.2 (and Figure 17.2)",
      locator := "Chapter 17, Section 17.2.2, p. 449" },
    { paper := TardosWexler2007,
      theorem := "Section 19.3.1 and Figure 19.3(a)",
      locator := "Chapter 19, Section 19.3.1, pp. 495-496" }
  ]
  theorems := [
    Cslib.GameTheory.isPureNash_parallelExpensiveProfile,
    Cslib.GameTheory.socialCost_parallelExpensive_eq_mul_cheap,
    Cslib.GameTheory.exists_strictPureNash_parallelNetwork_mul_lt
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    Roughgarden-Tardos (NRTV 2007, Ch. 17, Example 17.2 and Figure 17.2, Section 17.2.2, p. 449) \
    and Tardos-Wexler (Ch. 19, Section 19.3.1 and Figure 19.3(a), pp. 495-496): all three theorems \
    match both the exact eps = 0 and strict eps > 0 two-link PoA = k witnesses. Pinned source: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "Two-node parallel-arc fair connection game parallelNetwork k ε with arcs of costs \
    1 + ε and k for k ≥ 1 players: exact PoA = k at ε = 0 and strict pure Nash equilibrium with \
    ratio k / (1 + ε) > r for any r < k when ε > 0."

register_result "fair-connection-best-nash-not-min-potential" where
  title := "Socially optimal pure Nash equilibrium need not minimize Rosenthal's potential"
  topic := "game theory"
  sources := [
    { paper := TardosWexler2007,
      theorem := "Exercise 19.14",
      locator := "Section 19.3.3, p. 498 and Exercises, p. 515" }
  ]
  theorems := [
    Cslib.GameTheory.potentialGapNetwork_best_nash_not_min_potential
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Tardos & \
    Wexler (2007) Section 19.3.3, p. 498 and Exercise 19.14, p. 515: verified \
    potentialGapNetwork_best_nash_not_min_potential (shared trunk cost 2, Phi = 11/3 vs all-direct \
    cost 18/5, unique min Phi = 18/5). Pinned source: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "Three-player single-sink network potentialGapNetwork (trunk cost 2, bypasses 6 / 5): \
    proves the socially optimal profile (cost 2, Φ = 11 / 3) is a pure Nash equilibrium whereas \
    the all-direct pure Nash equilibrium (cost 18 / 5, Φ = 18 / 5) strictly minimizes Rosenthal's \
    potential."

register_result "nonoblivious-cost-sharing-poa-two" where
  title := "Nonoblivious cost-sharing scheme with price of anarchy at most 2 for single-sink \
    networks"
  topic := "game theory"
  sources := [
    { paper := TardosWexler2007,
      theorem := "Theorem 19.15",
      locator := "Section 19.3.5, pp. 500-502; Theorem 19.15, p. 501" }
  ]
  theorems := [
    Cslib.GameTheory.exists_nonoblivious_costSharing_poa_le_two
  ]
  review := .recorded
  reviewNote := "Recorded with primary-source locator verified against Tardos and Wexler (NRTV \
    2007, Ch. 19, Section 19.3.5, pp. 500-502; Theorem 19.15 and its proof on p. 501; pinned CUP \
    2007 PDF, SHA-256 83084d9996024ca9). Awaits a separate non-author primary-source check."
  scope := "Over any finite undirected simple graph G : SimpleGraph V with nonnegative edge costs \
    (∀ e, 0 ≤ edgeCost e), finitely many players [Fintype ι], and a common sink reachable from \
    every source (∀ i, G.Reachable (source i) sink), with simple-path strategies G.Path \
    (source i) sink: constructs a nonnegative, fair, budget-balanced nonoblivious edge \
    cost-sharing scheme (via the Prim-ordered priority rule priorityShare over the instance's \
    shortest-path metric) that admits a pure Nash equilibrium and guarantees that every pure Nash \
    equilibrium has social cost at most 2 * ∑ e ∈ F, edgeCost e for every connecting Steiner edge \
    set F ⊆ G.edgeSet, and hence pure-Nash PoA ≤ 2 against all strategy profiles. The subsequent \
    Chen-Roughgarden-Valiant oblivious-scheme lower bound (Section 19.3.5, pp. 501-502) is \
    outside this entry."
