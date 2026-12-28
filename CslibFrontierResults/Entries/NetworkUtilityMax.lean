/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.GameTheory.ResourceAllocation.NetworkUtilityMax

/-!
# Collected results: Network Utility Maximization, Dual Control & Wireless Max-Weight (NRTV §22.1)

Registers the headline theorems of Section 22.1 of Nisan–Roughgarden–Tardos–Vazirani
([OzdaglarSrikant2007], Chapter 22, pp. 572–578) and Kelly ([Kelly1997]) formalized in
`CslibFrontier.GameTheory.ResourceAllocation.NetworkUtilityMax`.
-/

section
open Cslib.GameTheory

register_result "nrtv-num-kkt-shadow-price-decentralization" where
  title := "Multi-link Network Utility Maximization KKT characterization, existence, uniqueness, \
    and shadow-price decentralization"
  topic := "algorithmic game theory"
  sources := [
    { paper := OzdaglarSrikant2007,
      theorem := "Eqs. (22.1)-(22.7) (KKT optimality and shadow-price decentralization)",
      locator := "Chapter 22, §22.1, pp. 572-575" },
    { paper := Kelly1997,
      theorem := "Section 2, Theorem 1 (Eqs. (1)-(13))",
      locator := "Section 2, corrected author PDF pp. 2-5 \
        (Eur. Trans. Telecomm. 8(1), pp. 33-37)" }
  ]
  theorems := [
    NetworkUtilityModel.sum_routePrice_mul_eq_sum_price_mul_linkLoad,
    NetworkUtilityModel.isSocialOptimum_of_priceTaking,
    NetworkUtilityModel.IsKKT.priceTaking_optimal,
    NetworkUtilityModel.isSocialOptimum_iff_exists_isKKT,
    NetworkUtilityModel.exists_isKKT,
    NetworkUtilityModel.IsSocialOptimum.eq_of_strictConcaveOn,
    NetworkUtilityModel.IsKKT.price_eq_of_injective_routePrice
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    OzdaglarSrikant2007 (NRTV 2007 Ch. 22, Sec. 22.1, Eqs. (22.1)-(22.7), pp. 572-575) and \
    Kelly1997 (author corrected PDF elastic.pdf, Sec. 2, Thm. 1, Eqs. (1)-(13), pp. 2-5): all \
    seven registered theorems are mathematically faithful (repairing the p. 573 Eq. (22.6) \
    printed sum-index typo); populated Kelly1997 theorem and locator. Pinned sources: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9); https://www.statslab.cam.ac.uk/~frank/elastic.pdf (SHA-256 \
    62cc909a0d27c1ed)."
  scope := "Finite multi-link network NetworkUtilityModel R L with route incidence, link \
    capacities, and utilities on [0, ∞). IsKKT requires DifferentiableWithinAt ℝ (M.utility r) \
    (Ici 0) (x r) alongside the general nonnegative KKT conditions U'_r(x_r) ≤ q_r with equality \
    at 0 < x_r (matching Eq. (22.2) at interior rates) plus Eqs. (22.3)-(22.5). Necessity \
    (IsSocialOptimum.exists_isKKT) is proved via Farkas' lemma without requiring Slater's \
    condition. Existence (exists_isKKT) assumes nonempty routes, nonnegative capacities, and \
    utilities differentiable on [0, ∞); uniqueness of rates assumes strict concavity on [0, ∞), \
    and uniqueness of link prices assumes 0 < x and full row rank \
    (Function.Injective M.routePrice)."

register_result "nrtv-weighted-proportional-fairness-myopic-alignment" where
  title := "Weighted proportionally fair rate allocation, KKT equivalence, and myopic bid alignment"
  topic := "algorithmic game theory"
  sources := [
    { paper := OzdaglarSrikant2007,
      theorem := "Eqs. (22.8)-(22.12) and (22.15) (weighted proportional fairness and bid \
        alignment)",
      locator := "Chapter 22, §22.1, pp. 574, 576" },
    { paper := Vazirani2007,
      theorem := "Proportional fairness convex program",
      locator := "Chapter 5, §5.13, p. 125" },
    { paper := Kelly1997,
      theorem := "Section 3 Eqs. (14)-(15) and Section 4 Theorem 2 (Eqs. (16)-(23))",
      locator := "Sections 3-4, corrected author PDF pp. 5-7, 8-10, revised pp. 13-16 \
        (Eur. Trans. Telecomm. 8(1), pp. 33-37)" }
  ]
  theorems := [
    NetworkUtilityModel.isWeightedPropFair_iff_max_log,
    NetworkUtilityModel.isWeightedPropFair_iff_exists_kkt,
    NetworkUtilityModel.existsUnique_isWeightedPropFair,
    NetworkUtilityModel.IsKKT.isWeightedPropFairKKT_of_myopicBids,
    myopicBid_isMax_iff_derivWithin_eq
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    OzdaglarSrikant2007 (NRTV 2007 Ch. 22, Sec. 22.1, Eqs. (22.8)-(22.12) and (22.15), pp. 574, \
    576), Vazirani2007 (NRTV 2007 Ch. 5, Sec. 5.13, p. 125), and Kelly1997 (author corrected PDF \
    elastic.pdf, Secs. 3-4, pp. 5-10 and revised pp. 13-16): all five registered theorems are \
    mathematically faithful (fixing the p. 574 Eq. (22.9) index typo and disclosing the \
    single-route specialization relative to Vazirani2007); populated Kelly1997 theorem and \
    locator. Pinned sources: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9); https://www.statslab.cam.ac.uk/~frank/elastic.pdf (SHA-256 \
    62cc909a0d27c1ed)."
  scope := "Finite multi-link network NetworkUtilityModel R L with positive bids w > 0. Proves \
    equivalence between the weighted variational inequality ∑_r w_r (y_r - x_r) / x_r ≤ 0, \
    maximization of ∑_r w_r log x_r over strictly positive feasible rates (Eq. (22.8)), and the \
    KKT system Eqs. (22.9)-(22.12) (correcting the printed sum index typo in Eq. (22.9) from \
    r : l ∈ r to l : l ∈ r). Relative to Vazirani2007 §5.13 p. 125, NetworkUtilityModel \
    formalizes the single-route (k_i = 1) specialization of Eq. (5.2) and states the exact \
    weighted variational inequality ∑_r w_r (y_r - x_r) / x_r ≤ 0 (whereas p. 125 displays the \
    unweighted inequality alongside max ∑ m_i log f_i). Existence and uniqueness assume nonempty \
    routes and strictly positive link capacities. Also proves alignment with social optimality \
    under w_r = x̂_r U'_r(x̂_r) and equivalence of myopic bid maximization with \
    U'_r(w_r / q_r) = q_r."

register_result "nrtv-dual-congestion-control-lyapunov-convergence" where
  title := "Lyapunov stability and global asymptotic convergence of dual congestion control"
  topic := "algorithmic game theory"
  sources := [
    { paper := OzdaglarSrikant2007,
      theorem := "Eqs. (22.13)–(22.15) (quadratic Lyapunov stability and convergence)",
      locator := "Chapter 22, §22.1, pp. 575–576" }
  ]
  theorems := [
    NetworkUtilityModel.IsDualPriceTrajectory.lyapunov_sub_le_integral,
    NetworkUtilityModel.IsDualPriceTrajectory.antitoneOn_lyapunov_of_fixedBids,
    NetworkUtilityModel.IsDualPriceTrajectory.tendsto_of_fixedBids,
    NetworkUtilityModel.IsDualPriceTrajectory.antitoneOn_lyapunov_of_myopic,
    NetworkUtilityModel.IsDualPriceTrajectory.tendsto_of_myopic
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    OzdaglarSrikant2007 (NRTV 2007 Ch. 22, Sec. 22.1, Eqs. (22.13)-(22.15), pp. 575-576): all five \
    registered theorems faithfully formalize the quadratic Lyapunov drift bound, monotonicity, and \
    global convergence for fixed-bid and myopic dual congestion control, with the Caratheodory \
    integral model and omitted ODE existence cleanly disclosed in scope. Pinned source: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "Continuous-time Carathéodory integral projected dual price trajectories \
    p_l(t) = p_l(0) + ∫_0^t (y_l(s) - c_l)^+_{p_l(s)} ds on [0, ∞) (Eq. (22.13)), accommodating \
    corners where positive link prices hit the projection boundary p_l = 0 under negative excess \
    demand. Proves the integral quadratic Lyapunov drift bound \
    V(p(b)) - V(p(a)) ≤ ∫_a^b (q(s) - q*)ᵀ (x(s) - x*) ds (for locally integrable rates), \
    Lyapunov monotonicity, and global convergence both for fixed bids x_r = w_r / q_r \
    (Eq. (22.14): q(t) → q*, x(t) → x*, and under full row rank Function.Injective M.routePrice \
    p(t) → p*, assuming nonempty routes, positive capacities, and positive route prices) and for \
    myopic price-taking rate control U'_r(x_r) ≤ q_r with equality at 0 < x_r (generalizing \
    Eq. (22.15) to [0, ∞): x(t) → x* for every KKT optimum including boundary x*_r = 0, \
    q_r(t) → q*_r for every route with 0 < x*_r, and under 0 < x* and full row rank p(t) → p*, \
    assuming nonnegative capacities and strictly concave admissible utilities). Convergence \
    assumes a Carathéodory trajectory exists on [0, ∞) (ODE well-posedness is not proved here)."

register_result "nrtv-wireless-max-weight-dual-decomposition-lyapunov" where
  title := "Wireless network utility maximization: Max-Weight corner-point identity, KKT \
    characterization, Lyapunov stability, and convergence"
  topic := "algorithmic game theory"
  sources := [
    { paper := OzdaglarSrikant2007,
      theorem := "Eqs. (22.16)–(22.21) (wireless dual decomposition and Max-Weight Lyapunov \
        stability)",
      locator := "Chapter 22, §22.1, pp. 577–578" }
  ]
  theorems := [
    WirelessNetworkModel.sum_price_mul_scheduledCapacity_eq,
    WirelessNetworkModel.sum_price_mul_scheduledCapacity_le_maxWeight,
    WirelessNetworkModel.exists_maxWeight_corner,
    WirelessNetworkModel.IsWirelessKKT.isWirelessOptimum,
    WirelessNetworkModel.IsWirelessOptimum.exists_isWirelessKKT,
    WirelessNetworkModel.exists_isWirelessKKT,
    WirelessNetworkModel.IsWirelessDualTrajectory.lyapunov_sub_le_integral,
    WirelessNetworkModel.IsWirelessDualTrajectory.antitoneOn_lyapunov_of_myopic,
    WirelessNetworkModel.IsWirelessDualTrajectory.tendsto_of_myopic
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    OzdaglarSrikant2007 (NRTV 2007 Ch. 22, Sec. 22.1, Eqs. (22.16)-(22.21), pp. 577-578): all nine \
    registered theorems faithfully formalize the wireless Max-Weight corner-point identity, KKT \
    characterization, and Lyapunov convergence, with the relaxed fractional schedule model \
    (IsScheduleDist), Caratheodory trajectory assumption, and omitted distributed scheduler \
    thoroughly disclosed in scope. Pinned source: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "Finite wireless network WirelessNetworkModel R L S extending NetworkUtilityModel with \
    interference-free link schedules schedule : S → Finset L. Proves the exact Max-Weight linear \
    program corner-point identity (Eq. (22.20)), wireless KKT sufficiency and Farkas-based \
    necessity and existence (Eqs. (22.16)–(22.20), with IsWirelessKKT requiring \
    DifferentiableWithinAt ℝ (W.utility r) (Ici 0) (x r)), and—for the Carathéodory integral \
    model with relaxed Max-Weight scheduling \
    p_l(t) = p_l(0) + ∫_0^t (y_l(s) - ∑_{s' : l ∈ M_{s'}} f_{s'}(s) c_l)^+_{p_l(s)} ds \
    (Eq. (22.21))—the integral quadratic Lyapunov drift bound (for locally integrable rates), \
    Lyapunov monotonicity, and global convergence under myopic price-taking rate control \
    (U'_r(x_r) ≤ q_r with equality at 0 < x_r, generalizing Eq. (22.15) to [0, ∞)) for strictly \
    concave admissible utilities: x(t) → x* globally, q_r(t) → q*_r for every route with \
    0 < x*_r, and under 0 < x* and full row rank p(t) → p*. Unlike p. 578, which selects a \
    single maximizing schedule at each instant and interprets fractional allocations as long-run \
    time fractions, Lean takes a supplied maximizing fractional schedule allocation f(t) \
    (IsScheduleDist) at each instant; this accommodates p_l = 0 boundary hits and schedule \
    switches or fractional time-sharing (a Filippov sliding-mode interpretation), but the \
    statement does not identify its solutions with the Filippov regularization of a \
    single-schedule controller, does not establish trajectory existence on [0, ∞), and does not \
    provide the source's approximate distributed scheduler."

end
