/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.GameTheory.Mechanism.CombinatorialAuction.SingleMinded

/-!
# Collected results: single-minded combinatorial auctions (NRTV Ch. 11 §11.2)
-/

open Cslib.GameTheory.CombinatorialAuction.SingleMinded in
register_result "blumrosen-nisan-single-minded-dsic-char" where
  title := "Characterization of truthful mechanisms for single-minded bidders"
  topic := "algorithmic game theory"
  sources := [
    { paper := BlumrosenNisan2007,
      theorem := "Lemma 11.9",
      locator := "§11.2.2, pp. 274–275" }
  ]
  theorems := [
    Mechanism.isWeakMonotone_of_isDSIC,
    Mechanism.hasCriticalPayments_of_isDSIC,
    Mechanism.isDSIC_of_isWeakMonotone,
    Mechanism.isDSIC_and_isIR_and_hasNonnegPayment_iff
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    BlumrosenNisan2007 (AGT 2007, Chapter 11, Section 11.2.2, pp. 274-275, Lemma 11.9): faithful \
    on all six criteria; all four theorems in SingleMinded.lean:396,417,429,451 match Lemma 11.9 \
    with the strict-value monotonicity, IsIR, and HasNonnegPayment boundary conditions clearly \
    documented. Pinned source: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "Single-minded combinatorial auction mechanisms over arbitrary bidder type N and item \
    type M with valid single-minded bids (nonempty desired bundle S*.Nonempty and real-valued \
    nonnegative bid v* ≥ 0, ensuring normalization v(∅) = 0) and exact winner-set allocations \
    (winners receive their declared bundle S*, losers receive nothing and pay 0). Critical values \
    take values in ℝ≥0∞ (yielding ⊤ when a bundle can never win, avoiding Real.sInf ∅ = 0 \
    collisions). The exact two-way equivalence requires three side conditions pinned against the \
    printed statement in BlumrosenNisan2007, Lemma 11.9 (p. 274): (1) weak monotonicity in \
    strict-value form (nonempty S' ⊆ S* and v* < v'), since non-strict v* ≤ v' fails at the \
    critical-value tie; (2) individual rationality (IsIR) and (3) nonnegative payments \
    (HasNonnegPayment), ruling out degenerate constant-winning mechanisms with shifted payments \
    when no losing bid exists. Necessity of weak monotonicity needs neither IsIR nor \
    HasNonnegPayment; sufficiency proves DSIC, IsIR, and HasNonnegPayment with no tie-breaking \
    assumption. Counterexamples witnessing tightness of all three boundary conditions and the \
    nonempty-bundle / extended-critical-value boundaries live in \
    CslibFrontierTests.GameTheory.SingleMinded."

register_result "blumrosen-nisan-los-sqrt-m-approx" where
  title := "Greedy √m-approximation for single-minded combinatorial auctions (LOS)"
  topic := "algorithmic game theory"
  sources := [
    { paper := BlumrosenNisan2007,
      theorem := "Lemma 11.10",
      locator := "§11.2.2, p. 275" }
  ]
  theorems := [
    Cslib.GameTheory.CombinatorialAuction.SingleMinded.losWinners_approx
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    BlumrosenNisan2007 (AGT 2007, Chapter 11, Section 11.2.2, Figure 11.1 p. 274 and Lemma 11.10 \
    p. 275): faithful on all six criteria; losWinners implements the exact greedy \
    v_i*/sqrt(|S_i*|) pass and losWinners_approx proves the sqrt(m) welfare bound for every \
    compatible winner set. Pinned source: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "Holds for every finite bidder type N with deterministic linear tie-breaking order, \
    every finite item type M (m = Fintype.card M), every valid single-minded bid profile \
    b : N → SingleMindedBid M (nonempty desired bundle S*.Nonempty and v* ≥ 0), and every \
    compatible (pairwise disjoint) winner set OPT : Finset N. Uses Mathlib's Cauchy–Schwarz \
    inequality directly on the per-winner blocked subset OPT_i (matching displays (11.1)–(11.2) \
    on p. 275). Because valid bids require S*.Nonempty, no [Nonempty M] hypothesis is needed. \
    The companion LOS greedy mechanism properties (losWinners_isCompatible, \
    losWinners_isMonotone, losPayment_eq_criticalValue, losPayment_eq_first_blocked, \
    losMechanism_isDSIC, losMechanism_isIR) establish the non-computational parts of Theorem 11.8 \
    (p. 273) with both Figure 11.1 printed payment omissions repaired relative to \
    Lehmann–O'Callaghan–Shoham (JACM 2002, §10, Definition 10.1, p. 594): restricting earlier \
    comparisons to granted winners k ∈ W and requiring j ≠ i (equivalently j > i in sorted order); \
    the polynomial-time clause of Theorem 11.8 is not formalized here and remains open under #7789."
