/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.OnlineLearning.Bandits.BlockReduction

/-!
# Collected results: partial-information bandit block-exploration reduction (NRTV Chapter 4, §4.6)
-/

register_result "blum-mansour-bandit-block-reduction" where
  title :=
    "Block-exploration reduction from partial-information (bandit) to full-information learning"
  topic := "online learning"
  sources := [
    { paper := BlumMansour2007AGT,
      theorem := "Theorem 4.17",
      locator := "Chapter 4, §4.6, pp. 94–96" }
  ]
  theorems := [
    Cslib.MachineLearning.OnlineLearning.Experts.mabPlay_expected_loss_le_two_thirds,
    Cslib.MachineLearning.OnlineLearning.Experts.mabMW_expected_loss_le,
    Cslib.MachineLearning.OnlineLearning.Bandits.mabBlockPolicy_pseudoRegret_le,
    Cslib.MachineLearning.OnlineLearning.Bandits.mabMWPolicy_pseudoRegret_le
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    BlumMansour2007AGT Theorem 4.17 (Chapter 4, Section 4.6, pp. 94-96): all four theorems \
    faithfully formalize the block-exploration bandit reduction with genuine single-arm causal \
    bandit policies and explicit O(T^{2/3} N^{1/3} ln N) constants. Pinned source: \
    Nisan-Roughgarden-Tardos-Vazirani, Algorithmic Game Theory (CUP 2007), \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "Finite nonempty action space of size N, horizon T ≥ N, and [0, 1]-valued oblivious \
    loss sequences (without requiring block count K to divide T; leftover tail rounds play \
    uniformly). Partitioning into K = ⌊(T / N)^{2/3}⌋ blocks of length m = ⌊T / K⌋ under the \
    uniform collision-free exploration schedule ι ↪ Fin m converts any causal full-information \
    algorithm family (IsOnlineAlgorithm) with K-round external regret C √(K ln N) into a \
    partial-information learner (mabPlay, with single-arm feedback causality certified by \
    mabPlay_bandit_congr, and packaged as standalone Bandits.RandomizedPolicy instances \
    mabBlockPolicy / mabMWPolicy via Kuhn behavioral mixing) achieving expected loss at most \
    minCumLoss ℓ T + (3 + 2 C) T^{2/3} N^{1/3} ln N (mabPlay_expected_loss_le_two_thirds, \
    mabBlockPolicy_pseudoRegret_le), and 7 T^{2/3} N^{1/3} ln N when instantiated with capped \
    Polynomial Weights mwFactor (mabMW_expected_loss_le, mabMWPolicy_pseudoRegret_le). States \
    mathematical expected regret without claiming machine running time."
