/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Coding.SlepianWolf

/-!
# Collected results: two-source Slepian-Wolf coding region

Registers the two-source Slepian-Wolf coding theorem and closed rate-region characterization for
correlated i.i.d. finite sources ([CoverThomas2006], Section 15.4, Theorem 15.4.1, 2nd ed.,
p. 550). The statement and random-binning / Fano-converse proof follow the classical distributed
source coding literature (SlepianWolf1973, Cover1975, CoverThomas2006); the scope credits the
historical proofs and records the exact `PMF`, conditional-entropy, and `EReal`-limsup conventions
of this library.
-/

register_result "slepian-wolf-coding-region" where
  title := "Two-source Slepian-Wolf coding region for correlated i.i.d. finite sources"
  topic := "probability"
  sources := [
    { paper := CoverThomas2006, theorem := "Theorem 15.4.1",
      locator := "§15.4, Theorem 15.4.1, 2nd ed., p. 550" }
  ]
  theorems := [
    Cslib.Probability.Coding.slepianWolfAchievable_iff,
    Cslib.Probability.Coding.slepianWolfAchievableRegion_eq
  ]
  corollaries := [
    Cslib.Probability.Coding.exists_binning_code,
    Cslib.Probability.Coding.SlepianWolfAchievable.mem_slepianWolfRegion,
    Cslib.Probability.Coding.slepianWolfAchievable_of_strict,
    Cslib.Probability.Coding.isClosed_slepianWolfAchievableRegion,
    Cslib.Probability.Coding.slepianWolfAchievable_map_graph_iff,
    Cslib.Probability.Coding.slepianWolfAchievable_identicalFairBits_iff,
    Cslib.Probability.Coding.slepianWolfAchievable_independentFairBits_iff
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet primary-source check (codex-source-24273) at \
    https://github.com/cslib-community/cslib-frontier/pull/24273#issuecomment-8185269276 \
    and independent code review at \
    https://github.com/cslib-community/cslib-frontier/pull/24273#pullrequestreview-6544688542 \
    (audit baseline commit b45beaa825d7761cfba1ca84ad855482a0b3ad20), covering both \
    registered headlines (slepianWolfAchievable_iff and slepianWolfAchievableRegion_eq) \
    against CoverThomas2006, 2nd ed., §15.4, Theorem 15.4.1, p. 550."
  scope := "Correlated i.i.d. draws from a joint distribution p : PMF (α × β) on finite types \
    (nonempty via p.support_nonempty), with deterministic separate encoders into Fin (M n) and \
    Fin (N n) of positive message counts and a joint decoder reconstructing both length-n blocks. \
    All entropies and coding rates are in base-2 bits, with H(Y | X) = conditionalEntropy p and \
    H(X | Y) = conditionalEntropy (p.map Prod.swap) matching Frontier's (observation, hidden) \
    convention. Achievability uses extended-real limsups of (1/n) log₂ (M n) and (1/n) log₂ (N n) \
    so unbounded message-count sequences and negative rates cannot produce degenerate bounds, \
    together with average pair error tending to 0. Diagonalization from strict-slack random \
    binning makes slepianWolfAchievableRegion p directly closed and equal to slepianWolfRegion p \
    without a closure wrapper. Historical proof credit: the two-source distributed coding theorem \
    originates in SlepianWolf1973, the random-binning achievability argument follows Cover1975, \
    and the textbook statement follows CoverThomas2006, Section 15.4, Theorem 15.4.1, 2nd ed., \
    p. 550."
