/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.DA.Brzozowski

/-! # Collected results: Brzozowski derivatives and certified residual automata -/

register_result "brzozowski-derivatives-residual-automaton" where
  title := "Normalized Kleene derivatives: finiteness and certified residual DFA (after Brzozowski)"
  topic := "automata theory"
  original := true
  sources := []
  theorems := [
    RegularExpression.matchesFinset_norm,
    RegularExpression.derivNorm_norm,
    RegularExpression.finite_range_norm_derivWord,
    RegularExpression.ncard_range_norm_derivWord_le,
    RegularExpression.language_brzozowskiDA,
    RegularExpression.mem_reachableDerivFinset_iff,
    RegularExpression.language_reachableDerivDA
  ]
  corollaries := [
    RegularExpression.matches'_derivWord,
    RegularExpression.card_derivAtoms_le_size_add_one,
    RegularExpression.finite_range_leftQuotient_matches',
    RegularExpression.reachable_reachableDerivDA
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Brzozowski1964 \
    (J. ACM 11(4):481-494, Oct. 1964, 14 pp., Wayback archive \
    https://web.archive.org/web/20230910081143if_/https://dl.acm.org/doi/pdf/10.1145/\
    321239.321249, \
    SHA-256 d7d8359715d3471a): reclassified as original := true with sources := [] because \
    Brzozowski.lean covers only Mathlib's Kleene fragment without arbitrary Boolean connectives \
    (Brzozowski1964 Def. 2.1 p. 482, Sec. 5 p. 487) and proves finiteness modulo the strictly \
    coarser right-distributive Antimirov-style norm quotient rather than pure ACI of + alone \
    (Brzozowski1964 Def. 5.2 and Theorem 5.2 pp. 487-488, Appendix II pp. 492-494). All 7 \
    theorems and 4 corollaries are sound and computable. Preserves prior check of Yu1997 (Vol. 1, \
    Ch. 2, §4.3, pp. 92-93; paywalled, supports left-quotient corollaries only, checked at \
    https://github.com/cslib-community/cslib-frontier/pull/22827#issuecomment-8089979261)."
  scope := "Independent formulation (original := true) normalizing Mathlib Kleene \
    RegularExpression values (0, 1, char, +, *, star) into finite sets of summands \
    (RegularExpression.norm, modulo ACI of +, additive zero, 0 * Q = 0, 1 * Q = Q, and right \
    distributivity (P + Q) * R = P * R + Q * R), proving language preservation and exact \
    commutation with RegularExpression.deriv, establishing finiteness with explicit linear atom \
    bound (r.derivAtoms.card ≤ r.size + 1) and exponential state bound \
    (≤ 2 ^ r.derivAtoms.card) over any alphabet with [DecidableEq α], and constructing computable \
    non-minimal syntactic residual automata (brzozowskiDA over arbitrary [DecidableEq α], and \
    accessible reachableDerivDA via DFA.finsetClosure over [Fintype α]) accepting r.matches'. \
    Two substantive deviations from Brzozowski1964 (J. ACM 11(4):481-494; Def. 2.1 p. 482, \
    Def. 5.2 and Theorem 5.2 pp. 487-488, Appendix II pp. 492-494): (1) restricts to Kleene \
    regular expressions without extended Boolean connectives (complement, intersection); and \
    (2) proves finiteness modulo the strictly coarser right-distributive Antimirov-style norm \
    quotient rather than pure ACI of + alone (and constructs non-minimal syntactic automata as in \
    Sec. 5 p. 488 rather than minimal semantic DFAs of Theorems 5.1/6.1). Background credit: \
    Yu1997 (Vol. 1, Ch. 2, §4.3, pp. 92-93; paywalled) defines D_xL and proves Myhill-Nerode, \
    supporting matches'_derivWord and finite_range_leftQuotient_matches' only."
