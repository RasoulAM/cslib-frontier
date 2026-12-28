/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.KMP.Automaton
import CslibFrontier.Algorithms.Lean.SimonAutomaton.Basic
import CslibFrontier.Algorithms.Lean.SuffixAutomaton.SizeBounds

/-!
# Pattern-matching automata (Handbook of Formal Languages Vol. 2, Ch. 9)
-/

register_result "string-matching-dfa-minimal" where
  title := "The string-matching automaton is the unique minimal (|p| + 1)-state DFA for Σ* p"
  topic := "automata theory"
  sources := [
    { paper := CrochemoreHancart1997, theorem := "Section 5.2 Lemma 5.1 and Proposition 5.1; \
        Section 6.1-6.2 identification of M(A*x) with (|x| + 1)-state D({x})",
      locator := "HAL hal-00620792v1 author copy, Section 2.4 p. 4, Section 5.2 pp. 13-14, and \
        Sections 6.1-6.2 pp. 18-20 (PDF pp. 5, 14-15, 19-21)" }
  ]
  theorems := [
    Cslib.Algorithms.Lean.KMP.eval_stringMatchingDFA_val,
    Cslib.Algorithms.Lean.KMP.accepts_stringMatchingDFA,
    Cslib.Algorithms.Lean.KMP.card_le_of_accepts_suffixMatchLang,
    Cslib.Algorithms.Lean.KMP.existsUnique_iso_stringMatchingDFA
  ]
  corollaries := [
    Cslib.Algorithms.Lean.KMP.accepts_take_iff_mem_kmpMatchesList,
    Cslib.Algorithms.Lean.KMP.accepts_take_iff_mem_ahoCorasick_occurrences,
    Cslib.Algorithms.Lean.KMP.patternDist_eq_zero_iff_exists_take_accepts
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    CrochemoreHancart1997 (HAL hal-00620792v1, SHA-256 b4793ffd, Section 2.4 p. 4, Section 5.2 \
    Lemma 5.1 and Proposition 5.1 pp. 13-14, and Sections 6.1-6.2 pp. 18-20): faithful across \
    suffix-function invariant, language recognition, (|p| + 1)-state minimality, and unique \
    isomorphism; CLRS2009 textbook not directly inspected. Uninspected historical credit \
    (CLRS2009) kept out of sources."
  scope := "Over any alphabet with decidable equality (including unary and empty alphabets) and \
    any pattern p : List α, stringMatchingDFA p is a computable (|p| + 1)-state Mathlib DFA \
    recognizing {w | p <:+ w}. It is reachable and reduced unconditionally, hence minimal in state \
    count and unique up to unique DFA isomorphism. Does not claim an online construction time \
    bound on a machine model (see Algorithms.WordRAM.KMP for linear-time KMP matching)."

register_result "suffix-automaton-minimal" where
  title := "The endpos suffix automaton is the unique minimal complete DFA for Suffix(w)"
  topic := "automata theory"
  sources := [
    { paper := CrochemoreHancart1997, theorem := "Section 7.1-7.2.1 minimal suffix automaton \
        M(Suff(x)) via syntactic right congruence and Section 7.6 factor recognition",
      locator := "HAL hal-00620792v1 author copy, Section 2.4 p. 4, Sections 7.1-7.2.1 pp. 26-28, \
        and Section 7.6 p. 41 (PDF pp. 5, 27-29, 42)" }
  ]
  theorems := [
    Cslib.Algorithms.Lean.SuffixAutomaton.endpos_eq_iff_suffix_rightCongruence,
    Cslib.Algorithms.Lean.SuffixAutomaton.accepts_suffixDFA,
    Cslib.Algorithms.Lean.SuffixAutomaton.card_le_of_accepts_suffixLang,
    Cslib.Algorithms.Lean.SuffixAutomaton.existsUnique_iso_suffixDFA
  ]
  corollaries := [
    Cslib.Algorithms.Lean.SuffixAutomaton.accepts_factorDFA,
    Cslib.Algorithms.Lean.SuffixAutomaton.patternDist_eq_zero_iff_mem_accepts_factorDFA
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    CrochemoreHancart1997 (HAL hal-00620792v1, SHA-256 b4793ffd, Section 2.4 p. 4, Sections \
    7.1-7.2.1 pp. 26-28, and Section 7.6 p. 41): faithful for complete-DFA minimality via endpos \
    right-congruence equivalence and factor recognition; \
    BlumerBlumerHausslerEhrenfeuchtChenSeiferas1985 not directly inspected. Uninspected historical \
    credit (BlumerBlumerHausslerEhrenfeuchtChenSeiferas1985) kept out of sources."
  scope := "For any finite word w over any alphabet with decidable equality, suffixDFA w is a \
    computable complete Mathlib DFA on Option (EndposState w) recognizing {u | u <:+ w}, and \
    factorDFA w shares its transitions with all active states accepting to recognize \
    {u | u <:+: w}. Minimality and unique isomorphism hold over any nonempty alphabet (so the sink \
    state is reachable)."

register_result "suffix-automaton-linear-size-bounds" where
  title := "Sharp 2n - 1 state and 3n - 4 transition bounds for the suffix automaton, and 2n - 2 \
    states for the minimal factor automaton"
  topic := "automata theory"
  sources := [
    { paper := CrochemoreHancart1997, theorem := "Corollary 7.4, Lemma 7.10, Corollary 7.5, \
        Theorem 7.3, and Proposition 7.9",
      locator := "HAL hal-00620792v1 author copy, Section 7.2.4 pp. 30-31 (PDF pp. 31-32) and \
        Section 7.6.2 p. 42 (PDF p. 43)" }
  ]
  theorems := [
    Cslib.Algorithms.Lean.SuffixAutomaton.length_add_one_le_card_endposState,
    Cslib.Algorithms.Lean.SuffixAutomaton.card_endposState_le,
    Cslib.Algorithms.Lean.SuffixAutomaton.card_endposState_extremal,
    Cslib.Algorithms.Lean.SuffixAutomaton.card_dawgTransitions_le,
    Cslib.Algorithms.Lean.SuffixAutomaton.card_dawgTransitions_extremal,
    Cslib.Algorithms.Lean.SuffixAutomaton.factorRightContext_eq_iff_leftQuotient_eq,
    Cslib.Algorithms.Lean.SuffixAutomaton.card_factorClasses_le,
    Cslib.Algorithms.Lean.SuffixAutomaton.factorDFA_not_isReduced_extremal
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    CrochemoreHancart1997 (HAL hal-00620792v1, SHA-256 b4793ffd, Section 7.2.4 Corollaries 7.4 and \
    7.5 pp. 30-31 and Section 7.6.2 Proposition 7.9 p. 42): faithful across all state, transition, \
    extremal, and factor-automaton bounds; BlumerBlumerHausslerEhrenfeuchtChenSeiferas1985 not \
    directly inspected. Uninspected historical credit \
    (BlumerBlumerHausslerEhrenfeuchtChenSeiferas1985) kept out of sources."
  scope := "Over any alphabet with decidable equality: active (non-sink) DAWG states satisfy \
    |w| + 1 ≤ |Q| ≤ 2|w| - 1 for |w| ≥ 2 (exact 1 for |w| = 0 and 2 for |w| = 1), tight on \
    a :: b^{n-1} (a ≠ b); active transitions satisfy |E| ≤ 3|w| - 4 for |w| ≥ 3, tight on \
    a :: b^{n-2} ++ [c] (a, b, c distinct); active states of the minimal factor automaton satisfy \
    |factorClasses w| ≤ 2|w| - 2 for |w| ≥ 3, with factorDFA non-reduced on a :: b^{n-1}. Does not \
    claim linear-time online DAWG construction on a machine model."

register_result "simon-sparse-string-matching-automaton" where
  title := "Simon's sparse string-matching automaton and its sharp 2|p| transition bound"
  topic := "automata theory"
  sources := [
    { paper := CrochemoreHancart1997,
      theorem := "Lemma 6.1, Proposition 6.1, Lemma 6.2, and correctness/size part of Theorem 6.4",
      locator := "HAL hal-00620792v1 author copy, Sections 6.2-6.3, author pp. 19-22 (PDF pp. \
        20-23)" },
    { paper := Simon1994, theorem := "Theorem 1 and Theorem 2",
      locator := "author PS smaa-arto.ps (PDF copy), Section 2, pp. 2-3" }
  ]
  theorems := [
    Cslib.Algorithms.Lean.SimonAutomaton.step_build_eq_dfaStep,
    Cslib.Algorithms.Lean.SimonAutomaton.run_build_eq_maxPrefixSuffixUpTo,
    Cslib.Algorithms.Lean.SimonAutomaton.mem_findMatches_iff,
    Cslib.Algorithms.Lean.SimonAutomaton.totalNonAcceptingBackEdges_le,
    Cslib.Algorithms.Lean.SimonAutomaton.totalBackEdges_le,
    Cslib.Algorithms.Lean.SimonAutomaton.totalNonzeroTransitions_le
  ]
  corollaries := [
    Cslib.Algorithms.Lean.SimonAutomaton.run_build_eq_length_iff,
    Cslib.Algorithms.Lean.SimonAutomaton.findMatches_eq_kmpMatchesList,
    Cslib.Algorithms.Lean.SimonAutomaton.totalBackEdges_extremal,
    Cslib.Algorithms.Lean.SimonAutomaton.totalNonzeroTransitions_extremal
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    CrochemoreHancart1997 (HAL hal-00620792v1, \
    https://inria.hal.science/hal-00620792v1/file/B4.pdf, SHA-256 b4793ffd72ea2e1a, Sections \
    6.2-6.3, Lemma 6.1, Proposition 6.1, Lemma 6.2, Fig. 6.4, and correctness/size part of Theorem \
    6.4, author pp. 19-22 / PDF pp. 20-23) and Simon1994 (author PS smaa-arto.ps, \
    https://www.ime.usp.br/~is/papir/smaa-arto.ps, PS SHA-256 e66f93e86c426bf1, PDF SHA-256 \
    258e2c75b7336cd9, Section 2, Theorems 1 and 2, pp. 2-3): faithful across transition semantics, \
    match enumeration, 2|p| sparsity bounds, and extremal sharpness; Springer printed Handbook \
    pagination pp. 424-428 and LNCS 812 pagination pp. 386-395 were not separately inspected."
  scope := "Over any alphabet with decidable equality (including infinite alphabets) and any \
    pattern p : List α, SimonAutomaton.build p constructs the sparse backward-edge representation \
    of the string-matching DFA with exact transition agreement with KMP.dfaStep \
    (step_build_eq_dfaStep), exact suffix recognition (run_build_eq_length_iff), exact match \
    enumeration matching KMP (mem_findMatches_iff, findMatches_eq_kmpMatchesList), and \
    alphabet-independent transition bounds: at most |p| - 1 non-accepting backward edges, at most \
    |p| total backward edges, and at most 2|p| total non-zero (significant) transitions, sharp \
    whenever a ∉ rest for p = a :: rest (totalBackEdges_extremal, \
    totalNonzeroTransitions_extremal; matching Proposition 6.1's exact criterion including \
    length 1 over a unary alphabet). Unlike Fig. 6.4's LINEARSTRINGMATCHINGAUTOMATON—which builds \
    one adjacency list G[q] of all significant (forward and backward) edges online in a single \
    pass via r ← δ(t, a)—build precomputes KMP.computePrefix and stores forward spine edges \
    implicitly in pattern with only significant backward edges in backEdges[q], producing the \
    same transition function. Structural transition-count bounds only; does not claim the O(|p|) \
    construction-time / constant extra-space machine bounds of Theorem 6.4 or the §6.5 search \
    time bounds (see Algorithms.WordRAM.KMP and Algorithms.WordRAM.AhoCorasick)."
