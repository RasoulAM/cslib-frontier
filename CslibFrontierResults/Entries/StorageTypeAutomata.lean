/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.StorageTypes
import CslibFrontier.Computability.Languages.Code.StorageTypesPushdown

/-!
# Collected results: automata with an abstract storage type
-/

register_result "storage-type-automaton-decidability" where
  title := "Abstract storage types: decidable emptiness gives decidable emptiness of \
    L(A) ∩ L₁ × ⋯ × Lₙ for multi-tape automata and decidable dependence of regular languages"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Definition 9.1 and the equivalence of membership and emptiness after it; \
        Theorems 9.3 and 9.4 (any abstract storage type, as computable reductions from an \
        emptiness decider); Table 9.2: the storage type finite state has decidable emptiness; \
        the storage type pushdown has decidable emptiness (p. 579)",
      locator := "Vol. 1, Ch. 8, §9, pp. 578–580" }
  ]
  theorems := [
    Cslib.Language.StorageType.tuples_inter_pi_eq_empty_iff,
    Cslib.Language.StorageType.Automaton.accepts_inter
  ]
  corollaries := [
    Cslib.Language.StorageType.accepts_eq_empty_iff_guessDFA,
    Cslib.Language.StorageType.accepts_wordDFA,
    Cslib.Language.StorageType.Automaton.accepts_eq_empty_iff_eraseReads,
    Cslib.Language.StorageType.accepts_eq_empty_iff_not_accR
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-main-5 at main \
    commit 34c4e1c40a against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8; scan \
    SHA-256 10c9ada5…a83bab), printed pp. 546–547 and 577–580 from rendered page images: PASS \
    (#23841, issuecomment-8236568019)."
  scope := "An abstract storage type (Cslib.Language.StorageType, p. 578) has configurations with \
    an initial one, Boolean tests and partial instructions. An automaton with storage type S has \
    a start state, accepting states and a finite multiset of transitions, each reading at most \
    one letter, optionally requiring one test to have a given value and optionally applying one \
    instruction (the chapter describes the moves only informally); it accepts by final state. A \
    𝔗-[n, X]-automaton is an automaton over the letters Fin n × X, and Automaton.tuples is its \
    relation. Definition 9.1: EmptinessDecider and MembershipDecider, decision procedures for all \
    automata with finitely many states over finite alphabets. The word decidable is rendered as \
    Decidable-valued computable definitions that take an EmptinessDecider; the decider type does \
    not by itself exclude classical inhabitants, so Theorems 9.3 and 9.4 are computable \
    reductions from a given emptiness decider, not statements in a machine model of computability \
    (with a computable decider, as for finiteState, they run). Theorem 9.3: \
    decidableTuplesInterPiEqEmpty turns an EmptinessDecider into a decision procedure for tuples \
    A ∩ L(M₁) × ⋯ × L(Mₙ) = ∅ with finite DFAs M_i, by tuples_inter_pi_eq_empty_iff and the \
    product with the DFAs in the finite control (accepts_inter). Theorem 9.4: \
    decidableNotMemOfTuples decides D-independence of the language of a finite DFA for an (n + \
    1)-dependence system D and an automaton whose relation satisfies the two conditions on ω_D; \
    the shared step with entry multitape-automaton-dependence-decidability is \
    notMem_iff_inter_pi_eq_empty. As there, D is a system of sets of words in X* (the source uses \
    X⁺), L(M) may contain λ, and tuple components may be empty; that entry explains how a source \
    system on X⁺ is recovered. The source's assumption |X| > 1 (p. 522) is not needed. Table 9.2, \
    storage type finite state: finiteState, with emptinessDeciderOfFintype for every storage type \
    with finitely many configurations (reachability, accepts_eq_empty_iff_guessDFA). Entry \
    multitape-automaton-dependence-decidability covers Theorems 9.3 and 9.4 for finite-state \
    storage in another automaton model (Mathlib NFAs over TapeAction n α); no bridge between the \
    two models is proved. The chapter cites [62] (not consulted) and gives no proofs; the proofs \
    are original. The equivalence of the membership and the emptiness problem (p. 578, cited to \
    [62]) is proved in both directions as computable reductions: \
    membershipDeciderOfEmptinessDecider (product with the DFA of the word, accepts_wordDFA) \
    and emptinessDeciderOfMembershipDecider (erase all input reads and ask for the empty word, \
    Automaton.accepts_eq_empty_iff_eraseReads); both proofs are original. Pushdown (pp. \
    578–579): pushdown Z over a stack alphabet Z (tests compare the topmost symbol, none for the \
    empty stack; instructions push a symbol or pop, undefined on the empty stack), and \
    emptinessDeciderPushdown for finite Z, by accepts_eq_empty_iff_not_accR: an original \
    saturation of summaries (inductive Summ and AccR, computed by iterating their rules to a \
    fixed point), not the route through context-free languages cited in the chapter. Theorems \
    9.3 and 9.4 therefore apply to pushdown [n, X]-automata. The stack row of Table 9.2 (2-ps, \
    g-3-ps, 2-codes) uses stack storage (symbols below the top readable), which is not covered. \
    Not covered: the families of the finite-state row of Table 9.2 \
    (𝓛_3-ps, 𝓛_4-ps, 𝓛_pₙ, 𝓛_iₙ, 𝓛_oₙ, 𝓛_sₙ, 𝓛_b, 𝓛_h, 𝓛_u, 𝓛_solid, 𝓛_interₙ): no ω_D automaton \
    is given for any of them here; the storage types stack, iterated pushdowns and stacks, and \
    reversal-bounded counters; the stack row of Table 9.2; and Example 9.1."
