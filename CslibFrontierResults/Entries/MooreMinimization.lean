/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.DA.MooreMinimization

/-!
# Collected results: Moore DFA minimization and shortest distinguishing words

Registers computable Moore partition-refinement DFA minimization and global shortest
distinguishing-word extraction as library-original formulations (`original := true`,
`sources := []`) over `Cslib.Automata.DA.FinAcc`. Both constructions follow classical partition
refinement; each entry's scope credits the literature (`BassinoDavidNicaud2009` and `Moore1956`)
and states the exact library setting and exclusions.
-/

register_result "moore-dfa-minimization" where
  title := "Computable Moore DFA partition-refinement minimization, k-equivalence, and \
    n - b stabilization"
  topic := "automata theory"
  original := true
  sources := []
  theorems := [
    Cslib.Automata.DA.FinAcc.mooreRoundVec_eq_iff,
    Cslib.Automata.DA.FinAcc.mooreStrictRefinements_le_sub,
    Cslib.Automata.DA.FinAcc.language_mooreMinimize,
    Cslib.Automata.DA.FinAcc.isMinimalAutomaton_mooreMinimize
  ]
  corollaries := [
    Cslib.Automata.DA.FinAcc.mooreRoundVec_stabilizes_at_sub_two,
    Cslib.Automata.DA.FinAcc.isMinimalAutomaton_mooreMinimize_reachableDerivDA
  ]
  review := .recorded
  reviewNote := "Awaiting separate-context non-author statement and definition check on the PR \
    (not human review)."
  scope := "Library-original formulation over complete finite deterministic automata \
    M : Cslib.Automata.DA.FinAcc State α with [Fintype State] [DecidableEq State] [FinEnum α] \
    [DecidablePred (· ∈ M.accept)] (requiring no [FinEnum State], so \
    RegularExpression.reachableDerivDA plugs in directly). All public definitions and instances \
    are computable (zero noncomputable declarations) and run without any semantic equivalence \
    oracle: reachableList / reachableFinDA prune unreachable states via \
    Cslib.Reachability.worklistBFS, mooreRoundVec / mooreTrace materialize flat Vector Nat n \
    partitions by lexicographically sorting successor-block signatures, mooreRoundVec_eq_iff \
    mooreStrictRefinements_le_sub and mooreRoundVec_stabilizes_at_sub_two prove stabilization in \
    at most n - b (and n - 2) strict refinements (excluding the terminal equality check), and \
    mooreMinimize constructs the quotient DFA with precomputed transition and acceptance tables \
    satisfying language_mooreMinimize and isMinimalAutomaton_mooreMinimize (via \
    isMinimalAutomaton_iff). Literature credit: partition-refinement algorithm and stabilization \
    presentation follow BassinoDavidNicaud2009 (STACS 2009, LIPIcs Vol. 3, pp. 123-134, DOI \
    10.4230/LIPIcs.STACS.2009.1822, Sections 2.2-2.3, Proposition 2.1; note Lemma 2.3 counts \
    main-loop iterations including the terminal equality check), building on the historical \
    algorithm of Moore1956 (Automata Studies, pp. 129-153); no formal source-endpoint \
    correspondence is claimed, and Word-RAM running-time bounds and the Section 3 average-case \
    complexity analysis are out of scope."

register_result "moore-dfa-distinguishing-words" where
  title := "Global shortest distinguishing words from Moore partition-refinement traces"
  topic := "automata theory"
  original := true
  sources := []
  theorems := [
    Cslib.Automata.DA.FinAcc.distinguishingWord_eq_none_iff,
    Cslib.Automata.DA.FinAcc.distinguishingWord_spec
  ]
  corollaries := [
    Cslib.Automata.DA.FinAcc.distinguishingWord_eq_none_iff_mooreBlock_eq,
    Cslib.Automata.DA.FinAcc.distinguishingWord_eq_some_nil_iff,
    Cslib.Automata.DA.FinAcc.length_distinguishingWord_le_rounds
  ]
  review := .recorded
  reviewNote := "Awaiting separate-context non-author statement and definition check on the PR \
    (not human review)."
  scope := "Library-original computable distinguishingWord extractor for any pair of reachable \
    states p, q of a complete finite DFA M : Cslib.Automata.DA.FinAcc State α with [Fintype State] \
    [DecidableEq State] [FinEnum α] [DecidablePred (· ∈ M.accept)]. Backtracks through \
    M.reachableFinDA.mooreTrace from the first split round without any semantic equivalence \
    oracle, returning none iff p and q have identical residual languages (equivalently, \
    M.mooreBlock p hp = M.mooreBlock q hq), some [] iff they differ in acceptance at round 0, \
    and some w that distinguishes p and q with global minimum length at most \
    M.mooreStrictRefinements otherwise. Literature credit: builds on the k-equivalence partition \
    refinement of Moore1956 (Automata Studies, pp. 129-153) and BassinoDavidNicaud2009 (STACS \
    2009, LIPIcs Vol. 3, pp. 123-134, DOI 10.4230/LIPIcs.STACS.2009.1822, Sections 2.2-2.3); no \
    formal source-endpoint correspondence is claimed, and Word-RAM running-time and average-case \
    complexity bounds are out of scope."
