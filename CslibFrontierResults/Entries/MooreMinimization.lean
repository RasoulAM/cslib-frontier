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
# Collected results: shortest distinguishing words from Moore partition refinement

Registers computable global shortest distinguishing-word extraction from Moore partition refinement
as a library-original formulation (`original := true`, `sources := []`) over
`Cslib.Automata.DA.FinAcc`. The entry's scope credits the literature (`BassinoDavidNicaud2009` and
`Moore1956`) and states the exact library setting and exclusions.
-/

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
    M.mooreFinalPartition p hp = M.mooreFinalPartition q hq), some [] iff they differ in \
    acceptance at round 0, and some w that distinguishes p and q with global minimum length at \
    most M.mooreStrictRefinements otherwise. Literature credit: builds on the k-equivalence \
    partition refinement of Moore1956 (Automata Studies, pp. 129-153) and BassinoDavidNicaud2009 \
    (STACS 2009, LIPIcs Vol. 3, pp. 123-134, DOI 10.4230/LIPIcs.STACS.2009.1822, Sections \
    2.2-2.3); no formal source-endpoint correspondence is claimed, and Word-RAM running-time and \
    average-case complexity bounds are out of scope."
