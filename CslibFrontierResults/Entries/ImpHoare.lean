/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Languages.Imp.Hoare

/-!
# Collected results: partial-correctness Hoare logic for IMP

Registers soundness and semantic relative completeness of partial-correctness Hoare logic for
`IMP` (`original := true`, `sources := []`). The proof system and weakest-liberal-precondition
completeness argument follow classical axiomatic semantics; the scope credits the literature
and records the exact shallow-embedding and language conventions of this library.
-/

register_result "imp-hoare-sound-complete" where
  title := "Soundness and semantic relative completeness of partial-correctness Hoare logic \
    for IMP"
  topic := "computability"
  original := true
  sources := []
  theorems := [Cslib.Languages.Imp.Hoare.sound, Cslib.Languages.Imp.Hoare.complete,
    Cslib.Languages.Imp.hoare_iff_validTriple, Cslib.Languages.Imp.hoare_iff_all_execStmt]
  review := .recorded
  reviewNote := "Awaiting separate-context non-author statement and definition check on the PR \
    (not human review)."
  scope := "Library-original statement over Cslib.Languages.Imp (Semantics.lean). Soundness \
    (Hoare.sound) and semantic relative completeness (Hoare.complete) establish the three-way \
    equivalence between the five-rule inductive Hoare proof system, big-step partial-correctness \
    validity ValidTriple over EvalStmt (hoare_iff_validTriple), and postcondition preservation \
    over all terminating fuel-bounded runs of execStmt (hoare_iff_all_execStmt). Assertions are \
    shallowly embedded Lean predicates State → Prop, the rule of consequence uses Lean \
    implication rather than a separate first-order oracle, and expressiveness of the weakest \
    liberal precondition wlp holds directly in the meta-logic. Language conventions match \
    Cslib.Languages.Imp: one-armed conditional ifThen b s, derived Stmt.noop, finite-support \
    integer states State, and totalized integer division in evalAExp. Historical credit: \
    axiomatic rules follow Hoare1969, relative completeness follows Cook1978, and the \
    weakest-liberal-precondition presentation follows Winskel1993, Chapters 6 and 7; no \
    correspondence with Cook's syntactic first-order assertion language is claimed."
