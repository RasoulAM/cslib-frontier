/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.Transducers.FiniteTransducer

/-! # Collected results: standard form for finite transducers -/

register_result "finite-transducer-standard-form" where
  title := "Every finite transducer with word moves is equivalent to one in standard form"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 2.17",
      locator := "Vol. 1, Ch. 2, §2.4, pp. 66–69" }
  ]
  theorems := [
    Cslib.Automata.FiniteTransducer.translates_toStandard_iff
  ]
  corollaries := [
    Cslib.Automata.FiniteTransducer.finite_toStandard_moves,
    Cslib.Automata.RationalTransducer.translates_toFiniteTransducer_iff
  ]
  review := .externalAgentReviewed
  reviewNote := "codex-yu-source-22651 checked Yu, Regular Languages (Springer, 1997), \
    printed pp. 43 and 66–70, including the diagrams on p. 69. See \
    https://github.com/cslib-community/cslib-frontier/pull/22651#pullrequestreview-6519924981"
  scope := "A finite transducer (Cslib.Automata.FiniteTransducer, p. 66) has finitely many \
    states and a finite set of moves (p, u, q, v) with words u ∈ Σ*, v ∈ Δ*, i.e. the finite \
    graph of σ; v ∈ T(u) if a run from s to a final state reads u and writes v (p. 67). The \
    standard form (p. 69: σ from Q × (Σ ∪ {λ}) to 2^(Q × (Δ ∪ {λ}))) is the existing \
    Cslib.Automata.RationalTransducer. Theorem 2.17: FiniteTransducer.toStandard replaces each \
    move by a chain of single-letter moves through new states and defines the same \
    transduction. The chain first reads the input letters and then writes the output letters, \
    while the chapter splits the input first (writing the output word on the first input letter) \
    and then the output; both give one-letter moves. toStandard has finitely many moves \
    (FiniteTransducer.finite_toStandard_moves), also over infinite alphabets. \
    Conversely, over finite alphabets every RationalTransducer is a FiniteTransducer with the \
    same transduction. The chapter sketches the construction and says the equivalence is clear; \
    the proof is original."
