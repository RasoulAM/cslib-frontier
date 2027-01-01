/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.RegularZetaDecision

/-!
# Collected results: a decidable sufficient condition for regular ζ-codes
-/

register_result "regular-zeta-code-criterion" where
  title := "A decidable sufficient condition for regular languages to be ζ-codes"
  topic := "formal languages"
  original := true
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 3.2 (case η = ζ, partial)",
      locator := "Vol. 1, Ch. 8, §3, pp. 525–528" }
  ]
  theorems := [
    Cslib.Language.isZetaCode_accepts_of_not_hasDisjointCycle,
    Cslib.Language.exists_isZetaCode_hasDisjointCycle
  ]
  corollaries := [
    Cslib.Language.exists_isUniquelyDecodable_not_hasDisjointCycle
  ]
  review := .recorded
  scope := "Original sufficient condition, not the full decision procedure; the source gives only \
    a proof sketch for Theorem 3.2 (p. 528) and attributes the ζ case to another paper, which was \
    not consulted. For any Mathlib DFA M over an inhabited alphabet with finitely many states and \
    decidable acceptance: if M.accepts is a code (IsUniquelyDecodable) and the product automaton \
    pairDFA M of regular-code-decidability has no disjoint cycle (HasDisjointCycle: a state at a \
    factor end of the first marking track, with the second track not dead, and a loop back to it \
    that marks both tracks but no letter on both), then M.accepts is a ζ-code (IsZetaCode, from \
    omega-codes). Both conditions are decidable for a finite alphabet \
    (instDecidableIsUniquelyDecodableAccepts in regular-code-decidability, and \
    instDecidableHasDisjointCycle). The proof first derives that M.accepts is an ω-code and a \
    (−ω)-code: two distinct ω-factorizations over a code, after their common first words, share no \
    factor end, and pigeonhole gives a disjoint cycle; over the reversal, read backwards, every \
    factor end of one factorization lies strictly inside a word of the other, and pigeonhole on \
    the state of M on the reversed rest of that word gives one. Then two ζ-factorizations over an \
    ω-code and (−ω)-code with a common cut are equivalent, so two non-equivalent ones have \
    disjoint cuts, and pigeonhole gives the cycle. The condition applies to the automaton of the \
    code {101, 01} over Bool (Example 3.1(3), p. 526; the absence of a disjoint cycle is checked \
    by decide +kernel). Being a code, or even an ω-code and a (−ω)-code, does not suffice alone: \
    {01, 10} (Example 3.1(2), p. 525; exists_isBiprefix_not_isZetaCode in omega-codes). The \
    condition is not necessary: {00} is a ζ-code whose automaton has a disjoint cycle, from the \
    factorizations of ⋯000⋯ cut at even and at odd positions, which are shifts of each other. Not \
    formalized: the exact decision procedure. Obstruction (argued in the module docstring, not \
    formalized): no criterion that inspects only cycles (periodic witnesses) can be exact, because \
    K₃ = {00, 11, 10} is uniform, hence an ω-code and a (−ω)-code, and is not a ζ-code (⋯111000⋯ \
    cut at even and at odd positions, a non-periodic word), while every periodic bi-infinite word \
    has only equivalent factorizations over K₃ (disjoint parity cuts exclude the factor 01, so the \
    word is constant). An exact procedure would need two-sided witnesses (a loop, a path, a second \
    loop), which are not treated here."
