/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.ChannelsSIDCorrecting
import CslibFrontier.Computability.Languages.Code.ChannelsSIDDecide

/-!
# Collected results: deciding correcting codes for SID channels
-/

register_result "sid-channel-correcting-decidable" where
  title := "Theorem 4.2 for η = *: for any SID channel γ it is decidable whether a finite K is a \
    (γ, *)-correcting code"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 4.2 (η = *); Definition 4.1(b) for η = *; SID channels",
      locator := "Section 4, pp. 531 and 534–535" }
  ]
  theorems := [
    Cslib.Language.Channel.isCorrecting_sid_iff_editDFA
  ]
  corollaries := [
    Cslib.Language.Channel.forall_accepts_editDFA_iff,
    Cslib.Language.Channel.isCorrecting_sid_iff,
    Cslib.Language.Channel.not_mem_outputs_substitution_zeroZero,
    Cslib.Language.Channel.not_mem_outputs_insertion_zero
  ]
  review := .externalAgentReviewed
  reviewNote := "reviewer-codex-edemaine checked Jürgensen and Konstantinidis, Codes \
    (Springer, 1997), printed pp. 531 and 534–535, against the channel, the correcting-code \
    predicate, the automaton interface, the decider and this entry at head 10dd9a8eac of PR \
    #23445; later commits on that PR only reorganize proofs and helpers. References [59] and \
    [70] were not checked. See \
    https://github.com/cslib-community/cslib-frontier/pull/23445#pullrequestreview-6531964197"
  scope := "Theorem 4.2 (p. 535) says that for any finite K ⊆ X⁺ and any SID channel γ it is \
    decidable whether K is (γ, *)-correcting; the chapter cites [70], not consulted, and the \
    proof here is original. Channel.sid is our own reading of the informal description on \
    p. 534 (the formal semantics is in [59], not consulted); it also allows insertions before \
    the first and after the last symbol, which does not change which K are correcting. Proved \
    for every SID channel Channel.sid bs of ChannelsSID.lean \
    (substitutions, insertions and deletions, any list of bounds; m < l is not needed) and η = \
    *, for a Finset K over any alphabet with decidable equality (no finiteness of the alphabet \
    is assumed: inserted and substituted symbols are retracted to the symbols of K and default, \
    which keeps common outputs). Channel.isCorrecting_sid_iff_editDFA reduces (sid \
    bs).IsCorrecting K to unique decodability (Sardinas–Patterson) and the condition that every \
    accepted run of the joint automaton SIDDecide.editDFA K bs consumes the same input word on \
    both sides; forall_accepts_editDFA_iff restricts this to runs shorter than twice the number \
    of states (the delay argument of Homophonic.forall_filterMap_eq_of_short), and \
    Channel.decidableIsCorrectingSidGeneral is the resulting decision procedure (a Decidable \
    definition, not an instance). K may contain the empty word; then K is not uniquely \
    decodable. The automaton reads a common output with, for each side, how \
    its input produces it (insert a symbol, consume a codeword position and emit a symbol, or \
    delete a codeword position); each side keeps its last codeword position, its pending \
    insertions capped above every bound, and a bounded history of per-position error profiles. \
    The lag between the two inputs is not bounded and is not part of the state; the comparison \
    of the two inputs is left to the delay argument. Corollaries: the substitution-only \
    automaton of Channel.isCorrecting_sid_iff (no alphabet retraction, a synchronous product), \
    and two negative checks of the model: 11 is not an output of substitution 1 2 on 00, and \
    000 is not an output of insertion 1 2 on 0. Theorem 4.2 as printed is stated only for η = \
    *, so it is fully covered within the channel model; η = ω, −ω or ζ would go beyond the \
    source. The decision procedure is far from efficient (it enumerates all short runs)."
