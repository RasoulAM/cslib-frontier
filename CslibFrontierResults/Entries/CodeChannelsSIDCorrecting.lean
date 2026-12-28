/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.ChannelsSIDCorrecting

/-!
# Collected results: deciding correcting codes for substitution SID channels
-/

register_result "sid-channel-correcting-decidable" where
  title := "Theorem 4.2 for substitution SID channels and η = *: it is decidable whether a \
    finite K is a (γ, *)-correcting code"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 4.2 (substitution-only SID channels); Definition 4.1(b) for η = *; \
        SID channels",
      locator := "Section 4, pp. 531 and 534–535" }
  ]
  theorems := [
    Cslib.Language.Channel.isCorrecting_sid_iff
  ]
  corollaries := [
    Cslib.Language.Channel.not_mem_outputs_substitution_zeroZero,
    Cslib.Language.Channel.not_mem_outputs_insertion_zero
  ]
  review := .recorded
  scope := "Theorem 4.2 (p. 535) says that for any finite K ⊆ X⁺ and any SID channel γ it is \
    decidable whether K is (γ, *)-correcting; the chapter cites [70], not consulted, and the \
    proof here is original. Proved for the SID channels Channel.sid bs of ChannelsSID.lean \
    whose bounds count only substitutions (every b ∈ bs has b.kinds ⊆ {sub}), for instance \
    Channel.substitution m l for all m and l (m < l is not needed), and for η = *: \
    Channel.isCorrecting_sid_iff reduces (sid bs).IsCorrecting K, for a Finset K, to unique \
    decodability (decided by Sardinas–Patterson) and emptiness of an explicit DFA, and \
    Channel.decidableIsCorrectingSid and decidableIsCorrectingSubstitution are the resulting \
    decision procedures (Decidable definitions, not instances). K may contain the empty word; \
    then K is not uniquely decodable. The DFA reads two factorizations over K of words of equal \
    length in parallel, as sequences of codeword positions, with two substitution sets that \
    cover the positions where the words differ and pass every window check. Not covered: SID \
    channels that allow insertions or deletions (outputs of other lengths; the joint automaton \
    would also have to track the lag between the two inputs), η = ω (not attempted), and η ∈ \
    {−ω, ζ} (not in the channel model of Channels.lean). The corollaries are small negative \
    checks of the model: 11 is not an output of substitution 1 2 on 00, and 000 is not an \
    output of insertion 1 2 on 0."
