/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.ChannelsSID

/-!
# Collected results: SID channels are P-channels
-/

register_result "sid-channel-p-channel" where
  title := "Theorem 4.1: every SID channel (substitutions, insertions, deletions, at most m errors \
    of the bounded kinds in any l consecutive symbols, m < l) is a P-channel (η ∈ {*, ω})"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 4.1; Definitions 3.2 and 3.3, conditions P0–P3; Fig. 3.1",
      locator := "Section 3, pp. 522–525; Section 4, pp. 534–535" }
  ]
  theorems := [
    Cslib.Language.Channel.isPChannel_sid
  ]
  corollaries := [
    Cslib.Language.Channel.isPChannel_sid_iff,
    Cslib.Language.Channel.preservesFiniteness_sid,
    Cslib.Language.Channel.not_preservesFiniteness_sid,
    Cslib.Language.Channel.hasAdmissibleFactorizations_sid,
    Cslib.Language.Channel.isContextIndependent_sid,
    Cslib.Language.Channel.deletion_eq_sid,
    Cslib.Language.Channel.mem_outputs_sid_fig31
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-23172 at commit \
    d1131ce1ae (the merged head of #23172) against JurgensenKonstantinidis1997 (first edition, \
    Vol. 1, Ch. 8; scan SHA-256 10c9ada5…a83bab), printed pp. 522–525 and 532–535 from rendered \
    page images: PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/23172#issuecomment-8114974214)."
  scope := "The chapter describes SID channels only informally (p. 534) and cites [59], not \
    consulted, for their formal semantics and for Theorem 4.1. Channel.sid is our own reading: \
    an error pattern gives, for each input position k, the word inserted before the symbol at \
    k (at k = |w|: after the end), whether that symbol is deleted, and the symbol substituted \
    for it; a list of bounds (K, m, l) says that any l consecutive positions carry at most m \
    errors with kinds in K (an inserted word counts with its length; windows also extend \
    beyond the ends of the word, as for δ(m, l)); kinds no bound mentions are forbidden; and \
    the output may be received at any time (p. 524). This covers bounds on the total of \
    several kinds and on each kind separately, and their combinations, as on p. 534. Sanity \
    checks: δ(m, l) of Channel.deletion is sid [({del}, m, l)], and the transmission of Fig. \
    3.1 (p. 525) is possible on sid [({ins, del}, 1, 3)]. Proves Theorem 4.1 for these \
    channels under the chapter's hypothesis m < l, on finite and right-infinite word schemata \
    (η ∈ {*, ω}); the proof is ours. Original refinement: sid bs is a P-channel exactly when \
    deletions are forbidden or bounded by some (K, m, l) with del ∈ K and m < l, since only \
    P0 can fail. Not formalized: left-infinite and bi-infinite word schemata (η ∈ {−ω, ζ}), \
    which the channel model of Channels.lean does not cover, and the modified model for error \
    bursts mentioned in footnote 19 (p. 534)."
