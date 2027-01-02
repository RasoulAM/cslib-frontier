/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.ChannelsAnySchemaBoundedCorrecting

/-!
# Collected results: error-detecting and error-correcting codes for η ∈ {≤ω, ≤−ω, ≤ζ}
-/

register_result "channel-all-schemata-bounded-correcting" where
  title := "Error-detecting and error-correcting codes for the bounded index sets \
    η ∈ {≤ω, ≤−ω, ≤ζ} on channels over all word schemata (Definition 4.1)"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Definition 4.1 (η = ≤ω, ≤−ω, ≤ζ)",
      locator := "Section 3, p. 525 (η-messages, Definitions 3.4, 3.5); Section 4, p. 531" }
  ]
  theorems := [
    Cslib.Language.FullChannel.isLeOmegaCorrecting_mirror_iff,
    Cslib.Language.FullChannel.isLeZetaCorrecting_mirror_iff,
    Cslib.Language.FullChannel.isLeZetaCorrecting_iff,
    Cslib.Language.FullChannel.isLeOmegaCorrecting_iff_toChannel
  ]
  corollaries := [
    Cslib.Language.FullChannel.isLeOmegaDetecting_mirror_iff,
    Cslib.Language.FullChannel.isLeZetaDetecting_mirror_iff,
    Cslib.Language.FullChannel.isLeOmegaCorrecting_iff,
    Cslib.Language.FullChannel.isLeNegOmegaCorrecting_iff,
    Cslib.Language.FullChannel.isLeOmegaDetecting_iff,
    Cslib.Language.FullChannel.isLeNegOmegaDetecting_iff,
    Cslib.Language.FullChannel.isLeZetaDetecting_iff,
    Cslib.Language.FullChannel.isCorrectingOn_union_iff,
    Cslib.Language.FullChannel.isDetectingOn_union_iff,
    Cslib.Language.FullChannel.IsLeZetaCorrecting.isLeOmegaCorrecting,
    Cslib.Language.FullChannel.IsLeZetaCorrecting.isLeNegOmegaCorrecting,
    Cslib.Language.FullChannel.IsLeZetaCorrecting.isZetaCorrecting,
    Cslib.Language.FullChannel.isLeOmegaCorrecting_noiseless_iff,
    Cslib.Language.FullChannel.isLeNegOmegaCorrecting_noiseless_iff,
    Cslib.Language.FullChannel.isLeZetaCorrecting_noiseless_iff,
    Cslib.Language.FullChannel.isLeOmegaDetecting_noiseless_iff,
    Cslib.Language.FullChannel.isLeNegOmegaDetecting_noiseless_iff,
    Cslib.Language.FullChannel.isLeZetaDetecting_noiseless_iff
  ]
  review := .recorded
  scope := "On the channel model of channel-all-schemata-proposition-4-1 (FullChannel on word \
    schemata of all index sets), Definition 4.1(a) and (b) for η ∈ {≤ω, ≤−ω, ≤ζ}, completing the \
    seven index sets that Definition 4.1 lists (p. 531: *, ω, −ω, ≤ω, ≤−ω, ζ, ≤ζ). The \
    ≤θ-messages are the word schemata of S(K^{≤θ}) (p. 525): finite and right-infinite for ≤ω, \
    finite and left-infinite for ≤−ω, all four kinds for ≤ζ (leOmegaMessages, leNegOmegaMessages, \
    leZetaMessages). A ≤θ-code (Definitions 3.4, 3.5) is a θ'-code for every θ' ≤ θ, since \
    factorizations of a message have its kind of index set; as ω- and (−ω)-codes are codes and \
    ζ-codes are ω- and (−ω)-codes, the definitions use IsOmegaCode, IsNegOmegaCode and \
    IsZetaCode. As for η ∈ {*, ω, −ω, ζ}, messages are compared up to the equivalence ∼ and the \
    predicates are stated for any channel. Results (original companions, the source states none \
    for these index sets): duality with the dual channel (K is (γ, ≤−ω)-correcting iff its \
    reversal is (γ̃, ≤ω)-correcting; ≤ζ is self-dual), also for detecting codes; under 𝒫₀, \
    outputs on messages of different kinds differ, so (γ, ≤θ)-correcting or detecting means the \
    same for each kind of message separately (for ≤ζ: *, ω, −ω and ζ), and (γ, ≤ω)-correcting \
    agrees with Channel.IsCorrectingLeOmega of channel-synchronization-le-omega on the part of γ \
    on 𝓘(X^{≤ω}); restriction from ≤ζ to ≤ω, ≤−ω and ζ without 𝒫₀; for the noiseless channel the \
    (γ, ≤θ)-correcting and detecting codes are exactly the θ-codes. Correction of an earlier \
    record (not a source erratum): the module docstring and the scope of \
    channel-all-schemata-proposition-4-1 said the printed list in Definition 4.1 omits ζ; it does \
    not (p. 531, also Definitions 4.2 and 4.3, pp. 535–536). Definitions 4.2 and 4.3 and \
    Theorem 4.3 on this channel model are channel-all-schemata-synchronization."
