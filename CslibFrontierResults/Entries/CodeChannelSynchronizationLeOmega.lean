/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.ChannelSynchronizationLeOmega

/-!
# Collected results: correction, synchronization and decoding for η = ≤ω
-/

register_result "channel-synchronization-le-omega" where
  title := "Synchronization bounds decoding delay and is characterized by synchronizing pairs \
    for finite or right-infinite messages over a channel (Theorems 4.3 and 4.4, η = ≤ω)"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Definitions 4.1(b), 4.2, 4.3 and Theorems 4.3, 4.4 (η = ≤ω)",
      locator := "Section 2, pp. 518–519 (concatenation, X^{≤ω}); Section 3, p. 523 \
        (Definition 3.2, 𝒫₀–𝒫₃) and p. 525 (η-codes); Section 4, pp. 531–539" }
  ]
  theorems := [
    Cslib.Language.Channel.IsUniformlySynchronousLeOmega.isRightDecodableLeOmega,
    Cslib.Language.Channel.exists_isUniformlySynchronousLeOmega_iff,
    Cslib.Language.Channel.IsUniformlySynchronousLeOmega.hasSynchronizingPairsLeOmega,
    Cslib.Language.Channel.HasSynchronizingPairsLeOmega.isUniformlySynchronousLeOmega
  ]
  corollaries := [
    Cslib.Language.Channel.IsCorrectingLeOmega.isCorrecting,
    Cslib.Language.Channel.IsCorrectingLeOmega.isOmegaCorrecting,
    Cslib.Language.Channel.isCorrectingLeOmega_iff,
    Cslib.Language.Channel.isCorrectingLeOmega_iff_isOmegaCorrecting,
    Cslib.Language.Channel.IsAdmissibleForTail.three_at,
    Cslib.Language.Channel.IsAdmissibleForTail.mem_outputs_three,
    Cslib.Language.Channel.isAdmissibleForTail_three_of,
    Cslib.Language.Channel.isAdmissibleForTail_fin_iff,
    Cslib.Language.Channel.IsUniformlySynchronousLeOmega.isUniformlySynchronous,
    Cslib.Language.Channel.isUniformlySynchronous_of_isUniformlySynchronousLeOmega_noiseless
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-23173 at commit \
    4477f17650 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8; scan SHA-256 \
    10c9ada5…a83bab), printed pp. 518–540 from rendered page images, failed only on a Proposition \
    4.1 citation \
    (https://github.com/cslib-community/cslib-frontier/pull/23173#issuecomment-8114994582); after \
    the fix, the re-check by claude-source-23173-r2 at commit a8cec50759 (the merged head of \
    #23173): PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/23173#issuecomment-8116124058)."
  scope := "On the channel model of p-channels-error-correcting-codes (word schemata in \
    S(X^{≤ω})), extends the η = * notions of channel-synchronization-decodability and \
    channel-synchronizing-pairs to η = ≤ω, the finite and right-infinite messages, next to right \
    (γ, ≤ω)-decodability of channel-decodability-example43. Definitions: Definition 3.2 for a \
    finite factorization whose last factor may be right-infinite (Channel.IsAdmissibleForTail); \
    (γ, ≤ω)-correcting codes (Definition 4.1(b); a ≤ω-code is an ω-code, as finite and \
    right-infinite messages only have factorizations of their own kind and ω-codes are codes); \
    uniformly (γ, ≤ω)-synchronous codes (Definition 4.2) and (γ, ≤ω)-synchronizing pairs \
    (Definition 4.3). In these, the words left of a right-infinite factor (u, z₁, and the outputs \
    w', x, y on finite inputs) are finite words, since the concatenations u w' v and z₁ w must be \
    defined (p. 518) and outputs on finite inputs are finite under 𝒫₀; the standing assumptions \
    (P-channel, (γ, ≤ω)-correcting) are not part of the definitions. Theorem 4.4 (η = ≤ω): a \
    (γ, ≤ω)-correcting code that is uniformly (γ, ≤ω)-synchronous with delay n is right \
    (γ, ≤ω)-decodable with delay n, over any channel, following the source's proof. Theorem 4.3 \
    (η = ≤ω): (a) with delay n gives (b) with the same n over any channel when different \
    ≤ω-messages have disjoint output sets; (b) with n gives (a) with delay 2n under 𝒫₁, 𝒫₃ and \
    [] ∉ K (K ⊆ X⁺ in the source); the proof follows the η = * one, chaining blocks of admissible \
    factorizations at the times of the whole word. Original companion results: an immediate ≤ω \
    analogue of the first statement of Proposition 4.1 (which the source states only for \
    η ∈ {ω, −ω}): (γ, ≤ω)-correcting implies (γ, *)-correcting, without |K| > 1 or a P-channel; \
    (γ, ≤ω)-correcting implies (γ, ω)-correcting; under 𝒫₀ it is equivalent to (γ, *)- and \
    (γ, ω)-correcting, and under 𝒫₀ and (unguarded) 𝒫₂ with |K| > 1 to (γ, ω)-correcting. Also \
    original: under 𝒫₀, uniform (γ, ≤ω)-synchronization with delay n implies uniform \
    (γ, *)-synchronization with delay n. Theorem 12.1 for η = ≤ω is \
    four-block-codes-deletion-decodable-le-omega. Definition 4.1 for η ∈ {≤ω, ≤−ω, ≤ζ} on \
    channels over all word schemata is in channel-all-schemata-bounded-correcting, and \
    Definitions 4.2 and 4.3 there with Theorem 4.3 for η = ≤−ω, and for η = ≤ζ in direction \
    (b) ⇒ (a) (and (a) ⇒ (b) for stationary length-preserving channels), are in \
    channel-all-schemata-synchronization."
