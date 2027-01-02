/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.ChannelSynchronizationAnySchema

/-!
# Collected results: synchronization on channels over all word schemata
-/

register_result "channel-all-schemata-synchronization" where
  title := "Uniformly synchronous codes and synchronizing pairs on channels over all word \
    schemata (Definitions 4.2, 4.3), Theorem 4.3 for η = ≤−ω, and partial cases of Theorem 4.3 \
    for η = ≤ζ"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Definitions 4.2, 4.3 (generic; Definition 4.2 and statement (b) of Theorem 4.3 \
        spelled out for η = ≤−ω, ≤ζ) and Theorem 4.3 (η = ≤−ω; η = ≤ζ: (b) ⇒ (a), and (a) ⇒ (b) \
        for length-preserving channels)",
      locator := "Section 2, pp. 516–518 (concatenation); Section 3, p. 523 (Definition 3.2, \
        𝒫₁, 𝒫₃) and p. 525 (η-messages); Section 4, pp. 535–537" }
  ]
  theorems := [
    Cslib.Language.FullChannel.exists_isUniformlySynchronousLeNegOmega_iff,
    Cslib.Language.FullChannel.HasSynchronizingPairsOn.isUniformlySynchronousOn,
    Cslib.Language.FullChannel.HasSynchronizingPairsLeZeta.isUniformlySynchronousLeZeta,
    Cslib.Language.FullChannel.exists_isUniformlySynchronousLeZeta_iff_of_length_eq
  ]
  corollaries := [
    Cslib.Language.FullChannel.IsUniformlySynchronousOn.hasSynchronizingPairsOn_of_regroupsRight,
    Cslib.Language.FullChannel.IsUniformlySynchronousLeNegOmega.hasSynchronizingPairsLeNegOmega,
    Cslib.Language.FullChannel.HasSynchronizingPairsLeNegOmega.isUniformlySynchronousLeNegOmega,
    Cslib.Language.FullChannel.IsUniformlySynchronousLeZeta.hasSynchronizingPairs_of_length_eq,
    Cslib.Language.FullChannel.isContextPair_leNegOmega,
    Cslib.Language.FullChannel.isContextPair_leZeta,
    Cslib.Language.FullChannel.regroupsRight_of_fin,
    Cslib.Language.FullChannel.regroupsRight_leZeta,
    Cslib.Language.FullChannel.regroupsRight_leZeta_noiseless,
    Cslib.Language.AnySchema.glue_append_equiv,
    Cslib.Language.FullChannel.IsAdmissibleFor₃.mem_outputs,
    Cslib.Language.AnySchema.append₃_eq_glue,
    Cslib.Language.AnySchema.glue_append_left,
    Cslib.Language.AnySchema.glue_append_right
  ]
  review := .recorded
  scope := "On the channel model of channel-all-schemata-proposition-4-1 (FullChannel on word \
    schemata of all index sets), Definitions 4.2 (uniformly (γ, η)-synchronous codes with delay \
    n) and 4.3 ((γ, η)-synchronizing pairs) for given contexts and messages \
    (IsUniformlySynchronousOn, IsSynchronizingPairOn), which give them for the index sets η ∈ {ω, \
    −ω, ζ, ≤−ω, ≤ζ} that channel-synchronization-decodability (η = *) and \
    channel-synchronization-le-omega (η = ≤ω) do not cover; both definitions list all seven index \
    sets (pp. 535–536). Definition 4.2 and statement (b) of Theorem 4.3 are spelled out for η = \
    ≤−ω and η = ≤ζ, the cases of Theorem 4.3 treated here. The received word u w' v \
    and the input z₁ w z₂ must be defined, so by the table of p. 516 the left contexts are in \
    X^{≤−ω} ∩ X^{≤η} and the right ones in X^{≤ω} ∩ X^{≤η}; z₁ w and w z₂ range over S(K^{≤η}) \
    and z₁ w z₂ over S(K^η) (for ω: S(K^{≤ω}) and S(K^ω)), and the received word u w' v is an \
    output of γ on such a message, in ⟨S(K^η)⟩_γ. The concatenation u a v is \
    AnySchema.glue, which agrees with AnySchema.append₃; middle parts w', x, y are finite words, \
    as they are under 𝒫₀; Definition 3.2 for (u)(w')(v) asks for all five blocks at the times at \
    which the whole word is received, with the times of the whole words as printed \
    (FullChannel.IsAdmissibleFor₃), and admissibility of (x)(y) for (w₁)(w₂) is the finite one \
    for the part of γ on 𝓘(X^{≤ω}). The standing assumptions (P-channel, (γ, η)-correcting) are \
    not part of the definitions. Theorem 4.3 is stated for η ∈ {*, ≤ω, ≤−ω, ≤ζ} (p. 536). The \
    proofs follow the source's, as in channel-synchronization-le-omega, through a generic version \
    for contexts that contain the finite words and are closed under concatenation with finite \
    words (FullChannel.IsContextPair). (b) with delay n gives (a) with delay 2n (the source's \
    bound) for any channel whose part on 𝓘(X^{≤ω}) has 𝒫₁ and 𝒫₃, when [] ∉ K (K ⊆ X⁺ in the \
    source) and the messages are closed under prepending and appending finite messages; this \
    holds for η = ≤−ω and η = ≤ζ. (a) with n gives (b) with n when different messages have \
    disjoint output sets up to ∼ (as for (γ, η)-correcting codes) and the step of the proof that \
    regroups u (x y) v as (u)(x)(y v) is valid (FullChannel.RegroupsRight). That step is exact \
    when one side of the contexts is finite, which gives the full equivalence for η = ≤−ω \
    (exists_isUniformlySynchronousLeNegOmega_iff). For η = ≤ζ, with u left-infinite and v \
    right-infinite, the concatenation of p. 518 puts the origin at the start of the \
    right-infinite factor, so the regrouped words agree only up to a shift, by |y| on the output \
    side and by |w₂| on the input side, and Definition 3.2 compares the blocks at shifted times. \
    When the two shifts agree, stationarity repairs this: for stationary channels with 𝒫₀ whose \
    outputs on finite words have the length of the input, the step holds (regroupsRight_leZeta, \
    which applies to the noiseless channel) and the equivalence for ≤ζ follows \
    (exists_isUniformlySynchronousLeZeta_iff_of_length_eq). Not covered: (a) ⇒ (b) for η = ≤ζ \
    over general P-channels, where |y| ≠ |w₂| is possible and the source's argument does not \
    transfer as printed, even for stationary channels; no counterexample is known, so this is a \
    gap in transferring the proof, not a disproof. Theorem 4.4 and Definition 4.4 are stated only \
    for η ∈ {*, ≤ω} (pp. 538–539) and are channel-synchronization-decodability and \
    channel-synchronization-le-omega."
