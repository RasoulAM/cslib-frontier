/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.ChannelsAnySchemaCorrecting

/-!
# Collected results: channels on word schemata of all index sets, Proposition 4.1
-/

register_result "channel-all-schemata-proposition-4-1" where
  title := "Proposition 4.1 for η ∈ {ω, −ω, ζ} on channels over all word schemata"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Proposition 4.1: let γ be a P-channel and K ⊆ X⁺; if |K| > 1 and \
        K ∈ 𝒦^ω_γ ∪ 𝒦^{−ω}_γ then K ∈ 𝒦^*_γ; if |K| > 2 and K ∈ 𝒦^ζ_γ then \
        K ∈ 𝒦^ω_γ ∩ 𝒦^{−ω}_γ",
      locator := "Section 4, p. 533" }
  ]
  theorems := [
    Cslib.Language.FullChannel.IsOmegaCorrecting.isCorrecting,
    Cslib.Language.FullChannel.IsNegOmegaCorrecting.isCorrecting,
    Cslib.Language.FullChannel.IsZetaCorrecting.isOmegaCorrecting,
    Cslib.Language.FullChannel.IsZetaCorrecting.isNegOmegaCorrecting
  ]
  corollaries := [
    Cslib.Language.FullChannel.isCorrecting_mirror_iff,
    Cslib.Language.FullChannel.isOmegaCorrecting_mirror_iff,
    Cslib.Language.FullChannel.isZetaCorrecting_mirror_iff,
    Cslib.Language.FullChannel.isCorrecting_iff,
    Cslib.Language.FullChannel.isOmegaCorrecting_iff,
    Cslib.Language.FullChannel.isZetaCorrecting_iff,
    Cslib.Language.FullChannel.isNegOmegaCorrecting_noiseless_iff,
    Cslib.Language.FullChannel.isZetaCorrecting_noiseless_iff,
    Cslib.Language.FullChannel.isNegOmegaDetecting_noiseless_iff,
    Cslib.Language.FullChannel.isZetaDetecting_noiseless_iff,
    Cslib.Language.FullChannel.isContextIndependent_noiseless,
    Cslib.Language.FullChannel.hasContextIndependentOutputs_noiseless,
    Cslib.Language.Channel.IsOmegaCorrecting.isCorrecting_of_mem_outputs_append
  ]
  review := .recorded
  scope := "Also formalized: Definition 3.1 on all instances, the conditions 𝒫₀, 𝒫₂, 𝒫₃ \
    (pp. 522–523) and Definition 4.1 for η ∈ {*, ω, −ω, ζ} (p. 531; the printed list is \
    *, ω, −ω, ≤ω, ≤−ω, ≤ζ, and η = ζ is the evident extension the source uses in \
    Proposition 4.1 and Example 4.1(3)), using the word schemata, \
    instances and concatenation of pp. 516–519 and the η-messages of p. 525. Channel model \
    (modules ChannelsAnySchema and ChannelsAnySchemaCorrecting): \
    AnySchema α is a word schema with index set finite, ω, −ω = {…, −1, 0} or ζ (p. 517), \
    a left-infinite schema being stored as the ω-sequence k ↦ w(−k); an instance [w, n] is the \
    partial map on ℤ with [w, n](i + n) = w(i), and AnyInstance α is the set of these maps, so \
    all instances of λ coincide and a bi-infinite schema has the instances of its shifts \
    (equiv_of_toInst_eq: an instance determines its schema up to the equivalence ∼ of p. 517). \
    FullChannel α is a relation on AnyInstance α (Definition 3.1); toChannel and toZetaChannel \
    are its parts on 𝓘(X^{≤ω}) (the existing Channel) and on bi-infinite instances (the \
    existing ZetaChannel), and isCorrecting_iff, isOmegaCorrecting_iff, isZetaCorrecting_iff \
    show that under 𝒫₀ Definition 4.1 for η ∈ {*, ω, ζ} agrees with the existing notions. \
    Concatenation follows p. 518 (defined for u ∈ X^{≤−ω}, v ∈ X^{≤ω}), with λ neutral on both \
    sides, which the table on p. 516 leaves undefined for 𝔬 + (−ω), ω + 𝔬, 𝔬 + ζ and ζ + 𝔬; \
    the source's proof of the ζ statement applies 𝒫₂ with an empty right context to a \
    bi-infinite schema (ζ + 𝔬), and 'for all P-channels' below depends on this reading. \
    𝒫₀, 𝒫₂ and 𝒫₃ \
    are stated in unguarded (total-input) form, like those of Channel; 𝒫₂ uses the time of the \
    origin of uvw as printed. Duality (p. 519) is formalized as the dual channel γ.mirror, \
    which reads inputs and outputs backwards; K is (γ, −ω)-correcting iff its reversal is \
    (γ̃, ω)-correcting (isOmegaCorrecting_mirror_iff). Definition 4.1 takes one fixed schema \
    S(w) per message word; here every schema of a message word is a message and messages are \
    compared up to ∼, which agrees as output sets are closed under ∼. The predicates are stated \
    for any channel. Proposition 4.1 is proved for channels with 𝒫₀ and the consequence \
    'v' ∈ ⟨v⟩_γ implies uv'w ∈ ⟨uvw⟩_γ' of 𝒫₂ (so for all P-channels), the −ω statements by \
    duality as in the source; the source's proof of the ζ statement is followed. The ω case \
    reuses the existing proof on Channel, now stated from the consequence of 𝒫₂ it uses \
    (Channel.IsOmegaCorrecting.isCorrecting_of_mem_outputs_append). Sanity: for the noiseless \
    channel the detecting and correcting codes are exactly the codes, ω-, (−ω)- and ζ-codes, \
    and it is stationary and satisfies 𝒫₀, 𝒫₂ (isContextIndependent_noiseless) and 𝒫₃, so the \
    hypotheses of Proposition 4.1 hold together. \
    Not covered: Definition 3.2 (admissible factorizations) and condition 𝒫₁ for left-infinite \
    and bi-infinite schemata, hence Definition 3.3 (P-channels) on all schemata, and Theorem 4.1 \
    (SID channels are P-channels) beyond 𝓘(X^{≤ω}); the η ∈ {≤ω, ≤−ω, ≤ζ} cases of \
    Definition 4.1."
