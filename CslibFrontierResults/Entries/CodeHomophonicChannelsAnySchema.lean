/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.HomophonicChannelsAnySchema

/-!
# Collected results: homophonic channels on word schemata of all index sets
-/

register_result "homophonic-channel-neg-omega-zeta" where
  title := "The channel γ_{g,f} on word schemata of all index sets: f is uniquely η-decodable \
    iff some g(X) is (γ_{g,f}, η)-correcting, for η ∈ {−ω, ζ}"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Definitions 5.1 and 5.2 on all word schemata; Proposition 5.1 (P0, P3 and \
        stationarity) on all word schemata; Definition 5.3 and Theorem 5.2 for η ∈ {−ω, ζ}",
      locator := "Section 5, pp. 541–544" }
  ]
  theorems := [
    Cslib.Language.Homophonic.isNegOmegaUniquelyDecodable_iff_exists_isNegOmegaCorrecting,
    Cslib.Language.Homophonic.IsNegOmegaUniquelyDecodable.isNegOmegaCorrecting_generated,
    Cslib.Language.Homophonic.isZetaUniquelyDecodable_iff_exists_isZetaCorrecting,
    Cslib.Language.Homophonic.IsZetaUniquelyDecodable.isZetaCorrecting_generated,
    Cslib.Language.FullChannel.isStationary_generated,
    Cslib.Language.FullChannel.preservesFiniteness_generated,
    Cslib.Language.FullChannel.emptyToEmpty_generated
  ]
  corollaries := [
    Cslib.Language.Homophonic.isZetaUniquelyDecodable_of_isZetaCorrecting,
    Cslib.Language.Homophonic.isNegOmegaUniquelyDecodable_iff,
    Cslib.Language.Homophonic.isZetaUniquelyDecodable_singleton_iff,
    Cslib.Language.FullChannel.isNegOmegaCorrecting_generated_iff,
    Cslib.Language.FullChannel.outputs_toChannel_generated,
    Cslib.Language.FullChannel.mem_outputs_generated,
    Cslib.Language.AnySchema.isEncoding_neg_iff,
    Cslib.Language.AnySchema.IsEncoding.bi_of_equiv
  ]
  review := .recorded
  scope := "In the channel model FullChannel of the entry channel-all-schemata-proposition-4-1 \
    (word schemata of every index set; Y is inhabited), defines f-encodings of all word schemata \
    (Definition 5.1, the relation f ⊆ X × Y* given as a map into languages): a left-infinite \
    schema is encoded by left-infinite concatenations ending at position 0, a bi-infinite schema \
    by the bi-infinite concatenations [φ], up to shift (faithful for non-erasing f and g: for \
    erasing ones the source's [φ] of a bi-infinite schema may be finite or one-sided, which the \
    definition does not model; the Theorem 5.2 headlines assume f non-erasing and get g \
    non-erasing from g ⊆ f or the η-code property, and the bridge corollaries stated for arbitrary \
    g, f do not depend on that case within Definition 5.2, f ⊆ X × Y⁺). Defines the channel \
    γ_{g,f} on all word schemata (Definition 5.2, g any map X → Y*, inputs and outputs taken at \
    any time) and unique η-decodability for η = −ω and η = ζ (Definition 5.3; for η = ζ the \
    decoded schema is unique up to shift, and for a map f it is IsUniquelyZetaDecodable). \
    Proposition 5.1 on all word schemata: γ_{g,f} is stationary and satisfies P3 (no hypotheses) \
    and P0 (g and f non-erasing). P1 and P2 are proved only on finite and right-infinite word \
    schemata, in the entry homophonic-channel-correcting, which is the restriction of γ_{g,f} \
    described by outputs_toChannel_generated; FullChannel has no form of P1, P2 for −ω and ζ. \
    Theorem 5.2 for η = −ω and η = ζ: for f non-erasing with nonempty images, f is uniquely \
    η-decodable iff g(X) is (γ_{g,f}, η)-correcting for some injective g; the second statement \
    (every g ⊆ f works) is proved too. The source asks for a bijection g onto an η-code; here \
    injectivity is proved and the η-code property is part of η-correcting. The case −ω is reduced \
    to the case ω of homophonic-channel-correcting by reversal; the case ζ is proved directly. \
    Both proofs are original adaptations of the source's proof. Definition 4.1 (p. 531) is stated \
    for P-channels; (γ_{g,f}, ζ)-correcting follows Theorem 5.2 as printed, for a channel that \
    need not be a P-channel (p. 542). Not formalized: the bounded index sets of Definition 5.3."
