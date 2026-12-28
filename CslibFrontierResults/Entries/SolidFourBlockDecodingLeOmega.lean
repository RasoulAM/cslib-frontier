/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.SolidFourBlocksDecoding

/-!
# Collected results: decoding four-block codes over the deletion channel, η = ≤ω
-/

register_result "four-block-codes-deletion-decodable-le-omega" where
  title := "Four-block codes with words of length ≤ l are (δ(1, l), ≤ω)-correcting and right \
    (δ(1, l), ≤ω)-decodable"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 12.1 (decodability part, η = ≤ω) and Example 12.1; Definitions 4.1(b) \
        and 4.4",
      locator := "Section 12, pp. 597–598; Section 4, pp. 531 and 538; Section 2, pp. 516 and 519" }
  ]
  theorems := [
    Cslib.Language.Channel.isCorrectingLeOmega_and_isRightDecodableLeOmega_deletion_fourBlockCode,
    Cslib.Language.Channel.isCorrectingLeOmega_and_isRightDecodableLeOmega_deletion_linear
  ]
  corollaries := [
    Cslib.Language.Channel.isCorrectingLeOmega_and_isRightDecodableLeOmega_deletion_example
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-23419 at commit \
    7278a73d2b against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8; scan SHA-256 \
    10c9ada5…a83bab), printed pp. 516, 519, 531, 538 and 597–598 from rendered page images: PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/23419#issuecomment-8127870207); \
    re-check by claude-source-23419-r2 of the text-only fixes at commit 7b5d36820a (the merged \
    head of #23419): PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/23419#issuecomment-8130123991)."
  scope := "The η = ≤ω counterpart of four-block-codes-deletion-decodable (η = *), on the \
    η = ≤ω notions of channel-synchronization-le-omega and channel-decodability-example43: for \
    distinct letters `a`, `b`, `K ⊆ {a^f(r) b^r₂ a^r₁ b^g(r) | r₁, r₂ ≥ 2}` and any `l` bounding \
    the lengths of the words of `K`, `K` is (δ(1, l), ≤ω)-correcting (Definition 4.1(b), \
    presupposed by Definition 4.4) and right (δ(1, l), ≤ω)-decodable with every positive delay, \
    under the same sufficient conditions on `f` and `g` as the η = * entry (the linear \
    `f = x r₁ + y r₂` with `x, y ≥ 1`, `x ≠ y`, and Example 12.1 are instances; solidity is not \
    used). Theorem 12.1 does not name η, and Definition 4.4 allows η ∈ {*, ≤ω}. The source \
    attributes the theorem to its reference [57], which was not consulted; the proof is \
    original: on a right-infinite message, δ(1, l) deletes from the first codeword and, with \
    shifted positions, from the rest; the image of each codeword is a four-run word followed by \
    the letter `a`, so the received ω-word determines the codewords one by one. The ω-code part \
    of (δ(1, l), ≤ω)-correction follows from the same argument with no deletions. Not \
    formalized: left decodability and the decoding algorithm."
