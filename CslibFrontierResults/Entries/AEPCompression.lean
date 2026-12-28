/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Entropy.AEPCompression

/-!
# Collected results: data compression from the asymptotic equipartition property
-/

register_result "aep-compression" where
  title := "Data compression from the AEP: words of n independent letters have a one-to-one, \
    prefix-free binary code of expected length at most n (H + ε) for large n"
  topic := "probability"
  sources := [
    { paper := CoverThomas2006, theorem := "Theorem 3.2.1",
      locator := "§3.2, typical-set code p. 61, (3.17)–(3.23), pp. 61–62" }
  ]
  theorems := [
    Cslib.Probability.PMF.eventually_exists_injective_iid_expected_length_le
  ]
  corollaries := [
    Cslib.Probability.PMF.exists_injective_iid_expected_length_le
  ]
  review := .recorded
  scope := "Independent letters: X₁, …, Xₙ i.i.d. ∼ p on a finite alphabet 𝒳 are the PMF iid p n, \
    H(X) is entropy p in bits, and a code is a map enc from words of n letters to List \
    Bool, its expected length ∑ p(xⁿ) |enc xⁿ| as in \
    entropy_le_expected_length_of_isPrefixFree (Theorem 5.3.1). Theorem 3.2.1 (3.23) is \
    stated with E[(1/n) l(Xⁿ)] written as (1/n) ∑ p(xⁿ) l(xⁿ), and holds for every ε > 0 \
    for all large n. The code is the book's (p. 61): a flag bit (false for typical words, \
    true otherwise) followed by a fixed-width index, encodeMemFinset into the typical set \
    A_δ^(n) at the source's entropy rate, of ⌈log₂ |A_δ^(n)|⌉ ≤ n (H + δ) + 1 bits by \
    card_typicalSet_le, or encodeFintype into all words, of ⌈log₂ |𝒳|ⁿ⌉ ≤ n log₂ |𝒳| + 1 \
    bits. The corollary gives the bound (3.21), E l(Xⁿ) ≤ n (H + δ) + δ n log₂ |𝒳| + 2, \
    bounding each atypical codeword directly rather than through (3.19)–(3.20); it assumes \
    Pr(A_δ^(n)) ≥ 1 − δ, as (3.17) does, and eventually_lt_iid_typicalSet supplies this \
    for large n, as (3.13) does. Here δ is the book's typical-set parameter ε, and ε is \
    the final slack (the book's ε′): taking δ = ε / (2 (1 + log₂ |𝒳|)) and n ≥ 4 / ε makes \
    the book's ε′ = δ + δ log₂ |𝒳| + 2/n of (3.22) at most ε explicitly. The code is \
    one-to-one, as the theorem states. It is also prefix-free, which goes beyond Theorem \
    3.2.1; the book only remarks that the code is one-to-one and easily decodable, the \
    initial flag bit indicating the length of the codeword that follows. \
    entropy_le_expected_length_of_isPrefixFree applied to the block law, whose entropy is \
    n H, would show no prefix-free code beats n H; that combination is not stated here. \
    This is the AEP route of §3.2; the sharper prefix-free bound E l(Xⁿ) < n H + 1 for \
    full-support p would follow from huffman_expected_length_bounds (Theorems 5.4.1 and \
    5.8.1) applied to the block law, which is not stated here."
