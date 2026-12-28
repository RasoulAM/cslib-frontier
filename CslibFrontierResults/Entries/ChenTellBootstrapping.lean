/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTellBootstrapping

/-!
# Collected results: unweighted-threshold finite-group depth–wire bootstrapping
-/

register_result "chen-tell-bootstrapping" where
  title := "Unweighted-threshold geometric depth–wire bootstrapping for 1-bit finite-group word \
    languages and TC0Wires vs. NC¹ separation"
  topic := "circuit complexity"
  sources := [
    { paper := ChenTell2019,
      theorem := "Theorem 2, Corollary 3, and Section 2.1 finite-group specialization \
        (unweighted TC0Wires model)",
      locator := "ECCC TR18-199 (2018-11-24), Section 1.1.1, Theorem 2 & Corollary 3, p. 3; \
        Section 2.1, pp. 7–8" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.exists_depth_wire_tradeoff_groupWordLanguage,
    Cslib.Circuits.Boolean.exists_depth_wire_tradeoff_s5WordLanguage,
    Cslib.Circuits.Boolean.exists_depth_wire_tradeoff_s5WordLanguage_of_mem_TC0Wires,
    Cslib.Circuits.Boolean.TC0Wires_ssubset_NC_one_of_s5WordLanguage_wire_lower_bound
  ]
  corollaries := [
    Cslib.Circuits.Boolean.Threshold.exists_parity_depth_wire_tradeoff
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against ChenTell2019 \
    (ECCC TR18-199 dated 2018-11-24, SHA-256 98c6b40e94c0dc8c, section 1.1.1 Theorem 2 and \
    Corollary 3, printed p. 3 / PDF p. 5; section 2.1, printed pp. 7-8 / PDF pp. 9-10): verified \
    all 4 theorems, the parity corollary, and opened definitions (Threshold.signature, \
    Threshold.interpretation, TC0Wires, s5WordLanguage, groupWordLanguage); all 6 points match \
    within the transparently scoped unweighted-threshold and 1-bit finite-group specialization."
  scope := "Unconditional, nonuniform formalization in the library's unweighted-threshold \
    (Threshold.signature / TC0Wires, with totalFanIn measuring wire count and depth counting all \
    gates including negations) and 1-bit finite-group word language model (matching \
    allender-koucky-word-problem-amplification). Deliberate model boundary: circuits use \
    unweighted threshold gates plus negation rather than arbitrary-weight LTFs, and the \
    bootstrapping core treats 1-bit identity-product languages groupWordLanguage enc over finite \
    groups rather than multi-bit functional word problems over general finite monoids (Theorem 19, \
    Corollary 21 are out of scope). For \
    TC0Wires_ssubset_NC_one_of_s5WordLanguage_wire_lower_bound, an unweighted \
    Threshold.signature wire lower bound is a weaker hypothesis than a weighted-LTF \
    wire lower bound (via WeightedThreshold.ofThreshold), while the conclusion separates \
    unweighted TC0Wires ⊂ NC 1 rather than LTF-TC⁰ directly; for the upper-bound bootstrapping \
    theorems, the input hypothesis assumes unweighted Threshold.signature circuits and finite \
    groups. Specifically: any group G with an injective w-bit block encoding (w ≥ 1, forcing G \
    finite) whose 1-bit identity-product language groupWordLanguage enc has depth-d₀ circuits of \
    O(m^k) wires (k ≥ 2) admits, for every d ≥ 1, depth-(d*(d₀+2)+2) circuits with \
    O(d * n^(1 + 1/((k/(k-1))^d - 1))) wires (matching the exact unapproximated solution to \
    Chen–Tell's Section 2.1 tree recursion, sharper per level than e^(1/k)). Instantiating at \
    Equiv.Perm (Fin 5) with 15-bit encPermFive shows that if s5WordLanguage ∈ TC0Wires then \
    s5WordLanguage has depth-(a*d+a) unweighted threshold circuits of \
    O(d * n^(1 + 1/(β^d - 1))) wires (Theorem 2 in TC0Wires); contrapositively, wire lower bounds \
    > C * n^(1 + γ^(-D)) on s5WordLanguage for all γ > 1 at infinitely many depths D \
    (∃ᶠ D in atTop, matching Corollary 3's depth quantifier) separate TC0Wires ⊂ NC 1. \
    Instantiating at Multiplicative (ZMod 2) (k = 2) gives an unconditional \
    O(d * n^(1 + 1/(2^d - 1))) wire bound for parity in depth ≤ 6*d + 3. Out of scope: multi-bit \
    general finite monoids, arbitrary-weight LTFs, BFE, W5-STCONN, growing monoids / BIMM / MAJ \
    in ACC⁰ (Theorem 6), AND in CC⁰ (Theorem 7), fixed-(d₀, k) polynomial lower-bound form, and \
    quantified derandomization / extractors / balanced codes (Theorems 4, 8, 10)."
