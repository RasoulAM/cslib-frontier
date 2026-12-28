/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.PACLearning.NoFreeLunch
import CslibFrontier.MachineLearning.PACLearning.PseudoDimension

/-!
# Collected results: No-Free-Lunch theorem and Pollard's pseudo-dimension subgraph identity
-/

register_result "shalev-shwartz-ben-david-no-free-lunch" where
  title := "No-Free-Lunch theorem for deterministic binary classification"
  topic := "statistical learning"
  sources := [
    { paper := ShalevShwartzBenDavid2014,
      theorem := "Theorem 5.1",
      locator := "§5.1, p. 61" }
  ]
  theorems := [
    Cslib.MachineLearning.PACLearning.no_free_lunch
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    ShalevShwartzBenDavid2014 (Section 5.1, Theorem 5.1, p. 61): no_free_lunch matches the \
    No-Free-Lunch theorem for arbitrary deterministic binary learners on nonempty domains with \
    measurable singletons and 2 * m <= ENat.card alpha, constructing realizable (f, D) with \
    D^m{error >= 1/8} >= 1/7. Pinned source: Shalev-Shwartz & Ben-David (2014), author PDF \
    https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-\
    theory-algorithms.pdf \
    (449 pp., SHA-256 5ad0c69c922e47e4)."
  scope := "Arbitrary nonempty domain α (finite or infinite) with measurable singletons, sample \
    size m : ℕ satisfying (2 * m : ℕ∞) ≤ ENat.card α, and any deterministic binary learning \
    rule A : LabeledSample α Bool m → α → Bool (with no measurability requirement on A or f). \
    Constructs a labeling f : α → Bool and a realizable probability measure D on α × Bool \
    (error D f = 0, uniform on the graph of f over a finite subset of cardinality ≥ 2 * m) under \
    which D^m {S | 1 / 8 ≤ error D (A S)} ≥ 1 / 7."

register_result "shalev-shwartz-ben-david-shattered-no-free-lunch" where
  title := "Shattered-set No-Free-Lunch lower bound for deterministic binary learners"
  topic := "statistical learning"
  sources := [
    { paper := ShalevShwartzBenDavid2014,
      theorem := "Corollary 6.4",
      locator := "§6.2, p. 69" }
  ]
  theorems := [
    Cslib.MachineLearning.PACLearning.exists_realizable_prob_error_ge_eighth_ge_seventh,
    Cslib.MachineLearning.PACLearning.exists_realizable_uniformOfFinset_prob_error_ge
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    ShalevShwartzBenDavid2014 (Section 6.2, Corollary 6.4, p. 69): matches Corollary 6.4 on any \
    shattered nonempty finite set W with 2 * m <= W.card, proving both the exact (1/8, 1/7) bound \
    and the sharpened (1/4, 1/2) bound under the explicit uniform graph distribution on W. Pinned \
    source: Shalev-Shwartz & Ben-David (2014), author PDF \
    https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-\
    theory-algorithms.pdf \
    (449 pp., SHA-256 5ad0c69c922e47e4)."
  scope := "Arbitrary domain α with measurable singletons, binary concept class C shattering a \
    nonempty finite set W : Finset α with 2 * m ≤ W.card, and any deterministic learner \
    A : LabeledSample α Bool m → α → Bool. Selects c ∈ C whose uniform graph distribution \
    D = ((PMF.uniformOfFinset W hW_ne).map (fun x => (x, c x))).toMeasure satisfies error D c = 0 \
    and IsRealizableBy D C, and triggers error D (A S) ≥ 1 / 4 with D^m-probability ≥ 1 / 2 \
    (sharpening and directly implying the textbook (1 / 8, 1 / 7) constants)."

register_result "anthony-bartlett-pseudo-dimension-subgraph" where
  title := "Subgraph VC-dimension and open-orthant characterizations of Pollard's pseudo-dimension"
  topic := "statistical learning"
  sources := [
    { paper := AnthonyBartlett1999,
      theorem := "Definitions 11.1–11.2 (subgraph and orthant characterizations)",
      locator := "§11.2, pp. 152–153" }
  ]
  theorems := [
    Cslib.MachineLearning.PACLearning.pseudoDim_eq_evcDim_subgraphClass,
    Cslib.MachineLearning.PACLearning.exists_pseudoShatters_iff_strict
  ]
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified): \
    AnthonyBartlett1999 (Cambridge University Press 1999, Section 11.2, pp. 152-153) is paywalled \
    and could not be retrieved for direct verification; Lean statements in PseudoDimension.lean \
    were inspected and show no internal defects."
  scope := "Arbitrary domain α and real-valued hypothesis class H : Set (α → ℝ), with both \
    pseudoDim H and evcDim (subgraphClass H) valued in ℕ∞ and subgraphClass H using weak \
    threshold indicators (a, t) ↦ decide (t ≤ h a) (indicator of the region below or on the \
    graph of h). Establishes pseudoDim H = evcDim (subgraphClass H) and exact equivalence \
    between weak and strict bilateral (open-orthant) pseudo-shattering on every tuple x."
