/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.GameTheory.Strategic.PotentialCharacterization

/-!
# Collected results: potential game characterizations
-/

register_result "monderer-shapley-tie-free-fip-ordinal-potential" where
  title := "Every finite game with the finite improvement property and no unilateral cost ties \
    admits an ordinal potential"
  topic := "game theory"
  sources := [
    { paper := MondererShapley1996,
      theorem := "Corollary 2.6",
      locator := "Section 2, p. 130" }
  ]
  theorems := [
    Cslib.GameTheory.CostGame.exists_isOrdinalPotential_of_hasFIP
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    MondererShapley1996 (Games Econ. Behav. 14, 1996, Section 2, Corollary 2.6, p. 130): \
    exists_isOrdinalPotential_of_hasFIP faithfully formalizes the existence of an ordinal \
    potential for every finite tie-free game with the finite improvement property. Pinned source: \
    https://www.cs.tau.ac.il/~mansour/sem-game-02-03/monderer-potential-96.pdf (SHA-256 \
    92bd7d10cf6e3d21)."
  scope := "For any strategic game G : CostGame ι S with finitely many strategy profiles \
    (Finite (∀ i, S i)) satisfying G.HasFIP and strict unilateral sensitivity \
    (∀ i s a b, a ≠ b → G.cost i (update s i a) ≠ G.cost i (update s i b)), G admits an ordinal \
    potential Φ (CostGame.IsOrdinalPotential)."

register_result "monderer-shapley-exact-potential-cycle-characterization" where
  title := "Exact potential games are characterized by vanishing path integrals on closed, \
    simple closed, length-4 simple closed unilateral paths, and two-player 2x2 rectangles"
  topic := "game theory"
  sources := [
    { paper := MondererShapley1996,
      theorem := "Theorem 2.8 and Corollary 2.9",
      locator := "Section 2, pp. 130–131, and Appendix A, pp. 138–139" }
  ]
  theorems := [
    Cslib.GameTheory.CostGame.exists_isExactPotential_iff_closedPath,
    Cslib.GameTheory.CostGame.exists_isExactPotential_iff_simpleClosedPath,
    Cslib.GameTheory.CostGame.exists_isExactPotential_iff_simpleClosedPath_four,
    Cslib.GameTheory.CostGame.exists_isExactPotential_iff_fourCycleZero
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    MondererShapley1996 (Games Econ. Behav. 14, 1996, Section 2 Theorem 2.8 and Corollary 2.9 pp. \
    130-131, Appendix A pp. 138-139): all four theorems faithfully formalize the closed-path, \
    simple-closed-path, length-4 simple-closed-path, and 2x2 rectangle curl-zero characterizations \
    of exact potential games. Pinned source: \
    https://www.cs.tau.ac.il/~mansour/sem-game-02-03/monderer-potential-96.pdf (SHA-256 \
    92bd7d10cf6e3d21)."
  scope := "For any strategic game G : CostGame ι S in cost-minimization form over finitely many \
    players (Finite ι) and arbitrary strategy types S : ι → Type*, admitting an exact potential \
    (∃ Φ, G.IsExactPotential Φ) is equivalent to: (2) G.pathIntegral γ = 0 for every finite \
    closed unilateral deviation path γ; (3) G.pathIntegral γ = 0 for every finite simple closed \
    unilateral deviation path γ; (4) G.pathIntegral γ = 0 for every finite simple closed \
    unilateral deviation path γ of length 4; and (Corollary 2.9) G.FourCycleZero on all pairs \
    of distinct players i ≠ j and strategy rectangles."

register_result "monderer-shapley-mixed-extension-potential" where
  title := "A finite game is a weighted or exact potential game if and only if its mixed \
    extension is"
  topic := "game theory"
  sources := [
    { paper := MondererShapley1996,
      theorem := "Lemma 2.10",
      locator := "Section 2, pp. 131–132, equation (2.4)" }
  ]
  theorems := [
    Cslib.GameTheory.CostGame.exists_isWeightedPotential_mixedExtension_iff,
    Cslib.GameTheory.CostGame.exists_isExactPotential_mixedExtension_iff
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    MondererShapley1996 (Games Econ. Behav. 14, 1996, Section 2 Lemma 2.10 pp. 131-132, equation \
    (2.4), and w-potential definition equation (2.2) p. 127): both theorems faithfully formalize \
    the mixed-extension equivalence for weighted (with positive weights built into \
    IsWeightedPotential) and exact potential games. Pinned source: \
    https://www.cs.tau.ac.il/~mansour/sem-game-02-03/monderer-potential-96.pdf (SHA-256 \
    92bd7d10cf6e3d21)."
  scope := "For any finite strategic game G : CostGame ι S (Fintype ι, ∀ i, Fintype (S i)) and \
    weight vector w : ι → ℝ, G admits a w-potential Φ (CostGame.IsWeightedPotential, requiring \
    positive weights ∀ i, 0 < w i per [MondererShapley1996] equation (2.2), so both sides are \
    false unless ∀ i, 0 < w i) if and only if its mixed extension G.mixedExtension over product \
    simplices { q : S i → ℝ // IsMixedStrategy q } admits a w-potential, witnessed in the forward \
    direction by the multilinear extension mixedPotential Φ p = ∑ s, productWeight p s * Φ s."
