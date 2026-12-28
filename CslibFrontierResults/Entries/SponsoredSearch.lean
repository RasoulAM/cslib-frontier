/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.GameTheory.Mechanism.SponsoredSearch.EnvyFree
import CslibFrontier.GameTheory.Mechanism.SponsoredSearch.GSP

register_result "lahaie-pennock-saberi-vohra-locally-envy-free-iff-optimal" where
  title := "Sponsored search assignments are optimal iff locally envy-free"
  topic := "algorithmic game theory"
  sources := [
    { paper := LahaiePennockSaberiVohra2007,
      theorem := "Theorem 28.1",
      locator := "§28.3.2, p. 706" }
  ]
  theorems := [
    Cslib.GameTheory.SponsoredSearch.isOptimal_iff_exists_isLocallyEnvyFree
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    LahaiePennockSaberiVohra2007 (NRTV 2007 Ch. 28, Sec. 28.3.2, Thm. 28.1, p. 706 and Eqs. \
    (28.9)-(28.10), p. 705): isOptimal_iff_exists_isLocallyEnvyFree faithfully formalizes Theorem \
    28.1, with the necessary dummy-slot boundary conditions (lastSlot_nonneg, unassigned_noEnvy) \
    cleanly stated and disclosed in scope. Pinned source: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "Static unit-weight position auction with bidder-independent click-through rates \
    μ : Fin k → ℝ (strictly decreasing and positive: StrictAnti μ and ∀ i, 0 < μ i), finite \
    bidder type ι, full assignments σ : Fin k ↪ ι (k slots filled by distinct bidders; requires \
    k ≤ Fintype.card ι for existence), and arbitrary real values v : ι → ℝ. Uses the standard \
    dummy-slot boundary convention in IsLocallyEnvyFree (unassigned bidders sit in a fictitious \
    slot k with CTR 0 and price 0), adding the boundary conditions lastSlot_nonneg and \
    unassigned_noEnvy absent from the literal matched-pair print of (28.9)–(28.10) on p. 705. \
    For nonnegative values, minEnvyFreePrice provides the pointwise least nonnegative locally \
    envy-free slot price vector (identified with Clarke-pivot VCG payments in \
    CslibFrontier.GameTheory.Mechanism.SponsoredSearch.VCG). LP integrality of (28.1)–(28.4) \
    is left open under #7789. Separable CTRs αᵢⱼ = μᵢ βⱼ and weighted ranking (Exercises \
    28.2–28.4) are outside this entry and proved in \
    CslibFrontier.GameTheory.Mechanism.SponsoredSearch.WeightedGSP (isSepOptimal_iff_isAssortative \
    for the analogue of this theorem's optimality criterion). No running-time claim is made."

register_result "lahaie-pennock-saberi-vohra-gsp-equilibrium" where
  title := "Existence of a locally envy-free full-information equilibrium of the GSP auction"
  topic := "algorithmic game theory"
  sources := [
    { paper := LahaiePennockSaberiVohra2007,
      theorem := "Theorem 28.2",
      locator := "§28.3.2, pp. 706–707" }
  ]
  theorems := [
    Cslib.GameTheory.SponsoredSearch.exists_isGSPEquilibrium_locallyEnvyFree
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    LahaiePennockSaberiVohra2007 (NRTV 2007 Ch. 28, Sec. 28.3.2, Thm. 28.2, pp. 706-707): \
    exists_isGSPEquilibrium_locallyEnvyFree faithfully formalizes Theorem 28.2 with tie-robust \
    relational GSP equilibrium, dummy-slot boundary conditions, and explicit repairs of the p. 706 \
    reversed inequality and p. 707 omitted deviation check, all cleanly disclosed in scope. Pinned \
    source: https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "Static unit-weight generalized second price (GSP) auction with bidder-independent \
    CTRs μ : Fin k → ℝ (strictly decreasing and positive), nonnegative bidder values v : ι → ℝ, \
    and at least k bidders (k ≤ Fintype.card ι), filling all k slots via full embeddings \
    σ : Fin k ↪ ι. Ties are modeled relationally by IsAssortative (no fixed tie-breaking ranking \
    function); IsGSPEquilibrium is a tie-robust Nash equilibrium requiring stability against \
    every nonnegative deviation z ≥ 0 under every consistent GSP outcome σ' of \
    Function.update b j z. \
    The constructed equilibrium (minEnvyFreeBid μ v σ, σ) yields an optimal assignment that is \
    locally envy-free under the auction's actual slot payments gspSlotPrice, which equal \
    minEnvyFreePrice (the dummy-slot convention as above). Replaces the reversed inequality \
    p*_{j-1}/μ_{j-1} ≥ p*_{j-1}/μ_j printed on p. 706 and supplies the unilateral deviation check \
    omitted on p. 707. Quality-weighted GSP under separable CTRs (Exercise 28.4) is outside this \
    entry and proved in CslibFrontier.GameTheory.Mechanism.SponsoredSearch.WeightedGSP \
    (isWeightedGSPEquilibrium_iff, weightedGspRevenue_minEnvyFreeBid_le). GFP (Exercise 28.5), \
    Bayesian remarks, and §28.4 online allocation are left open under #7789; no running-time \
    claim is made."
