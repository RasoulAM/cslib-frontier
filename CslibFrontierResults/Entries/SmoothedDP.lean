/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.SmoothedDP

/-!
# Collected results: Approximate differential privacy as smoothed differential privacy
-/

register_result "vadhan2016-smoothed-dp" where
  title := "Approximate differential privacy as smoothed differential privacy"
  topic := "differential privacy"
  sources := [
    { paper := Vadhan2016,
      theorem := "Section 1.6 remark and Lemma 1.5 (approximate DP as smoothed DP)",
      locator := "August 9, 2016 tutorial manuscript, §1.6, printed pp. 9–10 (PDF pp. 10–11)" }
  ]
  theorems := [
    Cslib.Privacy.hockeyStick_le_iff_exists_smoothed_oneSided,
    Cslib.Privacy.DifferentiallyPrivate.iff_exists_smoothed_oneSided
  ]
  corollaries := [
    Cslib.Privacy.hockeyStick_le_iff_exists_smoothed,
    Cslib.Privacy.DifferentiallyPrivate.iff_exists_smoothed,
    Cslib.Privacy.hockeyStick_le_iff_exists_mixture,
    Cslib.Privacy.DifferentiallyPrivate.iff_exists_mixture,
    Cslib.Privacy.hockeyStick_le_iff_exists_closeTo,
    Cslib.Privacy.DifferentiallyPrivate.exists_closeTo,
    Cslib.Privacy.closeTo_iff_exists_mixture,
    Cslib.Privacy.DifferentiallyPrivate.zero_iff_closeTo
  ]
  scope := "Discrete distributions P, Q : PMF α and discrete mechanisms M : D → PMF R over \
    arbitrary (D, Adj) using Cslib.Probability.PMF.hockeyStick, \
    Cslib.Probability.PMF.conditionalSnd, and Cslib.Probability.CloseTo. Primary theorems \
    hockeyStick_le_iff_exists_smoothed_oneSided and \
    DifferentiallyPrivate.iff_exists_smoothed_oneSided formalize the one-directional notion of \
    (ε, δ)-indistinguishability and Lemma 1.5 displayed on printed pp. 9–10 of Vadhan2016 (with \
    0 ≤ ε, δ < 1, and no symmetry requirement on Adj), while \
    DifferentiallyPrivate.zero_iff_closeTo matches the ε = 0 statistical-distance remark on p. 9. \
    In discrete PMF semantics, conditioning \
    events E, E' are modeled as randomized Boolean couplings J₁, J₂ : PMF (Bool × α) with second \
    marginals P, Q and Pr[fst = true] ≥ 1 - δ, since deterministic subsets S ⊆ α cannot split \
    discrete atoms (for example (3/4, 1/4) vs (1/4, 3/4) at ε = 0, δ = 1/2), and δ < 1 ensures \
    Pr[fst = true] > 0 so conditionalSnd J true is genuine conditioning rather than the null-event \
    fallback (and excludes disjoint point masses at δ = 1). Companion corollaries not stated in \
    Vadhan2016 §1.6 establish the symmetric two-directional smoothed-DP variant \
    (hockeyStick_le_iff_exists_smoothed, DifferentiallyPrivate.iff_exists_smoothed, requiring \
    symmetric Adj and supplying one coupling pair for both directions simultaneously), the exact \
    (1 - δ)-mixture decomposition for 0 ≤ ε and δ ≤ 1 (with ε = 0 common-component specialization \
    closeTo_iff_exists_mixture, also not stated on p. 9), and the exact asymmetric single \
    δ-TV-close intermediate-distribution characterization hockeyStick_le_iff_exists_closeTo (with \
    sharp reverse slack exp ε * δ and mechanism-level symmetric forward corollary \
    DifferentiallyPrivate.exists_closeTo, a two-sided ratio variant of DworkRoth2014's \
    single-distribution form)."
  review := .agentReviewed
  reviewNote := "Independent non-author agent check by audit-smoothed-dp-20937-r3 at \
    3dfbbf712207766fd8bb27c98618946d52e31614 against Vadhan2016 (August 9, 2016 tutorial \
    manuscript, SHA-256 f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692), \
    §1.6 printed pp. 9–10 (PDF pp. 10–11); \
    https://github.com/cslib-community/cslib-frontier/pull/20937 (not human review)."
