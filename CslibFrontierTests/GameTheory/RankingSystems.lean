/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.GameTheory.Reputation.RankingSystems
import CslibFrontier.GameTheory.Reputation.SequentialPeerPrediction
import CslibFrontier.GameTheory.Reputation.WhitewashingWelfare
import CslibFrontier.MachineLearning.ReinforcementLearning.ValueIteration

/-!
# Boundary and counterexample tests for reputation, whitewashing, and sequential peer prediction

* Substochastic PageRank single-entry unsaturated increase vs. row-sum-1 saturation boundary.
* Whitewashing Pay-Your-Dues welfare optimality (`altNorm` vs. `pyd`), stationary newcomer share,
  discount-factor boundaries (`δ = 0`, `δ = -1`, `δ = 4 / 7` vs. `1 / 2`), ordinary-`import`
  unfolding of `WhitewashingWelfare` MDPs/`mdpContPayoff`/policies, `excludePostInitialMDP`
  field/payoff checks, `persGrimMDP` full `N`-partner optimality vs. non-focal defection failure,
  `IsPostMatchOptimalPolicy` vs. `IsOptimalPolicy` off-path witnesses (`pydDynamicMDP` at `q = 0`
  and standing-preserving vs. image-scoring `repGrimMDP`), and slack vs. binding
  `socialWelfare_eq_bound_iff` witnesses.
* Sequential peer prediction: static misreport gain vs. history-conditioned restoration on `Fin 3`,
  all-rater budget-balanced batched full-history witness on `Fin 5`, finite full-history
  obstruction, and `hobi`-violation misreport witness on `Fin 4`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.RankingSystems

open Cslib.GameTheory Cslib.GameTheory.Reputation Cslib.MachineLearning.ReinforcementLearning

private noncomputable def halfEdge : TrustGraph (Fin 2) where
  weight i j := if i = 0 ∧ j = 1 then 1 / 2 else 0
  weight_nonneg _ _ := by split_ifs <;> norm_num
  weight_diag i := by fin_cases i <;> simp

/-- A client of the single-entry step with a strict entry increase on an unsaturated row. -/
example {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    (TrustGraph.empty (Fin 2)).weight 0 1 < halfEdge.weight 0 1 ∧
      substochPageRank ε (TrustGraph.empty (Fin 2)) 0 =
        substochPageRank ε (TrustGraph.empty (Fin 2)) 1 ∧
      substochPageRank ε halfEdge 0 ≤ substochPageRank ε halfEdge 1 := by
  have hG : (TrustGraph.empty (Fin 2)).IsSubstochastic := fun u => by simp [TrustGraph.empty]
  have hG' : halfEdge.IsSubstochastic := fun u => by
    fin_cases u <;> norm_num [halfEdge, Fin.sum_univ_two]
  have hlt : (TrustGraph.empty (Fin 2)).weight 0 1 < halfEdge.weight 0 1 := by
    norm_num [TrustGraph.empty, halfEdge]
  have htie : substochPageRank ε (TrustGraph.empty (Fin 2)) 0 =
      substochPageRank ε (TrustGraph.empty (Fin 2)) 1 := by
    rw [substochPageRank_fixedPoint hε₀ hε₁ hG, substochPageRank_fixedPoint hε₀ hε₁ hG 1]
    simp [TrustGraph.empty]
  have hother : ∀ x y, (x, y) ≠ (0, 1) →
      halfEdge.weight x y = (TrustGraph.empty (Fin 2)).weight x y := by
    intro x y hxy
    simp_all [halfEdge, TrustGraph.empty]
  exact ⟨hlt, htie,
    (substochPageRank_rank_le_of_single_entry_le hε₀ hε₁ hG hG' hlt.le hother 0).2 htie.le⟩

/-- Boundary of the single-entry step: a row already summing to `1` cannot strictly increase. -/
example {V : Type} [Fintype V] [DecidableEq V] {G G' : TrustGraph V} {u v : V}
    (hrow : ∑ w, G.weight u w = 1) (hG' : G'.IsSubstochastic)
    (hother : ∀ x y, (x, y) ≠ (u, v) → G'.weight x y = G.weight x y) :
    G'.weight u v ≤ G.weight u v := by
  have h := hG' u
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at h hrow
  have : ∑ x ∈ Finset.univ.erase v, G'.weight u x = ∑ x ∈ Finset.univ.erase v, G.weight u x :=
    Finset.sum_congr rfl fun x hx => hother u x fun e =>
      (Finset.mem_erase.1 hx).1 (Prod.mk.inj e).2
  linarith

/-! ### Whitewashing welfare optimality and discount-factor boundaries -/

theorem test_pyd_welfare_optimality_witnesses :
    let r : ℝ := 1 / ((4 / 5 : ℝ) * (2 - 1 / 4))
    have hr₀ : 0 ≤ r := by norm_num [r]
    have hr₁ : r ≤ 1 := by norm_num [r]
    (AnonymousNewcomerNorm.partialPYD hr₀ hr₁).IsWhitewashIC (1 / 4) (4 / 5) ∧
    (AnonymousNewcomerNorm.partialPYD hr₀ hr₁).socialWelfare (1 / 4) = 97 / 56 ∧
    PureAnonymousNewcomerNorm.pyd.toNorm.IsWhitewashIC (1 / 4) (4 / 5) ∧
    PureAnonymousNewcomerNorm.pyd.toNorm.socialWelfare (1 / 4) = 13 / 8 ∧
    (PureAnonymousNewcomerNorm.mk .cooperate .defect .cooperate .defect).toNorm.socialWelfare
      (1 / 4) < PureAnonymousNewcomerNorm.pyd.toNorm.socialWelfare (1 / 4) := by
  intro r hr₀ hr₁
  have hpart := AnonymousNewcomerNorm.partialPYD_attains_welfare_bound (q := 1 / 4) (δ := 4 / 5)
    (by norm_num) (by norm_num) (by norm_num)
  have hpydIC : PureAnonymousNewcomerNorm.pyd.toNorm.IsWhitewashIC (1 / 4) (4 / 5) := by
    simp only [AnonymousNewcomerNorm.IsWhitewashIC, PureAnonymousNewcomerNorm.toNorm,
      PureAnonymousNewcomerNorm.pyd, AnonymousNewcomerNorm.vetStagePayoff,
      AnonymousNewcomerNorm.newStagePayoff, AnonymousNewcomerNorm.vetPayoffNV,
      AnonymousNewcomerNorm.newPayoffNV, pdWelfare, pdPayoff]
    norm_num
  have hpydW : PureAnonymousNewcomerNorm.pyd.toNorm.socialWelfare (1 / 4) = 13 / 8 := by
    simp only [AnonymousNewcomerNorm.socialWelfare, AnonymousNewcomerNorm.welfareNV,
      PureAnonymousNewcomerNorm.toNorm, PureAnonymousNewcomerNorm.pyd, pdWelfare, pdPayoff]
    norm_num
  let altNorm : PureAnonymousNewcomerNorm := ⟨.cooperate, .defect, .cooperate, .defect⟩
  have haltIC : altNorm.toNorm.IsWhitewashIC (1 / 4) (4 / 5) := by
    simp only [AnonymousNewcomerNorm.IsWhitewashIC, PureAnonymousNewcomerNorm.toNorm, altNorm,
      AnonymousNewcomerNorm.vetStagePayoff, AnonymousNewcomerNorm.newStagePayoff,
      AnonymousNewcomerNorm.vetPayoffNV, AnonymousNewcomerNorm.newPayoffNV, pdWelfare, pdPayoff]
    norm_num
  have halt_bound :=
    altNorm.socialWelfare_le_pyd_and_eq_iff (q := 1 / 4) (δ := 4 / 5)
      (by norm_num) (by norm_num) (by norm_num) haltIC
  refine ⟨hpart.1, ?_, hpydIC, hpydW, ?_⟩
  · linarith [hpart.2]
  · have hpyd_eq : PureAnonymousNewcomerNorm.pyd.toNorm.socialWelfare (1 / 4) =
        pydSocialWelfare (1 / 4) 0 := by
      rw [hpydW]; norm_num [pydSocialWelfare]
    rw [hpyd_eq]
    exact lt_of_le_of_ne halt_bound.1 (mt halt_bound.2.mp fun h => by
      have hnn := congrArg PureAnonymousNewcomerNorm.actNN h
      simp [altNorm, PureAnonymousNewcomerNorm.pyd] at hnn)

theorem test_stationaryNewcomerShare_and_mdp_bridge :
    stationaryNewcomerShare (1 / 5) (1 / 2) = 1 / 2 ∧
    (pydDynamicMDP (q := 1 / 4) (ε := 0) (by norm_num) (by norm_num) le_rfl
        zero_le_one).IsOptimalPolicy (4 / 5) (stationaryPolicy pydDynamicAct) ∧
    (1 - (4 / 5 : ℝ)) / (4 / 5) ≤
      pydVetValue (4 / 5) (1 / 4) 0 - pydNewValue (4 / 5) (1 / 4) 0 := by
  have hbal :
      (1 / 2 : ℝ) = 1 / 5 + (1 - 1 / 5) * ((1 / 2) * (1 / 2) + (1 - 1 / 2) ^ 2 * (1 / 2)) := by
    norm_num
  have hq : stationaryNewcomerShare (1 / 5) (1 / 2) = 1 / 2 :=
    (eq_stationaryNewcomerShare_of_balance (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hbal).symm
  have hbridge := isOptimalPolicy_pydDynamic_zero_iff_isWhitewashIC (δ := 4 / 5) (q := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hic : AnonymousNewcomerNorm.purePYD.IsWhitewashIC (1 / 4) (4 / 5) :=
    AnonymousNewcomerNorm.purePYD_isWhitewashIC_iff.2 ⟨by norm_num, by norm_num⟩
  have hgap : (1 - (4 / 5 : ℝ)) / (4 / 5) ≤
      pydVetValue (4 / 5) (1 / 4) 0 - pydNewValue (4 / 5) (1 / 4) 0 := by
    rw [pydVetValue_sub_pydNewValue]; norm_num
  exact ⟨hq, hbridge.2 ⟨hgap, hic⟩, hgap⟩

theorem test_isWhitewashIC_discount_boundaries :
    let revNorm : PureAnonymousNewcomerNorm := ⟨.cooperate, .cooperate, .defect, .cooperate⟩
    (∀ q : ℝ, ¬ AnonymousNewcomerNorm.purePYD.IsWhitewashIC q 0) ∧
    (∀ q : ℝ, ¬ AnonymousNewcomerNorm.purePYD.IsWhitewashIC q (-1)) ∧
    1 ≤ (-1 : ℝ) * (revNorm.toNorm.vetStagePayoff (1 / 4) -
      revNorm.toNorm.newStagePayoff (1 / 4)) ∧
    ¬ revNorm.toNorm.IsWhitewashIC (1 / 4) (-1) ∧
    AnonymousNewcomerNorm.purePYD.IsWhitewashIC (1 / 4) (4 / 7) ∧
    ¬ AnonymousNewcomerNorm.purePYD.IsWhitewashIC (1 / 4) (1 / 2) := by
  intro revNorm
  refine ⟨fun q h => by norm_num [AnonymousNewcomerNorm.IsWhitewashIC] at h,
    fun q h => by norm_num [AnonymousNewcomerNorm.IsWhitewashIC] at h,
    by
      simp only [revNorm, PureAnonymousNewcomerNorm.toNorm,
        AnonymousNewcomerNorm.vetStagePayoff, AnonymousNewcomerNorm.newStagePayoff,
        AnonymousNewcomerNorm.vetPayoffNV, AnonymousNewcomerNorm.newPayoffNV,
        pdWelfare, pdPayoff]
      norm_num,
    fun h => by norm_num [AnonymousNewcomerNorm.IsWhitewashIC] at h,
    AnonymousNewcomerNorm.purePYD_isWhitewashIC_iff.2 ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [AnonymousNewcomerNorm.purePYD_isWhitewashIC_iff]
  norm_num

/-! ### Ordinary-`import` unfolding checks for MDPs, exclusion payoff, and bound equality -/

example :
    grimKState 2 [⟨.defect, .cooperate⟩] = 2 ∧
    grimK 2 [⟨.defect, .cooperate⟩] = .defect ∧
    stationaryPolicy excludePostInitialAct [] true true = ⟨.cooperate, false⟩ ∧
    repGrimMDP.stagePayoff true true .cooperate = 1 ∧
    (persGrimMDP (N := 2) (by decide)).partnerDist 0 = 1 / 2 ∧
    (persGrimMDP (N := 2) (by decide)).stagePayoff (fun _ => true) 1 .defect = 2 ∧
    (persGrimMDP (N := 2) (by decide)).nextDist (fun _ => true) 1 .defect
      (Function.update (fun _ => true) 1 false) = 1 ∧
    (entryFeeMDP 1).stagePayoff .entering true ⟨.cooperate, false⟩ = 0 ∧
    entryFeeAct (1 / 2) 4 .bad = (fun _ => ⟨.defect, false⟩) ∧
    excludePostInitialMDP.stagePayoff false true ⟨.defect, false⟩ = 0 ∧
    excludePostInitialMDP.nextDist true true ⟨.defect, true⟩ false = 1 ∧
    excludePostInitialMDP.mdpContPayoff (2 / 3) (stationaryPolicy excludePostInitialAct) [] true =
      discountedPayoff (2 / 3) (fun t =>
        excludePostInitialMDP.expectedStagePayoff
          (stationaryPolicy excludePostInitialAct) t [] true) ∧
    (pydDynamicMDP (q := 0) (ε := 0) le_rfl zero_le_one le_rfl zero_le_one).expectedStagePayoff
      (stationaryPolicy pydDynamicAct) 0 [] .newcomer = -1 ∧
    pydVetValue (4 / 5) (1 / 4) 0 - pydNewValue (4 / 5) (1 / 4) 0 = 7 / 20 := by
  refine ⟨by decide, by decide, rfl, rfl, by norm_num [persGrimMDP],
    by simp [persGrimMDP, pdPayoff], by simp [persGrimMDP],
    by simp [entryFeeMDP, pdPayoff], ?_, by simp [excludePostInitialMDP, pdPayoff],
    by simp [excludePostInitialMDP], rfl, ?_, by norm_num [pydVetValue, pydNewValue]⟩
  · funext p
    norm_num [entryFeeAct]
  · simp [pydDynamicMDP, StationaryMDP.expectedStagePayoff, stationaryPolicy, pydDynamicAct,
      pydAction, sum_reputationStanding]

/-- Boundary witnesses for `pydContValue`, `pydAction`, and `pyd_strict_incentive_of_gt_half`:
at `δ = 3 / 4`, a `badVeteran` defects against a `goodVeteran` and whitewashes at end-of-round for
continuation value `3 / 8` (matching `δ * pydNewValue δ 0 0`), making non-whitewashed defection by
a `goodVeteran` yield `25 / 32`, whitewashed defection yield `7 / 8`, and honest cooperation yield
`1`, with `25 / 32 < 7 / 8 < 1`; at `δ = 1 / 4`, staying `.badVeteran` gives `0`. -/
example :
    let devFalse : ℝ :=
      (1 - (3 / 4 : ℝ)) * pdPayoff .defect (pydAction .goodVeteran .goodVeteran) +
        (3 / 4) * pydContValue (3 / 4)
          (pydNextStanding .goodVeteran .goodVeteran .defect false)
    let devTrue : ℝ :=
      (1 - (3 / 4 : ℝ)) * pdPayoff .defect (pydAction .goodVeteran .goodVeteran) +
        (3 / 4) * pydContValue (3 / 4)
          (pydNextStanding .goodVeteran .goodVeteran .defect true)
    let coop : ℝ :=
      (1 - (3 / 4 : ℝ)) * pdPayoff .cooperate (pydAction .goodVeteran .goodVeteran) +
        (3 / 4) * pydContValue (3 / 4)
          (pydNextStanding .goodVeteran .goodVeteran .cooperate false)
    pydAction .badVeteran .goodVeteran = .defect ∧
    pydContValue (3 / 4) .badVeteran = 3 / 8 ∧
    pydContValue (3 / 4) .badVeteran = (3 / 4 : ℝ) * pydNewValue (3 / 4) 0 0 ∧
    pydContValue (1 / 4) .badVeteran = 0 ∧
    devFalse = 25 / 32 ∧
    devTrue = 7 / 8 ∧
    coop = 1 ∧
    devFalse < devTrue ∧
    devTrue < coop := by
  intro devFalse devTrue coop
  have hfalse : devFalse = 25 / 32 := by
    norm_num [devFalse, pydAction, pydNextStanding, pydContValue, pdPayoff]
  have htrue : devTrue = 7 / 8 := by
    norm_num [devTrue, pydAction, pydNextStanding, pydContValue, pdPayoff]
  have hcoop : coop = 1 := by
    norm_num [coop, pydAction, pydNextStanding, pydContValue, pdPayoff]
  refine ⟨rfl, by norm_num [pydContValue], by norm_num [pydContValue, pydNewValue],
    by norm_num [pydContValue], hfalse, htrue, hcoop, by linarith,
    pyd_strict_incentive_of_gt_half (by norm_num) (by norm_num) .goodVeteran .goodVeteran rfl true⟩

example :
    excludePostInitialMDP.mdpContPayoff (2 / 3) (stationaryPolicy excludePostInitialAct) [] true =
      1 ∧
    excludePostInitialMDP.mdpContPayoff (2 / 3) (stationaryPolicy excludePostInitialAct) [] false =
      0 ∧
    IsPostMatchOptimalPolicy excludePostInitialMDP (2 / 3)
      (stationaryPolicy excludePostInitialAct) ∧
    excludePostInitialMDP.mdpContPayoff (2 / 3) (fun _ _ _ => ⟨.defect, true⟩) [] true ≤
      excludePostInitialMDP.mdpContPayoff (2 / 3) (stationaryPolicy excludePostInitialAct)
        [] true ∧
    (∀ a : WhitewashAction,
      (1 - (2 / 3 : ℝ)) * excludePostInitialMDP.stagePayoff true true a +
        (2 / 3) * ∑ s' : Bool,
          excludePostInitialMDP.nextDist true true a s' *
            excludePostInitialMDP.mdpContPayoff (2 / 3) (stationaryPolicy excludePostInitialAct)
              [(true, true)] s' ≤
      (1 - (2 / 3 : ℝ)) *
          excludePostInitialMDP.stagePayoff true true
            (stationaryPolicy excludePostInitialAct [] true true) +
        (2 / 3) * ∑ s' : Bool,
          excludePostInitialMDP.nextDist true true
            (stationaryPolicy excludePostInitialAct [] true true) s' *
            excludePostInitialMDP.mdpContPayoff (2 / 3) (stationaryPolicy excludePostInitialAct)
              [(true, true)] s') := by
  have hExclPost :
      IsPostMatchOptimalPolicy excludePostInitialMDP (2 / 3)
        (stationaryPolicy excludePostInitialAct) :=
    (isPostMatchOptimalPolicy_excludePostInitial_iff (by norm_num) (by norm_num)).2 (by norm_num)
  have hExclOpt :
      excludePostInitialMDP.IsOptimalPolicy (2 / 3) (stationaryPolicy excludePostInitialAct) :=
    (isOptimalPolicy_excludePostInitial_iff (by norm_num) (by norm_num)).2 (by norm_num)
  have hExclDev :
      excludePostInitialMDP.NoOneShotDevMDP (2 / 3) (stationaryPolicy excludePostInitialAct) :=
    (excludePostInitialMDP.isOptimalPolicy_iff_noOneShotDev (by norm_num) (by norm_num) _).mp
      hExclOpt
  dsimp only [StationaryMDP.IsOptimalPolicy] at hExclOpt
  dsimp only [StationaryMDP.NoOneShotDevMDP] at hExclDev
  exact ⟨(mdpContPayoff_excludePostInitial (by norm_num) (by norm_num) [] true).trans
      (ite_eq_left rfl),
    (mdpContPayoff_excludePostInitial (by norm_num) (by norm_num) [] false).trans
      (ite_eq_right Bool.false_ne_true),
    hExclPost,
    hExclOpt [] true _,
    fun a => hExclDev [] true true a (by simp [excludePostInitialMDP])⟩

example :
    AnonymousNewcomerNorm.purePYD.socialWelfare (1 / 4) ≠
      2 - 2 * (1 / 4) * (1 - 1 / 4) / ((2 - 1 / 4) * (4 / 5)) ∧
    AnonymousNewcomerNorm.purePYD.socialWelfare (1 / 4) =
      2 - 2 * (1 / 4) * (1 - 1 / 4) / ((2 - 1 / 4) * (4 / 7)) := by
  have hicSlack : AnonymousNewcomerNorm.purePYD.IsWhitewashIC (1 / 4) (4 / 5) :=
    AnonymousNewcomerNorm.purePYD_isWhitewashIC_iff.2 ⟨by norm_num, by norm_num⟩
  have hBoundNe :
      AnonymousNewcomerNorm.purePYD.socialWelfare (1 / 4) ≠
        2 - 2 * (1 / 4) * (1 - 1 / 4) / ((2 - 1 / 4) * (4 / 5)) := by
    intro heq
    have hEq := (AnonymousNewcomerNorm.purePYD.socialWelfare_eq_bound_iff
      (by norm_num) (by norm_num) hicSlack).mp heq
    simp only [AnonymousNewcomerNorm.purePYD, AnonymousNewcomerNorm.vetStagePayoff,
      AnonymousNewcomerNorm.newStagePayoff, AnonymousNewcomerNorm.vetPayoffNV,
      AnonymousNewcomerNorm.newPayoffNV] at hEq
    norm_num at hEq
  have hicBind : AnonymousNewcomerNorm.purePYD.IsWhitewashIC (1 / 4) (4 / 7) :=
    AnonymousNewcomerNorm.purePYD_isWhitewashIC_iff.2 ⟨by norm_num, by norm_num⟩
  have hBoundEq :
      AnonymousNewcomerNorm.purePYD.socialWelfare (1 / 4) =
        2 - 2 * (1 / 4) * (1 - 1 / 4) / ((2 - 1 / 4) * (4 / 7)) := by
    refine (AnonymousNewcomerNorm.purePYD.socialWelfare_eq_bound_iff
      (by norm_num) (by norm_num) hicBind).mpr ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp only [AnonymousNewcomerNorm.purePYD, AnonymousNewcomerNorm.vetStagePayoff,
      AnonymousNewcomerNorm.newStagePayoff, AnonymousNewcomerNorm.vetPayoffNV,
      AnonymousNewcomerNorm.newPayoffNV]
    norm_num
  exact ⟨hBoundNe, hBoundEq⟩

/-- Cross-check: `ValueIteration` recovers the exact optimal values of `repGrimMDP` at
`δ = 2 / 3` (`1` in good standing, `0` in bad standing, and unnormalized continuation payoff `3`
in good standing). -/
example :
    letI : Nonempty PDAction := ⟨.cooperate⟩
    letI : Fintype PDAction := ⟨{.cooperate, .defect}, fun a => by cases a <;> simp⟩
    repGrimMDP.optimalValue (γ := 2 / 3) (by norm_num) (by norm_num) true = 1 ∧
    repGrimMDP.optimalValue (γ := 2 / 3) (by norm_num) (by norm_num) false = 0 ∧
    repGrimMDP.unnormalizedContPayoff (2 / 3) (stationaryPolicy repGrimAct) [] true = 3 := by
  let : Nonempty PDAction := ⟨.cooperate⟩
  let : Fintype PDAction := ⟨{.cooperate, .defect}, fun a => by cases a <;> simp⟩
  have hopt : repGrimMDP.IsOptimalPolicy (2 / 3) (stationaryPolicy repGrimAct) :=
    (isOptimalPolicy_repGrim_iff (by norm_num) (by norm_num)).2 (by norm_num)
  have hval : (fun s => repGrimMDP.mdpContPayoff (2 / 3) (stationaryPolicy repGrimAct) [] s) =
      repGrimMDP.optimalValue (γ := 2 / 3) (by norm_num) (by norm_num) :=
    (repGrimMDP.isOptimalPolicy_stationary_iff_eq_optimalValue (by norm_num) (by norm_num)
      repGrimAct).mp hopt
  have hV : ∀ s : Bool, (if s then (1 : ℝ) else 0) = ∑ p : Bool, repGrimMDP.partnerDist p *
      ((1 - (2 / 3 : ℝ)) * repGrimMDP.stagePayoff s p (repGrimAct s p) +
        (2 / 3) * ∑ s' : Bool, repGrimMDP.nextDist s p (repGrimAct s p) s' *
          (if s' then (1 : ℝ) else 0)) := fun s => by
    cases s <;> simp [repGrimMDP, repGrimAct, pdPayoff]
  have htrue : repGrimMDP.optimalValue (γ := 2 / 3) (by norm_num) (by norm_num) true = 1 := by
    rw [← congrFun hval true,
      repGrimMDP.mdpContPayoff_stationary_eq (by norm_num) (by norm_num) hV [] true]
    simp
  have hfalse : repGrimMDP.optimalValue (γ := 2 / 3) (by norm_num) (by norm_num) false = 0 := by
    rw [← congrFun hval false,
      repGrimMDP.mdpContPayoff_stationary_eq (by norm_num) (by norm_num) hV [] false]
    simp
  refine ⟨htrue, hfalse, ?_⟩
  rw [repGrimMDP.unnormalizedContPayoff_eq_mdpContPayoff_div (by norm_num),
    repGrimMDP.mdpContPayoff_stationary_eq (by norm_num) (by norm_num) hV [] true]
  norm_num

/-! ### Full N-partner Personalized-Grim and post-match optimality regression witnesses -/

/-- Positive and negative witnesses for `persGrimMDP` at `N = 2`, `δ = 3 / 4`:
`stationaryPolicy persGrimAct` is post-match and pre-match optimal, whereas always defecting
against partner `1` earns `9 / 10 < 1` from all-good and fails `IsOptimalPolicy`. -/
theorem test_persGrimMDP_two_partner_witnesses :
    let h2 : 1 ≤ 2 := by decide
    let badAct : (Fin 2 → Bool) → Fin 2 → PDAction :=
      fun s j => if j = 0 then (if s 0 then .cooperate else .defect) else .defect
    IsPostMatchOptimalPolicy (persGrimMDP h2) (3 / 4) (stationaryPolicy persGrimAct) ∧
    (persGrimMDP h2).IsOptimalPolicy (3 / 4) (stationaryPolicy persGrimAct) ∧
    ¬ (persGrimMDP h2).IsOptimalPolicy (3 / 4) (stationaryPolicy badAct) := by
  intro h2 badAct
  have hpost :
      IsPostMatchOptimalPolicy (persGrimMDP h2) (3 / 4) (stationaryPolicy persGrimAct) :=
    (isPostMatchOptimalPolicy_persGrim_iff (by norm_num) (by norm_num) h2).2 (by norm_num)
  have hopt : (persGrimMDP h2).IsOptimalPolicy (3 / 4) (stationaryPolicy persGrimAct) :=
    (isOptimalPolicy_persGrim_iff (by norm_num) (by norm_num) h2).2 (by norm_num)
  refine ⟨hpost, hopt, fun hbad => ?_⟩
  let W : (Fin 2 → Bool) → ℝ := fun s =>
    match s 0, s 1 with
    | true, true => 9 / 10
    | false, true => 2 / 5
    | true, false => 1 / 2
    | false, false => 0
  let V : (Fin 2 → Bool) → ℝ := fun s =>
    match s 0, s 1 with
    | true, true => 1
    | false, true => 1 / 2
    | true, false => 1 / 2
    | false, false => 0
  have hsumW (x : Fin 2 → Bool) :
      (∑ s' : Fin 2 → Bool, (if s' = x then (1 : ℝ) else 0) * W s') = W x := by simp
  have hsumV (x : Fin 2 → Bool) :
      (∑ s' : Fin 2 → Bool, (if s' = x then (1 : ℝ) else 0) * V s') = V x := by simp
  have hW : ∀ s : Fin 2 → Bool, W s = ∑ j : Fin 2, (persGrimMDP h2).partnerDist j *
      ((1 - (3 / 4 : ℝ)) * (persGrimMDP h2).stagePayoff s j (badAct s j) +
        (3 / 4) * ∑ s' : Fin 2 → Bool,
          (persGrimMDP h2).nextDist s j (badAct s j) s' * W s') := by
    intro s
    cases h0 : s 0 <;> cases h1 : s 1 <;>
      simp only [persGrimMDP, badAct, Fin.sum_univ_two, hsumW, pdPayoff, ↓reduceIte,
        Fin.one_eq_zero_iff, h0, h1] <;>
      simp only [W, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), h0, h1] <;>
      norm_num
  have hV : ∀ s : Fin 2 → Bool, V s = ∑ j : Fin 2, (persGrimMDP h2).partnerDist j *
      ((1 - (3 / 4 : ℝ)) * (persGrimMDP h2).stagePayoff s j (persGrimAct s j) +
        (3 / 4) * ∑ s' : Fin 2 → Bool,
          (persGrimMDP h2).nextDist s j (persGrimAct s j) s' * V s') := by
    intro s
    cases h0 : s 0 <;> cases h1 : s 1 <;>
      simp only [persGrimMDP, persGrimAct, Fin.sum_univ_two, hsumV, pdPayoff, ↓reduceIte,
        h0, h1] <;>
      simp only [V, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), h0, h1] <;>
      norm_num
  have hcmp := hbad [] (fun _ => true) (stationaryPolicy persGrimAct)
  rw [(persGrimMDP h2).mdpContPayoff_stationary_eq (by norm_num) (by norm_num) hV,
    (persGrimMDP h2).mdpContPayoff_stationary_eq (by norm_num) (by norm_num) hW] at hcmp
  norm_num [V, W] at hcmp

/-- Positive and negative post-match optimality witnesses for `pydDynamicMDP` at `q = 0`, `ε = 0`,
`δ = 3 / 4` and `entryFeeMDP`: `pydDynamicAct` and `entryFeeAct` satisfy `IsPostMatchOptimalPolicy`,
whereas misbehaving on the zero-probability `.newcomer` partner (`badAct`) still satisfies
pre-match `IsOptimalPolicy` yet strictly fails `IsPostMatchOptimalPolicy` (`5 / 8 < 5 / 4`). -/
theorem test_pydDynamicMDP_postMatch_witnesses :
    let M := pydDynamicMDP (q := 0) (ε := 0) le_rfl zero_le_one le_rfl zero_le_one
    let badAct : ReputationStanding → ReputationStanding → WhitewashAction :=
      fun s p => if s = .goodVeteran ∧ p = .newcomer then ⟨.cooperate, true⟩ else pydDynamicAct s p
    IsPostMatchOptimalPolicy M (3 / 4) (stationaryPolicy pydDynamicAct) ∧
    IsPostMatchOptimalPolicy (entryFeeMDP 2) (3 / 4) (stationaryPolicy (entryFeeAct (3 / 4) 2)) ∧
    M.IsOptimalPolicy (3 / 4) (stationaryPolicy badAct) ∧
    ¬ IsPostMatchOptimalPolicy M (3 / 4) (stationaryPolicy badAct) := by
  intro M badAct
  have hpyd : IsPostMatchOptimalPolicy M (3 / 4) (stationaryPolicy pydDynamicAct) :=
    (isPostMatchOptimalPolicy_pydDynamic_iff (by norm_num) (by norm_num) le_rfl zero_lt_one le_rfl
      zero_lt_one).2 (by norm_num)
  have hfee :
      IsPostMatchOptimalPolicy (entryFeeMDP 2) (3 / 4) (stationaryPolicy (entryFeeAct (3 / 4) 2)) :=
    (isPostMatchOptimalPolicy_entryFee_iff (by norm_num) (by norm_num)).2 ⟨by norm_num, by norm_num⟩
  let V : ReputationStanding → ℝ := fun
    | .goodVeteran => 1
    | .newcomer => 1 / 2
    | .badVeteran => 3 / 8
  have hV : ∀ s : ReputationStanding, V s = ∑ p : ReputationStanding, M.partnerDist p *
      ((1 - (3 / 4 : ℝ)) * M.stagePayoff s p (badAct s p) +
        (3 / 4) * ∑ s' : ReputationStanding, M.nextDist s p (badAct s p) s' * V s') := by
    intro s
    cases s <;>
      simp [M, pydDynamicMDP, badAct, pydDynamicAct, pydAction, sum_reputationStanding, V] <;>
      norm_num
  have hbadOpt : M.IsOptimalPolicy (3 / 4) (stationaryPolicy badAct) := by
    rw [M.isOptimalPolicy_stationary_iff (by norm_num) (by norm_num) hV]
    intro s p ⟨act, w⟩ hp
    cases p
    · simp [M, pydDynamicMDP] at hp
    · cases s <;> cases act <;> cases w <;>
        simp [M, pydDynamicMDP, badAct, pydDynamicAct, pydAction, V] <;>
        norm_num
    · simp [M, pydDynamicMDP] at hp
  have hbadNotPost : ¬ IsPostMatchOptimalPolicy M (3 / 4) (stationaryPolicy badAct) := by
    rw [isPostMatchOptimalPolicy_stationary_iff (by norm_num) (by norm_num) hV]
    intro h
    have hdev := h .goodVeteran .newcomer ⟨.defect, false⟩
    simp [StationaryMDP.bellmanVal, M, pydDynamicMDP, badAct, pydAction, V] at hdev
    norm_num at hdev
  exact ⟨hpyd, hfee, hbadOpt, hbadNotPost⟩

private def imageScoreGrimMDP : StationaryMDP Bool Bool PDAction where
  partnerDist
    | true => 1
    | false => 0
  isMixedStrategy_partnerDist :=
    isMixedStrategy_iff.mpr ⟨fun p => by cases p <;> norm_num, by simp⟩
  stagePayoff s p a := pdPayoff a (if s && p then .cooperate else .defect)
  payoffBound := 2
  abs_stagePayoff_le _ _ _ := abs_pdPayoff_le_two _ _
  nextDist s _ a s' := if s' = (s && decide (a = .cooperate)) then 1 else 0
  isMixedStrategy_nextDist s _ a := by
    simpa only [← Pi.single_apply] using isMixedStrategy_single (s && decide (a = .cooperate))

/-- Separation between standing-preserving punishment (`repGrimMDP`) and image scoring
(`imageScoreGrimMDP`, which taints a good player who defects against a bad partner) at `δ = 3 / 4`:
`repGrimAct` is post-match optimal under `repGrimMDP`, satisfies pre-match `IsOptimalPolicy` under
`imageScoreGrimMDP`, yet fails `IsPostMatchOptimalPolicy` under `imageScoreGrimMDP` (`0 < 1 / 2`
against an off-path bad partner). -/
theorem test_repGrim_standing_vs_imageScoring_witnesses :
    IsPostMatchOptimalPolicy repGrimMDP (3 / 4) (stationaryPolicy repGrimAct) ∧
    imageScoreGrimMDP.IsOptimalPolicy (3 / 4) (stationaryPolicy repGrimAct) ∧
    ¬ IsPostMatchOptimalPolicy imageScoreGrimMDP (3 / 4) (stationaryPolicy repGrimAct) := by
  have hrep : IsPostMatchOptimalPolicy repGrimMDP (3 / 4) (stationaryPolicy repGrimAct) :=
    (isPostMatchOptimalPolicy_repGrim_iff (by norm_num) (by norm_num)).2 (by norm_num)
  have hV : ∀ s : Bool, (if s then (1 : ℝ) else 0) = ∑ p : Bool, imageScoreGrimMDP.partnerDist p *
      ((1 - (3 / 4 : ℝ)) * imageScoreGrimMDP.stagePayoff s p (repGrimAct s p) +
        (3 / 4) * ∑ s' : Bool,
          imageScoreGrimMDP.nextDist s p (repGrimAct s p) s' * (if s' then (1 : ℝ) else 0)) := by
    intro s
    cases s <;> simp [imageScoreGrimMDP, repGrimAct, pdPayoff]
  have himgOpt : imageScoreGrimMDP.IsOptimalPolicy (3 / 4) (stationaryPolicy repGrimAct) := by
    rw [imageScoreGrimMDP.isOptimalPolicy_stationary_iff (by norm_num) (by norm_num) hV]
    intro s p a hp
    cases p
    · simp [imageScoreGrimMDP] at hp
    · cases s <;> cases a <;>
        simp [imageScoreGrimMDP, repGrimAct, pdPayoff] <;> norm_num
  have himgNotPost : ¬ IsPostMatchOptimalPolicy imageScoreGrimMDP (3 / 4)
      (stationaryPolicy repGrimAct) := by
    rw [isPostMatchOptimalPolicy_stationary_iff (by norm_num) (by norm_num) hV]
    intro h
    have hdev := h true false .cooperate
    simp [StationaryMDP.bellmanVal, imageScoreGrimMDP, repGrimAct, pdPayoff] at hdev
    norm_num at hdev
  exact ⟨hrep, himgOpt, himgNotPost⟩

/-! ### Sequential peer prediction misreport vs. history-conditioned restoration -/

section SequentialPeerPrediction

open Cslib.GameTheory.PredictionMarket Finset

example :
    let r : Fin 3 → Fin 3 := fun k => k + 1
    let obs : Fin 3 → Finset (Fin 3) := fun k => if k = 1 then {0} else ∅
    let h : Fin 3 → Fin 2 := ![0, 1, 0]
    asymmetricBinaryModel.sequentialInterimTransfer (asymmetricBinaryModel.logPeerTransfer r 1 0)
        (PeerPredictionModel.truthfulStrategy (Fin 3)) {0} 1 1 h 1 <
      asymmetricBinaryModel.sequentialInterimTransfer (asymmetricBinaryModel.logPeerTransfer r 1 0)
        (PeerPredictionModel.truthfulStrategy (Fin 3)) {0} 1 1 h 0 ∧
    asymmetricBinaryModel.sequentialInterimTransfer
        (asymmetricBinaryModel.scoringPeerTransfer (quadraticScore (Fin 2)) r)
        (PeerPredictionModel.truthfulStrategy (Fin 3)) {0} 1 1 h 1 <
      asymmetricBinaryModel.sequentialInterimTransfer
        (asymmetricBinaryModel.scoringPeerTransfer (quadraticScore (Fin 2)) r)
        (PeerPredictionModel.truthfulStrategy (Fin 3)) {0} 1 1 h 0 ∧
    asymmetricBinaryModel.sequentialInterimTransfer
        (asymmetricBinaryModel.sequentialScoringTransfer (logScore (Fin 2)) obs r)
        (PeerPredictionModel.truthfulStrategy (Fin 3)) (obs 1) 1 1 h 0 <
      asymmetricBinaryModel.sequentialInterimTransfer
        (asymmetricBinaryModel.sequentialScoringTransfer (logScore (Fin 2)) obs r)
        (PeerPredictionModel.truthfulStrategy (Fin 3)) (obs 1) 1 1 h 1 ∧
    asymmetricBinaryModel.sequentialInterimTransfer
        (asymmetricBinaryModel.sequentialScoringTransfer (quadraticScore (Fin 2)) obs r)
        (PeerPredictionModel.truthfulStrategy (Fin 3)) (obs 1) 1 1 h 0 <
      asymmetricBinaryModel.sequentialInterimTransfer
        (asymmetricBinaryModel.sequentialScoringTransfer (quadraticScore (Fin 2)) obs r)
        (PeerPredictionModel.truthfulStrategy (Fin 3)) (obs 1) 1 1 h 1 := by
  let r : Fin 3 → Fin 3 := fun k => k + 1
  let obs : Fin 3 → Finset (Fin 3) := fun k => if k = 1 then {0} else ∅
  let h : Fin 3 → Fin 2 := ![0, 1, 0]
  have hj : h 0 = 0 := rfl
  have hsub : openProbSimplex (Fin 2) ⊆ probSimplex (Fin 2) := fun _ hp => hp.1
  have hrel_upd : (asymmetricBinaryModel.updateByObs (obs 1) h).StochasticallyRelevant :=
    asymmetricBinaryModel.updateByObs_stochasticallyRelevant_of_fin2
      asymmetricBinaryModel_stochasticallyRelevant (obs 1) h
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact asymmetricBinaryModel_log_misreport_strict_gain (r := r) (i := 1) (j := 0)
      (by decide) (by decide) (by decide) zero_lt_one 0 h hj
  · exact asymmetricBinaryModel_quadratic_misreport_strict_gain (r := r) (i := 1) (j := 0)
      (by decide) (by decide) (by decide) h hj
  · exact asymmetricBinaryModel.truthful_isStrictBestResponse_sequentialScoringTransfer
      isStrictlyProperOn_openProbSimplex_logScore (by simp [obs]) (by decide) (by simp [obs])
      h hrel_upd 1 0 (by decide)
  · exact asymmetricBinaryModel.truthful_isStrictBestResponse_sequentialScoringTransfer
      (isStrictlyProper_quadraticScore.mono hsub) (by simp [obs]) (by decide) (by simp [obs])
      h hrel_upd 1 0 (by decide)

/-- Positive all-rater batched full-history witness on `Fin 5` (`B_1 = {0, 1}`, `B_2 = {2, 3, 4}`)
giving simultaneous strict truthfulness for every rater `i : Fin 5` and exact ex-post budget
balance `∑ i = 0`, paired with the negative finite full-history singleton-arrival obstruction. -/
theorem test_balancedSequential_fin5_allRaters_and_fullHistory_obstruction :
    let r : Fin 5 → Fin 5 := ![2, 2, 3, 4, 2]
    let obs : Fin 5 → Finset (Fin 5) := fun k => if k.val < 2 then ∅ else {0, 1}
    let b : Fin 5 ≃ Fin 5 :=
      { toFun := ![1, 0, 3, 4, 2]
        invFun := ![1, 0, 4, 2, 3]
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun i => by fin_cases i <;> rfl }
    (∀ x : Fin 5 → Fin 2,
      ∑ i : Fin 5,
        asymmetricBinaryModel.balancedSequentialScoringTransfer
          (quadraticScore (Fin 2)) obs r b x i = 0) ∧
    (∀ (i : Fin 5) (h : Fin 5 → Fin 2) (s_i report : Fin 2), report ≠ s_i →
      asymmetricBinaryModel.sequentialInterimTransfer
          (asymmetricBinaryModel.balancedSequentialScoringTransfer (quadraticScore (Fin 2)) obs r b)
          (PeerPredictionModel.truthfulStrategy (Fin 5)) (obs i) i s_i h report <
        asymmetricBinaryModel.sequentialInterimTransfer
          (asymmetricBinaryModel.balancedSequentialScoringTransfer (quadraticScore (Fin 2)) obs r b)
          (PeerPredictionModel.truthfulStrategy (Fin 5)) (obs i) i s_i h s_i) ∧
    (∀ n : ℕ, 1 ≤ n →
      let fullObs : Fin n → Finset (Fin n) := fun i => univ.filter (· < i)
      (¬ ∃ rf : Fin n → Fin n, ∀ i, rf i ≠ i ∧ rf i ∉ fullObs i) ∧
      (¬ ∃ bf : Fin n → Fin n, ∀ i, bf i ≠ i ∧ i ∉ fullObs (bf i))) := by
  intro r obs b
  have hsub : openProbSimplex (Fin 2) ⊆ probSimplex (Fin 2) := fun _ hp => hp.1
  refine ⟨fun x =>
      asymmetricBinaryModel.sum_balancedSequentialScoringTransfer_eq_zero _ _ _ _ x,
    fun i h s_i report hne => ?_,
    fun _ hn => not_forall_unobserved_ref_and_balancer_fullHistory hn⟩
  have hrel_upd : (asymmetricBinaryModel.updateByObs (obs i) h).StochasticallyRelevant :=
    asymmetricBinaryModel.updateByObs_stochasticallyRelevant_of_fin2
      asymmetricBinaryModel_stochasticallyRelevant (obs i) h
  fin_cases i <;>
    exact asymmetricBinaryModel.truthful_isStrictBestResponse_balancedSequentialScoringTransfer
      (isStrictlyProper_quadraticScore.mono hsub)
      (by simp [obs]) (by decide) (by simp [obs, r])
      (by decide) (by decide) (by simp [obs, b])
      h hrel_upd s_i report hne

private noncomputable def skewedBinaryModel : PeerPredictionModel (Fin 2) (Fin 2) where
  prior
    | 0 => 1 / 100
    | 1 => 99 / 100
  isMixedStrategy_prior := isMixedStrategy_iff.mpr
    ⟨fun θ => by fin_cases θ <;> norm_num, by
      simp only [Fin.sum_univ_two]
      norm_num⟩
  prior_pos θ := by fin_cases θ <;> norm_num
  likelihood
    | 0, 0 => 9 / 10
    | 0, 1 => 1 / 10
    | 1, 0 => 1 / 10
    | 1, 1 => 9 / 10
  isMixedStrategy_likelihood θ := isMixedStrategy_iff.mpr
    ⟨fun s => by fin_cases θ <;> fin_cases s <;> norm_num,
     by fin_cases θ <;> simp [Fin.sum_univ_two] <;> norm_num⟩
  likelihood_pos θ s := by fin_cases θ <;> fin_cases s <;> norm_num

/-- Necessity of `hobi : i ∉ obs (b i)` in
`truthful_isStrictBestResponse_balancedSequentialScoringTransfer`: on `Fin 4` with `r k = k + 1`,
`obs k = if k = 1 ∨ k = 2 then {0} else ∅`, and `b = Equiv.addRight 2`, `0 ∈ obs (b 0) = {0}`
violates `hobi` at `i = 0`, and under `skewedBinaryModel` and `quadraticScore (Fin 2)` rater `0`
with signal `0` strictly profits by misreporting `1`. -/
theorem test_balancedSequential_hobi_violation_misreport :
    let r : Fin 4 → Fin 4 := fun k => k + 1
    let obs : Fin 4 → Finset (Fin 4) := fun k => if k = 1 ∨ k = 2 then {0} else ∅
    let b : Fin 4 ≃ Fin 4 := Equiv.addRight 2
    let h : Fin 4 → Fin 2 := ![0, 1, 0, 1]
    skewedBinaryModel.StochasticallyRelevant ∧
    (0 : Fin 4) ∈ obs (b 0) ∧
    skewedBinaryModel.sequentialInterimTransfer
        (skewedBinaryModel.balancedSequentialScoringTransfer (quadraticScore (Fin 2)) obs r b)
        (PeerPredictionModel.truthfulStrategy (Fin 4)) (obs 0) 0 0 h 0 <
      skewedBinaryModel.sequentialInterimTransfer
        (skewedBinaryModel.balancedSequentialScoringTransfer (quadraticScore (Fin 2)) obs r b)
        (PeerPredictionModel.truthfulStrategy (Fin 4)) (obs 0) 0 0 h 1 := by
  intro r obs b h
  have hpp00 : skewedBinaryModel.peerPosterior 0 0 = 1 / 6 := by
    simp [PeerPredictionModel.peerPosterior, PeerPredictionModel.typePosterior,
      PeerPredictionModel.signalProb, skewedBinaryModel, Fin.sum_univ_two]
    norm_num
  have hpp10 : skewedBinaryModel.peerPosterior 1 0 = 45 / 446 := by
    simp [PeerPredictionModel.peerPosterior, PeerPredictionModel.typePosterior,
      PeerPredictionModel.signalProb, skewedBinaryModel, Fin.sum_univ_two]
    norm_num
  have hrel : skewedBinaryModel.StochasticallyRelevant := by
    rw [PeerPredictionModel.stochasticallyRelevant_iff]
    intro s₁ s₂ hne
    refine ⟨0, ?_⟩
    fin_cases s₁ <;> fin_cases s₂
    · exact absurd rfl hne
    · change skewedBinaryModel.peerPosterior 0 0 ≠ skewedBinaryModel.peerPosterior 1 0
      linarith
    · change skewedBinaryModel.peerPosterior 1 0 ≠ skewedBinaryModel.peerPosterior 0 0
      linarith
    · exact absurd rfl hne
  refine ⟨hrel, by simp [obs, b], ?_⟩
  let e4 : (Fin 4 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 × Fin 2 :=
    { toFun := fun f => (f 0, f 1, f 2, f 3)
      invFun := fun ⟨a, x, c, d⟩ => ![a, x, c, d]
      left_inv := fun f => by
        ext i
        fin_cases i <;> rfl
      right_inv := fun ⟨a, x, c, d⟩ => rfl }
  simp only [PeerPredictionModel.sequentialInterimTransfer,
    PeerPredictionModel.balancedSequentialScoringTransfer,
    PeerPredictionModel.sequentialScoringTransfer, PeerPredictionModel.truthfulStrategy,
    PeerPredictionModel.condSignalProbGiven, PeerPredictionModel.jointSignalProb,
    PeerPredictionModel.peerPosterior, PeerPredictionModel.typePosterior,
    PeerPredictionModel.signalProb, PeerPredictionModel.updateByObs,
    PeerPredictionModel.historyTypePosterior, PeerPredictionModel.subsetProb,
    PeerPredictionModel.subsetLikelihood, quadraticScore_score]
  rw [← e4.symm.sum_comp, ← e4.symm.sum_comp]
  simp only [e4, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.prod_univ_four,
    obs, r, b, Equiv.coe_addRight, skewedBinaryModel, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Function.update_self]
  norm_num

end SequentialPeerPrediction

end CslibFrontierTests.GameTheory.RankingSystems
