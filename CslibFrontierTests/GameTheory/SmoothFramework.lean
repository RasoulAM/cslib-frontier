/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.GameTheory.Congestion.WeightedAffine
import CslibFrontier.GameTheory.Congestion.WeightedPolynomial
import CslibFrontier.GameTheory.Mechanism.OptimalAuction
import CslibFrontier.GameTheory.Mechanism.SmoothAuction

set_option linter.privateModule false

/-!
# Checked witness tests for smooth games, polynomial congestion, and smooth auctions

Non-vacuous boundary and witness checks exercising:
1. A correlated equilibrium of a 2-player cost game that is **not** a product of mixed strategies,
   checked against `IsSmooth.expected_socialCost_le_of_isCorrelatedEquilibrium` and simultaneous
   composition `CostGame.simultaneous`.
2. An incomplete-information (Bayesian) 2-player atomic congestion game with private feasible
   strategy sets under independent Bernoulli priors, instantiating
   `BayesianCostGame.expected_socialCost_ofCostGame_le_of_isPureBayesNash`.
3. Degree-`d` polynomial atomic congestion smoothness (`d = 3`), exact equality at active quadratic
   pairs `(y, z) = (1, 2)` and `(1, 3)` in `mul_add_one_sq_le_quadraticSmooth`, and the 4-player
   `115 / 12` quadratic tightness witness.
4. Complete-information pure Nash equilibrium of the 2-bidder asymmetric first-price auction and
   continuous `Uniform[0, 1]` Bayes–Nash equilibrium (`FirstPrice.interimOptimal_uniformBid`)
  checked
   against the `1 - exp (-1)` smooth mechanism welfare bounds.
5. Complete-information 2-bidder second-price no-overbidding `1 / 2` bound contrasted with the
   overbidding `0`-welfare witness `Vickrey.exists_overbidding_isPureNash_welfare_zero`.
-/

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.GameTheory.SmoothFramework

open Finset Function MeasureTheory Cslib.GameTheory
open scoped NNReal

/-! ### 1. Non-product correlated equilibrium and simultaneous smooth composition -/

/-- A 2-player symmetric lane-splitting cost game on `Bool`: choosing the same lane costs `2` per
player (`socialCost = 4`), whereas splitting across lanes costs `1` per player (`socialCost = 2`).
-/
def splitLaneGame : CostGame (Fin 2) (fun _ => Bool) where
  cost _ s := if s 0 = s 1 then 2 else 1

theorem splitLaneGame_isSmooth : splitLaneGame.IsSmooth (3 / 2) (1 / 2) := by
  intro s s'
  simp only [splitLaneGame, CostGame.socialCost, Fin.sum_univ_two]
  rcases Bool.dichotomy (s 0) with h0 | h0 <;> rcases Bool.dichotomy (s 1) with h1 | h1 <;>
    rcases Bool.dichotomy (s' 0) with h0' | h0' <;> rcases Bool.dichotomy (s' 1) with h1' | h1'
  all_goals
    have upd00 : update s 0 (s' 0) 0 = s' 0 := update_self 0 (s' 0) s
    have upd01 : update s 0 (s' 0) 1 = s 1 := update_of_ne (by decide) (s' 0) s
    have upd10 : update s 1 (s' 1) 0 = s 0 := update_of_ne (by decide) (s' 1) s
    have upd11 : update s 1 (s' 1) 1 = s' 1 := update_self 1 (s' 1) s
    rw [upd00, upd01, upd10, upd11, h0, h1, h0', h1']
    norm_num

/-- Uniform correlation over the two anti-coordinated profiles `(false, true)` and `(true, false)`
— a correlated equilibrium that is not a product of mixed strategies. -/
noncomputable def antiCoordSignal : Convexity.StdSimplex ℝ (Fin 2 → Bool) where
  weights := Finsupp.single (fun i => decide (i = 1)) (1 / 2) +
    Finsupp.single (fun i => decide (i = 0)) (1 / 2)
  nonneg s := by
    simp only [FunLike.coe_zero, Pi.zero_apply, add_apply, Finsupp.single_apply]
    split_ifs <;> norm_num
  total := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    norm_num

theorem antiCoordSignal_isCorrelatedEquilibrium :
    splitLaneGame.IsCorrelatedEquilibrium antiCoordSignal := by
  intro i δ
  simp only [antiCoordSignal]
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _),
    Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _)]
  fin_cases i
  · dsimp only
    change _ ≤ 1 / 2 * splitLaneGame.cost 0 (update (fun i => decide (i = 1)) 0 (δ false)) +
      1 / 2 * splitLaneGame.cost 0 (update (fun i => decide (i = 0)) 0 (δ true))
    rcases Bool.dichotomy (δ false) with hf | hf <;>
      rcases Bool.dichotomy (δ true) with ht | ht
    all_goals
      rw [hf, ht]
      dsimp [splitLaneGame]
      norm_num
  · dsimp only
    change _ ≤ 1 / 2 * splitLaneGame.cost 1 (update (fun i => decide (i = 1)) 1 (δ true)) +
      1 / 2 * splitLaneGame.cost 1 (update (fun i => decide (i = 0)) 1 (δ false))
    rcases Bool.dichotomy (δ true) with ht | ht <;>
      rcases Bool.dichotomy (δ false) with hf | hf
    all_goals
      rw [ht, hf]
      dsimp [splitLaneGame]
      norm_num

/-- Instantiating correlated-equilibrium PoA and simultaneous composition on `splitLaneGame`. -/
theorem splitLaneGame_correlated_and_simultaneous_bound :
    antiCoordSignal.weights.sum (fun s w => w * splitLaneGame.socialCost s) ≤
      (3 / 2) / (1 - 1 / 2) * splitLaneGame.socialCost (fun i => decide (i = 1)) ∧
    (CostGame.simultaneous (fun _ : Fin 3 => splitLaneGame)).IsSmooth (3 / 2) (1 / 2) :=
  ⟨splitLaneGame_isSmooth.expected_socialCost_le_of_isCorrelatedEquilibrium (by norm_num)
      antiCoordSignal_isCorrelatedEquilibrium _,
    CostGame.IsSmooth.simultaneous fun _ => splitLaneGame_isSmooth⟩

/-! ### 2. Bayesian incomplete-information congestion game with private feasible sets -/

/-- Two-link parallel atomic congestion game (`latency 0 k = k`, `latency 1 k = k`). -/
def twoLinkCongestion : CongestionGame (Fin 2) (fun _ => Bool) Bool where
  resources _ b := {b}
  latency _ k := k

theorem twoLinkCongestion_hasAffine : twoLinkCongestion.HasAffineLatencies :=
  ⟨fun _ => 1, fun _ => 0, fun _ => zero_le_one, fun _ => le_rfl, fun _ k => by
    change (k : ℝ) = 1 * k + 0
    ring⟩

/-- Type `false` restricts a player to link `false`; type `true` allows only link `true`. -/
def singletonAllowed : Fin 2 → Bool → Set Bool := fun _ t => {t}

noncomputable def uniformBoolPrior : Fin 2 → Bool → ℝ := fun _ _ => 1 / 2

theorem uniformBoolPrior_isMixedStrategy (i : Fin 2) : IsMixedStrategy (uniformBoolPrior i) := by
  rw [isMixedStrategy_iff]
  refine ⟨fun _ => by norm_num [uniformBoolPrior], ?_⟩
  simp [uniformBoolPrior]

theorem bayesian_twoLink_poa_bound :
    ∑ θ : Fin 2 → Bool, productWeight uniformBoolPrior θ *
        twoLinkCongestion.toCostGame.socialCost (fun j => θ j) ≤
      (5 / 3) / (1 - 1 / 3) *
        ∑ θ' : Fin 2 → Bool, productWeight uniformBoolPrior θ' *
          twoLinkCongestion.toCostGame.socialCost (fun j => θ' j) := by
  have hsm := twoLinkCongestion.isSmooth_of_hasAffineLatencies twoLinkCongestion_hasAffine
  have hbn : (BayesianCostGame.ofCostGame twoLinkCongestion.toCostGame
      singletonAllowed).IsPureBayesNash uniformBoolPrior (fun _ t => t) := by
    refine ⟨fun _ _ => rfl, fun i t a ha => ?_⟩
    rw [Set.mem_singleton_iff.1 ha]
  exact BayesianCostGame.expected_socialCost_ofCostGame_le_of_isPureBayesNash singletonAllowed hsm
    (by norm_num) uniformBoolPrior_isMixedStrategy hbn (fun θ' => θ') (fun _ _ => rfl)

/-- Single-player `Bool` cost game where `true` costs `10` and `false` costs `0`. -/
private def costlyTrueGame : CostGame Unit (fun _ => Bool) where
  cost _ s := if s () then 10 else 0

/-- Restricted Bayesian cost game: type `true` allows only `{true}`, while type `false` allows
both actions (`Set.univ`). -/
private def costlyTrueBayesian : BayesianCostGame Unit (fun _ => Bool) (fun _ => Bool) :=
  BayesianCostGame.ofCostGame costlyTrueGame fun _ t => if t then {true} else Set.univ

/-- Empty-feasible-set Bayesian cost game for checking empty ex-post strategy spaces. -/
private def emptyAllowedBayesian : BayesianCostGame Unit (fun _ => Bool) (fun _ => Bool) :=
  BayesianCostGame.ofCostGame costlyTrueGame fun _ _ => ∅

/-- Positive and negative `exPostGame` feasibility witnesses: when `allowed () true = {true}`,
`true` is the sole allowed action and hence pure Nash in `exPostGame (fun _ => true)`; when
`false` is also allowed (`allowed () false = Set.univ`), `true` is not pure Nash because deviating
to `false` lowers cost from `10` to `0`. -/
example :
    (costlyTrueBayesian.exPostGame (fun _ => true)).IsPureNash (fun _ => ⟨true, rfl⟩) ∧
    ¬ (costlyTrueBayesian.exPostGame (fun _ => false)).IsPureNash (fun _ => ⟨true, trivial⟩) := by
  refine ⟨fun i a => ?_, fun hpn => ?_⟩
  · cases i
    have ha : a.val = true := Set.mem_singleton_iff.1 a.property
    have hEq : a = ⟨true, rfl⟩ := Subtype.ext ha
    subst hEq
    simp [costlyTrueBayesian, BayesianCostGame.ofCostGame, costlyTrueGame]
  · have h := hpn () ⟨false, trivial⟩
    simp [costlyTrueBayesian, BayesianCostGame.ofCostGame, costlyTrueGame] at h
    linarith

/-- When `allowed () true = ∅`, the player's strategy type in `exPostGame (fun _ => true)` is empty.
-/
example :
    let _ : CostGame Unit (fun i => emptyAllowedBayesian.allowed i ((fun _ => true) i)) :=
      emptyAllowedBayesian.exPostGame (fun _ => true)
    IsEmpty (emptyAllowedBayesian.allowed () true) :=
  ⟨fun a => a.property⟩

/-- Universal Bayesian smoothness restricts to complete-information smoothness of `exPostGame`. -/
example (θ : Fin 2 → Bool) :
    ((BayesianCostGame.ofCostGame twoLinkCongestion.toCostGame singletonAllowed).exPostGame
      θ).IsSmooth (5 / 3) (1 / 3) :=
  (BayesianCostGame.isSmooth_ofCostGame singletonAllowed
    (twoLinkCongestion.isSmooth_of_hasAffineLatencies twoLinkCongestion_hasAffine)).exPostGame θ

/-! ### 3. Polynomial congestion smoothness: active equalities and cubic instantiation -/

/-- Exact equality at both active integer pairs `(y, z) = (1, 2)` and `(1, 3)` of the Aland et al.
quadratic smoothness inequality `y * (z + 1) ^ 2 ≤ 115 / 19 * y ^ 3 + 7 / 19 * z ^ 3`. -/
theorem quadratic_smooth_active_pairs_tight :
    (1 : ℝ) * ((2 : ℝ) + 1) ^ 2 = 115 / 19 * (1 : ℝ) ^ 3 + 7 / 19 * (2 : ℝ) ^ 3 ∧
      (1 : ℝ) * ((3 : ℝ) + 1) ^ 2 = 115 / 19 * (1 : ℝ) ^ 3 + 7 / 19 * (3 : ℝ) ^ 3 := by
  constructor <;> norm_num

/-- Non-vacuous cubic (`d = 3`) congestion game (`latency e k = k ^ 3 + 2 * k`) instantiating
`expected_socialCost_le_succ_pow_of_hasPolynomialLatencies` (`PoA ≤ 4 ^ 4 = 256`). -/
def cubicTwoLink : CongestionGame (Fin 2) (fun _ => Bool) Bool where
  resources _ b := {b}
  latency _ k := (k : ℝ) ^ 3 + 2 * (k : ℝ)

theorem cubicTwoLink_hasPolynomialLatencies : cubicTwoLink.HasPolynomialLatencies 3 := by
  refine ⟨fun _ j => if j = 3 then 1 else if j = 1 then 2 else 0,
    fun _ j => by dsimp only; split_ifs <;> norm_num, fun _ k => ?_⟩
  simp only [cubicTwoLink, sum_range_succ, sum_range_zero, Nat.reduceEqDiff, ↓reduceIte,
    zero_mul, one_mul, pow_one]
  ring

theorem cubicTwoLink_poa_le_256 {σ : Convexity.StdSimplex ℝ (Fin 2 → Bool)}
    (hσ : cubicTwoLink.toCostGame.IsCoarseCorrelatedEquilibrium σ) (s' : Fin 2 → Bool) :
    σ.weights.sum (fun s w => w * cubicTwoLink.toCostGame.socialCost s) ≤
      256 * cubicTwoLink.toCostGame.socialCost s' := by
  have h := CongestionGame.expected_socialCost_le_succ_pow_of_hasPolynomialLatencies
    (d := 3) (by omega) cubicTwoLink_hasPolynomialLatencies hσ s'
  norm_num at h
  exact h

/-! ### 4. First-price smooth auction: complete-information and Uniform[0, 1] Bayesian witnesses -/

def asymVal : Fin 2 → ℝ := fun i => if i = 0 then 2 else 1
def tieBidOne : Fin 2 → ℝ≥0 := fun _ => 1
def winnerZeroAlloc : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0

/-- Complete-information 2-bidder asymmetric first-price pure Nash equilibrium: with valuations
`asymVal 0 = 2`, `asymVal 1 = 1`, both bidding `1` (`tieBidOne`) is a pure Nash equilibrium of
`FirstPrice.mechanism.toCostGame asymVal`, checked against `1 - exp (-1)`. -/
theorem firstPrice_asymmetric_pureNash_witness :
    (SingleParameter.FirstPrice.mechanism.toCostGame asymVal).IsPureNash tieBidOne ∧
      (1 - Real.exp (-1)) * SingleParameter.socialWelfare asymVal winnerZeroAlloc ≤
        SingleParameter.FirstPrice.mechanism.welfare asymVal (fun j => (tieBidOne j : ℝ)) := by
  have hpn : (SingleParameter.FirstPrice.mechanism.toCostGame asymVal).IsPureNash tieBidOne := by
    have hw0 : SingleParameter.Vickrey.Wins (fun j : Fin 2 => (tieBidOne j : ℝ)) 0 := by
      intro j hj
      fin_cases j
      · exact absurd rfl hj
      · simp [tieBidOne]
    have hl1 : SingleParameter.Vickrey.allocation (fun j : Fin 2 => (tieBidOne j : ℝ)) 1 = 0 := by
      rcases SingleParameter.Vickrey.allocation_binary
          (fun j : Fin 2 => (tieBidOne j : ℝ)) 1 with h0 | h1
      · exact h0
      · exact absurd ((SingleParameter.Vickrey.allocation_eq_one_iff.1 h1).unique hw0) (by decide)
    intro i z
    fin_cases i
    · change (SingleParameter.FirstPrice.mechanism.toCostGame asymVal).cost 0 tieBidOne ≤
        (SingleParameter.FirstPrice.mechanism.toCostGame asymVal).cost 0 (update tieBidOne 0 z)
      dsimp only [SingleParameter.Mechanism.toCostGame, SingleParameter.Mechanism.utility,
        SingleParameter.FirstPrice.mechanism]
      rw [SingleParameter.Mechanism.coe_update_nnreal tieBidOne 0 z,
        SingleParameter.Vickrey.allocation_eq_one_iff.2 hw0, update_self]
      have hv0 : asymVal 0 = 2 := rfl
      have hb0 : (tieBidOne 0 : ℝ) = 1 := rfl
      rw [hv0, hb0]
      by_cases hwin : SingleParameter.Vickrey.Wins
          (update (fun j : Fin 2 => (tieBidOne j : ℝ)) 0 (z : ℝ)) 0
      · rw [SingleParameter.Vickrey.allocation_eq_one_iff.2 hwin]
        have hge1 : (1 : ℝ) ≤ z := by
          have := (hwin 1 (by decide)).1
          simpa [tieBidOne] using this
        linarith
      · rw [SingleParameter.Vickrey.allocation_eq_zero_iff.2 hwin]
        norm_num
    · change (SingleParameter.FirstPrice.mechanism.toCostGame asymVal).cost 1 tieBidOne ≤
        (SingleParameter.FirstPrice.mechanism.toCostGame asymVal).cost 1 (update tieBidOne 1 z)
      dsimp only [SingleParameter.Mechanism.toCostGame, SingleParameter.Mechanism.utility,
        SingleParameter.FirstPrice.mechanism]
      rw [SingleParameter.Mechanism.coe_update_nnreal tieBidOne 1 z, hl1, update_self]
      have hv1 : asymVal 1 = 1 := rfl
      rw [hv1]
      by_cases hwin : SingleParameter.Vickrey.Wins
          (update (fun j : Fin 2 => (tieBidOne j : ℝ)) 1 (z : ℝ)) 1
      · rw [SingleParameter.Vickrey.allocation_eq_one_iff.2 hwin]
        have hgt1 : (1 : ℝ) < z := by
          have := (hwin 0 (by decide)).2 (by decide)
          simpa [tieBidOne] using this
        linarith
      · rw [SingleParameter.Vickrey.allocation_eq_zero_iff.2 hwin]
        norm_num
  have hv_nonneg : 0 ≤ asymVal := fun i => by fin_cases i <;> norm_num [asymVal]
  have hx_mem : winnerZeroAlloc ∈ SingleParameter.Vickrey.singleItemFeasible := by
    refine ⟨fun i => by fin_cases i <;> simp [winnerZeroAlloc], ?_⟩
    simp [winnerZeroAlloc]
  have hbound := SingleParameter.FirstPrice.welfare_ge_one_sub_exp_neg_one hv_nonneg hx_mem
    hpn.isCoarseCorrelatedEquilibrium
  rw [Convexity.StdSimplex.weights_single, Finsupp.sum_single_index (zero_mul _), one_mul] at hbound
  exact ⟨hpn, hbound⟩

/-- Uniform probability measure on `[0, 1]` for the continuous 2-bidder Bayes–Nash test. -/
noncomputable abbrev unif01 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

private instance : IsProbabilityMeasure unif01 :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

/-- Continuous 2-bidder `Uniform[0, 1]` instantiation of
`FirstPrice.integral_welfare_ge_one_sub_exp_neg_one` on `FirstPrice.interimOptimal_uniformBid`
against
the welfare-maximizing allocation rule `Vickrey.allocation`. -/
theorem firstPrice_uniformBid_bayesian_welfare_witness :
    (1 - Real.exp (-1)) *
        (∫ v, SingleParameter.socialWelfare v (SingleParameter.Vickrey.allocation v)
          ∂Measure.pi (fun _ : Fin 2 => unif01)) ≤
      ∫ v, SingleParameter.FirstPrice.mechanism.welfare v
        (fun j => SingleParameter.FirstPrice.uniformBid 2 (v j))
        ∂Measure.pi (fun _ : Fin 2 => unif01) := by
  let ν : Fin 2 → Measure ℝ := fun _ => unif01
  have hsupp : ∀ _ : Fin 2, ∀ᵐ t ∂unif01, t ∈ Set.Icc 0 1 := fun _ =>
    ae_restrict_mem measurableSet_Icc
  have hbox : ∀ᵐ v ∂Measure.pi ν, ∀ i, v i ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Filter.eventually_all]
    intro i
    exact (measurePreserving_eval ν i).quasiMeasurePreserving.ae (hsupp i)
  have hbn : SingleParameter.FirstPrice.mechanism.InterimOptimal ν (fun _ => 1)
      (fun _ => SingleParameter.FirstPrice.uniformBid 2) := by
    simpa only [Fintype.card_fin] using
      (SingleParameter.FirstPrice.interimOptimal_uniformBid (ι := Fin 2))
  have halloc_bdd : ∀ (f : (Fin 2 → ℝ) → Fin 2 → ℝ), Measurable f → ∀ i,
      Integrable (fun w => SingleParameter.Vickrey.allocation (f w) i) (Measure.pi ν) := by
    intro f hf i
    refine Integrable.of_bound
      ((SingleParameter.Vickrey.measurable_allocation i).comp hf).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun w => ?_)
    rcases SingleParameter.Vickrey.allocation_binary (f w) i with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  have halloc_dev : ∀ (i : Fin 2) (z : ℝ), 0 ≤ z →
      Integrable (fun w => SingleParameter.FirstPrice.mechanism.allocation
        (update (fun j => SingleParameter.FirstPrice.uniformBid 2 (w j)) i z) i)
        (Measure.pi ν) := by
    intro i z _
    refine halloc_bdd _ (measurable_pi_iff.2 fun j => ?_) i
    rcases eq_or_ne j i with rfl | hj
    · simp only [update_self]
      exact measurable_const
    · simp only [update_of_ne hj]
      exact (SingleParameter.FirstPrice.measurable_uniformBid 2).comp (measurable_pi_apply j)
  have hpay_dev : ∀ (i : Fin 2) (z : ℝ), 0 ≤ z →
      Integrable (fun w => SingleParameter.FirstPrice.mechanism.payment
        (update (fun j => SingleParameter.FirstPrice.uniformBid 2 (w j)) i z) i)
        (Measure.pi ν) := by
    intro i z hz
    have heq : (fun w : Fin 2 → ℝ => SingleParameter.FirstPrice.mechanism.payment
          (update (fun j => SingleParameter.FirstPrice.uniformBid 2 (w j)) i z) i) =
        fun w => z * SingleParameter.FirstPrice.mechanism.allocation
          (update (fun j => SingleParameter.FirstPrice.uniformBid 2 (w j)) i z) i := by
      funext w
      simp only [SingleParameter.FirstPrice.mechanism, update_self]
    rw [heq]
    exact (halloc_dev i z hz).const_mul z
  have hpay_eq : ∀ i : Fin 2,
      Integrable (fun v => SingleParameter.FirstPrice.mechanism.payment
        (fun j => SingleParameter.FirstPrice.uniformBid 2 (v j)) i) (Measure.pi ν) := fun i => by
    simpa only [Fintype.card_fin] using
      (SingleParameter.FirstPrice.integrable_payment_uniformBid (ι := Fin 2) i)
  have hval_mul_int : ∀ (f : (Fin 2 → ℝ) → Fin 2 → ℝ), Measurable f → ∀ i,
      Integrable (fun v => v i * SingleParameter.Vickrey.allocation (f v) i) (Measure.pi ν) := by
    intro f hf i
    refine Integrable.of_bound
      ((measurable_pi_apply i).mul
        ((SingleParameter.Vickrey.measurable_allocation i).comp hf)).aestronglyMeasurable 1 ?_
    filter_upwards [hbox] with v hv
    have hv1 : |v i| ≤ 1 := by
      rw [abs_of_nonneg (hv i).1]
      exact (hv i).2
    have ha1 : |SingleParameter.Vickrey.allocation (f v) i| ≤ 1 := by
      rcases SingleParameter.Vickrey.allocation_binary (f v) i with h0 | h1
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hv1).trans ha1
  have hutil_eq : ∀ i : Fin 2,
      Integrable (fun v => SingleParameter.FirstPrice.mechanism.utility i (v i)
        (fun j => SingleParameter.FirstPrice.uniformBid 2 (v j))) (Measure.pi ν) := by
    intro i
    have hm : Measurable (fun v : Fin 2 → ℝ =>
        fun j => SingleParameter.FirstPrice.uniformBid 2 (v j)) :=
      measurable_pi_iff.2 fun j =>
        (SingleParameter.FirstPrice.measurable_uniformBid 2).comp (measurable_pi_apply j)
    exact (hval_mul_int _ hm i).sub (hpay_eq i)
  have hx_int : Integrable
      (fun v => SingleParameter.socialWelfare v (SingleParameter.Vickrey.allocation v))
      (Measure.pi ν) :=
    integrable_finsetSum _ fun i _ => hval_mul_int id measurable_id i
  exact SingleParameter.FirstPrice.integral_welfare_ge_one_sub_exp_neg_one hsupp hbn
    halloc_dev hpay_dev hutil_eq hpay_eq
    (fun v _ => SingleParameter.Vickrey.allocation_mem_singleItemFeasible v) hx_int

/-! ### 5. Second-price no-overbidding `1 / 2` witness vs. overbidding `0`-welfare witness -/

def unitVal : Fin 2 → ℝ := fun _ => 1
def asymZeroOneBid : Fin 2 → ℝ≥0 := fun i => if i = 0 then 1 else 0
def winnerOneAlloc : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1

/-- Second-price no-overbidding `1 / 2` witness vs. overbidding `0`-welfare witness. -/
theorem secondPrice_noOverbidding_and_overbidding_witnesses :
    (∃ (v : Fin 2 → ℝ) (b : Fin 2 → ℝ≥0) (x : Fin 2 → ℝ),
      0 ≤ v ∧ x ∈ SingleParameter.Vickrey.singleItemFeasible ∧
        SingleParameter.socialWelfare v x = 1 ∧
        (SingleParameter.Vickrey.mechanism.toCostGame v).IsPureNash b ∧
        SingleParameter.Vickrey.mechanism.welfare v (fun j => (b j : ℝ)) = 0) ∧
    (1 / 2 * SingleParameter.socialWelfare unitVal winnerOneAlloc ≤
      SingleParameter.Vickrey.mechanism.welfare unitVal (fun j => (asymZeroOneBid j : ℝ))) := by
  refine ⟨SingleParameter.Vickrey.exists_overbidding_isPureNash_welfare_zero, ?_⟩
  have hv : 0 ≤ unitVal := fun _ => zero_le_one
  have hx : winnerOneAlloc ∈ SingleParameter.Vickrey.singleItemFeasible := by
    refine ⟨fun i => by fin_cases i <;> simp [winnerOneAlloc], ?_⟩
    simp [winnerOneAlloc]
  have hpn : (SingleParameter.Vickrey.mechanism.toCostGame unitVal).IsPureNash asymZeroOneBid := by
    have hw0 : SingleParameter.Vickrey.Wins (fun j : Fin 2 => (asymZeroOneBid j : ℝ)) 0 := by
      intro j hj
      fin_cases j
      · exact absurd rfl hj
      · simp [asymZeroOneBid]
    have hl1 :
        SingleParameter.Vickrey.allocation (fun j : Fin 2 => (asymZeroOneBid j : ℝ)) 1 = 0 := by
      rcases SingleParameter.Vickrey.allocation_binary
          (fun j : Fin 2 => (asymZeroOneBid j : ℝ)) 1 with h0 | h1
      · exact h0
      · exact absurd ((SingleParameter.Vickrey.allocation_eq_one_iff.1 h1).unique hw0) (by decide)
    intro i z
    fin_cases i
    · have hob0 :
          SingleParameter.Vickrey.highestOtherBid
            (fun j : Fin 2 => (asymZeroOneBid j : ℝ)) 0 = 0 := by
        refine le_antisymm ?_ (SingleParameter.Vickrey.highestOtherBid_nonneg _ _)
        refine SingleParameter.Vickrey.highestOtherBid_le_iff.2 ⟨le_rfl, fun j hj => ?_⟩
        fin_cases j
        · exact absurd rfl hj
        · simp [asymZeroOneBid]
      change (SingleParameter.Vickrey.mechanism.toCostGame unitVal).cost 0 asymZeroOneBid ≤
        (SingleParameter.Vickrey.mechanism.toCostGame unitVal).cost 0 (update asymZeroOneBid 0 z)
      dsimp only [SingleParameter.Mechanism.toCostGame, SingleParameter.Mechanism.utility,
        SingleParameter.Vickrey.mechanism, unitVal]
      rw [SingleParameter.Mechanism.coe_update_nnreal asymZeroOneBid 0 z,
        SingleParameter.Vickrey.allocation_eq_one_iff.2 hw0,
        SingleParameter.Vickrey.highestOtherBid_update, hob0]
      rcases SingleParameter.Vickrey.allocation_binary
          (update (fun j : Fin 2 => (asymZeroOneBid j : ℝ)) 0 (z : ℝ)) 0 with h0 | h1
      · rw [h0]; norm_num
      · rw [h1]
    · have hob1 :
          SingleParameter.Vickrey.highestOtherBid
            (fun j : Fin 2 => (asymZeroOneBid j : ℝ)) 1 = 1 := by
        refine le_antisymm ?_ ?_
        · refine SingleParameter.Vickrey.highestOtherBid_le_iff.2 ⟨zero_le_one, fun j hj => ?_⟩
          fin_cases j
          · simp [asymZeroOneBid]
          · exact absurd rfl hj
        · have hle := SingleParameter.Vickrey.le_highestOtherBid
            (b := fun j : Fin 2 => (asymZeroOneBid j : ℝ)) (i := 1) (j := 0) (by decide)
          simpa [asymZeroOneBid] using hle
      change (SingleParameter.Vickrey.mechanism.toCostGame unitVal).cost 1 asymZeroOneBid ≤
        (SingleParameter.Vickrey.mechanism.toCostGame unitVal).cost 1 (update asymZeroOneBid 1 z)
      dsimp only [SingleParameter.Mechanism.toCostGame, SingleParameter.Mechanism.utility,
        SingleParameter.Vickrey.mechanism, unitVal]
      rw [SingleParameter.Mechanism.coe_update_nnreal asymZeroOneBid 1 z, hl1,
        SingleParameter.Vickrey.highestOtherBid_update, hob1]
      rcases SingleParameter.Vickrey.allocation_binary
          (update (fun j : Fin 2 => (asymZeroOneBid j : ℝ)) 1 (z : ℝ)) 1 with h0 | h1
      · rw [h0]
      · rw [h1]; norm_num
  have hnob : ∀ b' ∈ (Convexity.StdSimplex.single (R := ℝ) asymZeroOneBid).weights.support,
      ∀ j, (b' j : ℝ) ≤ unitVal j := by
    intro b' hb' j
    have hb_eq : b' = asymZeroOneBid := by
      by_contra hne
      rw [Convexity.StdSimplex.weights_single, Finsupp.mem_support_iff,
        Finsupp.single_eq_of_ne hne] at hb'
      exact hb' rfl
    subst hb_eq
    fin_cases j <;> simp [asymZeroOneBid, unitVal]
  have h := SingleParameter.Vickrey.welfare_ge_half_of_noOverbidding hv hx
    hpn.isCoarseCorrelatedEquilibrium hnob
  rw [Convexity.StdSimplex.weights_single, Finsupp.sum_single_index (zero_mul _), one_mul] at h
  exact h

end CslibFrontierTests.GameTheory.SmoothFramework

/-!
# Checked instances and boundary witnesses for sink equilibria and weighted polynomial congestion

Concrete non-vacuous checks for `CslibFrontier.GameTheory.Strategic.SinkEquilibrium` and
`CslibFrontier.GameTheory.Congestion.WeightedPolynomial`:

1. **Goemans–Mirrokni–Vetta `gmvGame` (Example 18.7, p. 467) — sink equilibrium without pure Nash:**
   * Confirms `gmvGame` has NO pure Nash equilibrium (`not_exists_isPureNash_gmvGame`), HAS
     nonnegative degree-`2` polynomial latencies (`hasPolynomialLatencies_gmvGame`), and admits an
     explicit 4-state sink equilibrium `gmvCycle = {![3, 0], ![3, 1], ![2, 1], ![2, 0]}` cycling
     `![3, 0] → ![3, 1] → ![2, 1] → ![2, 0] → ![3, 0]`.
   * Instantiates `exists_sinkEquilibrium_and_stationary_socialCost_le_hasPolynomialLatencies` on
     `gmvGame`, yielding a sink equilibrium `Q`, a lazy best-response policy `pol`, and a
     stationary distribution `π` supported on `Q` satisfying the explicit degree-`2` bound
     `∑ s, π s * socialCost s ≤ 2 * 3 * 13 ^ 2 * socialCost s' = 1014 * socialCost s'`.
   * Instantiates `isSmooth_of_hasPolynomialLatencies` and
     `expected_socialCost_le_succ_pow_of_hasPolynomialLatencies` on `gmvGame` (`≤ 27 * socialCost`).
2. **Weighted affine potential games (`aaeTriangleGame 1 1`) — FIP forces singleton sink
   equilibria:**
   * Confirms that `{fun _ => false}` is a sink equilibrium of `aaeTriangleGame 1 1`, every sink
     equilibrium of `aaeTriangleGame 1 1` is a pure Nash singleton
     (`isSinkEquilibrium_singleton_of_hasFIP`), and `HasAffineLatencies.hasPolynomialLatencies_one`
     bridges affine games into `WeightedPolynomial`.
3. **Cloned-strategy `gmvGame` witness separating randomized tie-breaking from deterministic
   selectors:**
   * Clones path `0` of `gmvGame` into three identical copies (`0`, `4`, `5`), yielding an 8-state
     sink equilibrium `gmvClonedSink` whose lazy uniform-over-best-responses stationary
     distribution `gmvClonedPi` (`1/4` on `![3, 1]`, `![2, 1]` and `1/12` on the six cloned states)
     satisfies the `1014 * socialCost` bound via
     `expected_socialCost_le_of_isBestResponseKernelStationary_hasPolynomialLatencies` and
     `forall_isSinkEquilibrium_exists_stationary_socialCost_le_hasPolynomialLatencies`, while NO
     deterministic selector `br` can make `gmvClonedPi` stationary.
4. **Zero-player (`Fin 0`) transition-matrix boundary witness:**
   * Confirms `bestResponseKernelMatrix_of_isEmpty` produces the identity matrix `1`, row-stochastic
     and stationary on the unique empty profile, and instantiates the universal sink-equilibrium
     bound on the empty game.
-/


namespace CslibFrontierTests.GameTheory.SinkAndWeightedPolynomial

open Cslib.GameTheory Cslib.GameTheory.WeightedCongestionGame Finset
open scoped Matrix

/-! ### 1. Goemans–Mirrokni–Vetta `gmvGame`: 4-state sink equilibrium and degree-2 PoA -/

private lemma gmvLoad_eval (s : Fin 2 → Fin 4) (e : Fin 6) :
    gmvGame.load s e =
      (if e ∈ gmvPaths (s 0) then 1 else 0) + (if e ∈ gmvPaths (s 1) then 2 else 0) := by
  have h1 : (univ.erase (0 : Fin 2)) = {1} := rfl
  rw [gmvGame.load_eq_ite_add_erase s 0 e, h1]
  simp [gmvGame]

/-- The 4-state best-response sink cycle of `gmvGame`:
`![3, 0] → ![3, 1] → ![2, 1] → ![2, 0] → ![3, 0]`. -/
def gmvCycle : Set (Fin 2 → Fin 4) :=
  {![3, 0], ![3, 1], ![2, 1], ![2, 0]}

/-- Explicit verification that `gmvCycle` is a **4-state sink equilibrium** of `gmvGame`
(while `gmvGame` has no pure Nash equilibrium). -/
theorem isSinkEquilibrium_gmvCycle : gmvGame.toCostGame.IsSinkEquilibrium gmvCycle := by
  have hstep : ∀ {u v : Fin 2 → Fin 4} (i : Fin 2) (a : Fin 4),
      v = Function.update u i a →
      (∀ b : Fin 4, gmvGame.toCostGame.cost i (Function.update u i a) ≤
        gmvGame.toCostGame.cost i (Function.update u i b)) →
      gmvGame.toCostGame.cost i (Function.update u i a) < gmvGame.toCostGame.cost i u →
      Relation.ReflTransGen gmvGame.toCostGame.BestResponseStep u v :=
    fun i a hv hbr hlt => .single ⟨i, a, hv, hbr, hv ▸ hlt⟩
  have h12 : Relation.ReflTransGen gmvGame.toCostGame.BestResponseStep ![3, 0] ![3, 1] :=
    hstep 1 1 (by decide)
      (fun b => by
        fin_cases b <;> simp only [toCostGame_cost, unitCost, gmvLoad_eval] <;>
          norm_num [gmvGame, gmvPaths, gmvLatency, Function.update, Fin.isValue])
      (by
        simp only [toCostGame_cost, unitCost, gmvLoad_eval]
        norm_num [gmvGame, gmvPaths, gmvLatency, Function.update, Fin.isValue])
  have h23 : Relation.ReflTransGen gmvGame.toCostGame.BestResponseStep ![3, 1] ![2, 1] :=
    hstep 0 2 (by decide)
      (fun b => by
        fin_cases b <;> simp only [toCostGame_cost, unitCost, gmvLoad_eval] <;>
          norm_num [gmvGame, gmvPaths, gmvLatency, Function.update, Fin.isValue])
      (by
        simp only [toCostGame_cost, unitCost, gmvLoad_eval]
        norm_num [gmvGame, gmvPaths, gmvLatency, Function.update, Fin.isValue])
  have h34 : Relation.ReflTransGen gmvGame.toCostGame.BestResponseStep ![2, 1] ![2, 0] :=
    hstep 1 0 (by decide)
      (fun b => by
        fin_cases b <;> simp only [toCostGame_cost, unitCost, gmvLoad_eval] <;>
          norm_num [gmvGame, gmvPaths, gmvLatency, Function.update, Fin.isValue])
      (by
        simp only [toCostGame_cost, unitCost, gmvLoad_eval]
        norm_num [gmvGame, gmvPaths, gmvLatency, Function.update, Fin.isValue])
  have h41 : Relation.ReflTransGen gmvGame.toCostGame.BestResponseStep ![2, 0] ![3, 0] :=
    hstep 0 3 (by decide)
      (fun b => by
        fin_cases b <;> simp only [toCostGame_cost, unitCost, gmvLoad_eval] <;>
          norm_num [gmvGame, gmvPaths, gmvLatency, Function.update, Fin.isValue])
      (by
        simp only [toCostGame_cost, unitCost, gmvLoad_eval]
        norm_num [gmvGame, gmvPaths, gmvLatency, Function.update, Fin.isValue])
  refine ⟨⟨![3, 0], by simp [gmvCycle]⟩, ?_, ?_⟩
  · intro u v hu ⟨i, a, hv, _, hlt⟩
    subst hv
    simp only [gmvCycle, Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
    rcases hu with rfl | rfl | rfl | rfl <;> fin_cases i <;> fin_cases a <;>
      first
      | (left; decide)
      | (right; left; decide)
      | (right; right; left; decide)
      | (right; right; right; decide)
      | (exfalso
         simp only [toCostGame_cost, unitCost, gmvLoad_eval] at hlt
         norm_num [gmvGame, gmvPaths, gmvLatency, Function.update, Fin.isValue] at hlt)
  · intro u v hu hv
    simp only [gmvCycle, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    · exact .refl
    · exact h12
    · exact h12.trans h23
    · exact (h12.trans h23).trans h34
    · exact (h23.trans h34).trans h41
    · exact .refl
    · exact h23
    · exact h23.trans h34
    · exact h34.trans h41
    · exact (h34.trans h41).trans h12
    · exact .refl
    · exact h34
    · exact h41
    · exact h41.trans h12
    · exact (h41.trans h12).trans h23
    · exact .refl

/-- End-to-end instantiation of `WeightedPolynomial` on `gmvGame` (no pure Nash equilibrium,
degree-`2` polynomial latencies, guaranteed sink-equilibrium stationary distribution with bounded
expected social cost, and degree-`2` `(λ_2, μ_2)`-smoothness for CCE). -/
theorem gmvGame_weightedPolynomial_checked :
    (¬ ∃ s, gmvGame.toCostGame.IsPureNash s) ∧
    gmvGame.HasPolynomialLatencies 2 ∧
    (∃ (pol : gmvGame.toCostGame.BestResponsePolicy) (π : (Fin 2 → Fin 4) → ℝ),
      CostGame.IsBestResponseStationary pol.choose π ∧
      (∀ s, s ∉ gmvCycle → π s = 0) ∧
      ∀ s', ∑ s, π s * gmvGame.toCostGame.socialCost s ≤
        1014 * gmvGame.toCostGame.socialCost s') ∧
    (∀ (σ : Convexity.StdSimplex ℝ (Fin 2 → Fin 4)),
      gmvGame.toCostGame.IsCoarseCorrelatedEquilibrium σ →
      ∀ s', σ.weights.sum (fun s w => w * gmvGame.toCostGame.socialCost s) ≤
        27 * gmvGame.toCostGame.socialCost s') := by
  have hw : ∀ i : Fin 2, 0 ≤ gmvGame.weight i := fun i => (gmvGame_weight_pos i).le
  obtain ⟨pol⟩ := gmvGame.toCostGame.exists_bestResponsePolicy
  obtain ⟨π, hπ, hsupp⟩ :=
    gmvGame.toCostGame.exists_isBestResponseStationary_supported pol isSinkEquilibrium_gmvCycle
  refine ⟨not_exists_isPureNash_gmvGame, hasPolynomialLatencies_gmvGame,
    ⟨pol, π, hπ, hsupp, fun s' => ?_⟩, fun σ hσ s' => ?_⟩
  · have hb := expected_socialCost_le_of_isBestResponseStationary_hasPolynomialLatencies
      (d := 2) hw hasPolynomialLatencies_gmvGame pol.isBestResponse hπ s'
    norm_num at hb
    exact hb
  · have hb := expected_socialCost_le_succ_pow_of_hasPolynomialLatencies
      (d := 2) (by decide) hw hasPolynomialLatencies_gmvGame hσ s'
    norm_num at hb
    exact hb

/-! ### 2. Potential games (`aaeTriangleGame 1 1`): FIP implies singleton sink equilibria -/

/-- Under the FIP of `aaeTriangleGame 1 1`, `{fun _ => false}` is a sink equilibrium, every sink
equilibrium is a pure Nash singleton, and `HasAffineLatencies` embeds into
`HasPolynomialLatencies 1`. -/
theorem aaeTriangle_fip_sink_and_poly_checked :
    (aaeTriangleGame 1 1).HasPolynomialLatencies 1 ∧
    (aaeTriangleGame 1 1).toCostGame.IsSinkEquilibrium {fun _ => false} ∧
    (∀ Q, (aaeTriangleGame 1 1).toCostGame.IsSinkEquilibrium Q →
      ∃ s, Q = {s} ∧ (aaeTriangleGame 1 1).toCostGame.IsPureNash s) := by
  have hAff := hasAffineLatencies_aaeTriangleGame 1 1
  obtain ⟨_, hFalse, _, _⟩ := aaeTriangleGame_unweighted_five_halves
  refine ⟨hAff.hasPolynomialLatencies_one,
    ((aaeTriangleGame 1 1).toCostGame.isPureNash_iff_isSinkEquilibrium_singleton
      (fun _ => false)).1 hFalse,
    fun Q hQ => CostGame.isSinkEquilibrium_singleton_of_hasFIP hAff.hasFIP hQ⟩

/-! ### 3. Cloned-`gmvGame` witness: randomized tie-breaking vs. deterministic selectors -/

/-- Six-strategy clone of `gmvPaths`: strategies `0`, `4`, and `5` share `gmvPaths 0 = {0, 2}`,
creating a three-way best-response tie for player `1` at `![2, 1]`. -/
def gmvClonedPaths : Fin 6 → Finset (Fin 6)
  | 0 => gmvPaths 0
  | 1 => gmvPaths 1
  | 2 => gmvPaths 2
  | 3 => gmvPaths 3
  | 4 => gmvPaths 0
  | 5 => gmvPaths 0

/-- Weighted degree-2 polynomial congestion game cloning strategy `0` of `gmvGame` three times. -/
def gmvClonedGame : WeightedCongestionGame (Fin 2) (fun _ => Fin 6) (Fin 6) where
  resources _ := gmvClonedPaths
  weight i := if i = 0 then 1 else 2
  latency := gmvLatency

private lemma gmvClonedLoad_eval (s : Fin 2 → Fin 6) (e : Fin 6) :
    gmvClonedGame.load s e =
      (if e ∈ gmvClonedPaths (s 0) then 1 else 0) +
        (if e ∈ gmvClonedPaths (s 1) then 2 else 0) := by
  have h1 : (univ.erase (0 : Fin 2)) = {1} := rfl
  rw [gmvClonedGame.load_eq_ite_add_erase s 0 e, h1]
  simp [gmvClonedGame]

/-- The 8-state sink equilibrium of `gmvClonedGame`: `{![3, 1], ![2, 1]}` plus the three cloned
branches `![2, 0x] → ![3, 0x]` for `0x ∈ {0, 4, 5}`. -/
def gmvClonedSink : Set (Fin 2 → Fin 6) :=
  {![3, 1], ![2, 1], ![2, 0], ![2, 4], ![2, 5], ![3, 0], ![3, 4], ![3, 5]}

/-- Stationary distribution of the lazy uniform best-response Markov chain on `gmvClonedSink`:
mass `1/4` on `![3, 1]` and `![2, 1]`, and `1/12` on each of the six cloned profiles. -/
noncomputable def gmvClonedPi (s : Fin 2 → Fin 6) : ℝ :=
  if s = ![3, 1] ∨ s = ![2, 1] then 1 / 4
  else if s = ![2, 0] ∨ s = ![2, 4] ∨ s = ![2, 5] ∨
      s = ![3, 0] ∨ s = ![3, 4] ∨ s = ![3, 5] then 1 / 12
  else 0

theorem hasPolynomialLatencies_gmvClonedGame : gmvClonedGame.HasPolynomialLatencies 2 := by
  obtain ⟨c, hc, hl⟩ := hasPolynomialLatencies_gmvGame
  exact ⟨c, hc, hl⟩

private lemma gmvCloned_isBestResponse_21_one (a : Fin 6) :
    gmvClonedGame.toCostGame.IsBestResponse 1 ![2, 1] a ↔ a = 0 ∨ a = 4 ∨ a = 5 := by
  fin_cases a <;>
  · refine ⟨fun h => ?_, fun h b => ?_⟩
    · first
      | decide
      | (have hle := h 0
         simp only [toCostGame_cost, unitCost, gmvClonedLoad_eval] at hle
         norm_num [gmvClonedGame, gmvClonedPaths, gmvPaths, gmvLatency, Function.update,
           Fin.isValue] at hle)
    · first
      | exact absurd h (by decide)
      | (fin_cases b <;> simp only [toCostGame_cost, unitCost, gmvClonedLoad_eval] <;>
         norm_num [gmvClonedGame, gmvClonedPaths, gmvPaths, gmvLatency, Function.update,
           Fin.isValue])

private lemma gmvCloned_step {u v : Fin 2 → Fin 6} (i : Fin 2) (a : Fin 6)
    (hv : v = Function.update u i a)
    (hbr : gmvClonedGame.toCostGame.IsBestResponse i u a)
    (hlt : gmvClonedGame.toCostGame.cost i (Function.update u i a) <
      gmvClonedGame.toCostGame.cost i u) :
    Relation.ReflTransGen gmvClonedGame.toCostGame.BestResponseStep u v :=
  .single ⟨i, a, hv, hbr, hv ▸ hlt⟩

private lemma gmvClonedPaths_clone {x : Fin 6} (hx : x = 0 ∨ x = 4 ∨ x = 5) :
    gmvClonedPaths x = gmvPaths 0 := by
  rcases hx with rfl | rfl | rfl <;> rfl

private lemma gmvCloned_cost_clone {a x : Fin 6} (hx : x = 0 ∨ x = 4 ∨ x = 5) (i : Fin 2) :
    gmvClonedGame.toCostGame.cost i ![a, x] = gmvClonedGame.toCostGame.cost i ![a, 0] := by
  simp only [toCostGame_cost, unitCost, gmvClonedLoad_eval]
  fin_cases i <;>
    simp only [gmvClonedGame, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, gmvClonedPaths_clone hx] <;>
    rfl

private lemma gmvCloned_update_zero (a b c : Fin 6) :
    Function.update (![a, b] : Fin 2 → Fin 6) 0 c = ![c, b] := by
  ext i
  fin_cases i <;> rfl

private lemma gmvCloned_update_one (a b c : Fin 6) :
    Function.update (![a, b] : Fin 2 → Fin 6) 1 c = ![a, c] := by
  ext i
  fin_cases i <;> rfl

private lemma gmvCloned_isBestResponse_clone {a x b : Fin 6}
    (hx : x = 0 ∨ x = 4 ∨ x = 5) (i : Fin 2) :
    gmvClonedGame.toCostGame.IsBestResponse i ![a, x] b ↔
      gmvClonedGame.toCostGame.IsBestResponse i ![a, 0] b := by
  fin_cases i
  · simp only [CostGame.IsBestResponse, Fin.zero_eta, gmvCloned_update_zero,
      gmvCloned_cost_clone hx]
  · simp only [CostGame.IsBestResponse, Fin.mk_one, gmvCloned_update_one]

private lemma gmvCloned_core_br :
    (∀ c, gmvClonedGame.toCostGame.IsBestResponse 0 ![3, 1] c ↔ c = 2) ∧
    gmvClonedGame.toCostGame.IsBestResponse 1 ![3, 1] 1 ∧
    gmvClonedGame.toCostGame.IsBestResponse 0 ![2, 1] 2 ∧
    (∀ c, gmvClonedGame.toCostGame.IsBestResponse 0 ![2, 0] c ↔ c = 3) ∧
    (∀ c, c = 0 ∨ c = 4 ∨ c = 5 → gmvClonedGame.toCostGame.IsBestResponse 1 ![2, 0] c) ∧
    gmvClonedGame.toCostGame.IsBestResponse 0 ![3, 0] 3 ∧
    (∀ c, gmvClonedGame.toCostGame.IsBestResponse 1 ![3, 0] c ↔ c = 1) := by
  have huniq (s : Fin 2 → Fin 6) (i : Fin 2) (a₀ : Fin 6)
      (hbr : gmvClonedGame.toCostGame.IsBestResponse i s a₀)
      (hlt : ∀ c, c ≠ a₀ → gmvClonedGame.toCostGame.cost i (Function.update s i a₀) <
        gmvClonedGame.toCostGame.cost i (Function.update s i c)) :
      ∀ c, gmvClonedGame.toCostGame.IsBestResponse i s c ↔ c = a₀ := fun c =>
    ⟨fun hc => by_contra fun hne => (hlt c hne).not_ge (hc a₀), fun heq => heq ▸ hbr⟩
  refine ⟨huniq ![3, 1] 0 2 (fun b => ?_) (fun c hc => ?_), fun b => ?_, fun b => ?_,
    huniq ![2, 0] 0 3 (fun b => ?_) (fun c hc => ?_), fun c hc b => ?_, fun b => ?_,
    huniq ![3, 0] 1 1 (fun b => ?_) (fun c hc => ?_)⟩
  · fin_cases b <;> simp only [toCostGame_cost, unitCost, gmvClonedLoad_eval] <;>
      norm_num [gmvClonedGame, gmvClonedPaths, gmvPaths, gmvLatency, Function.update, Fin.isValue]
  · fin_cases c <;>
      first
      | exact absurd rfl hc
      | (simp only [toCostGame_cost, unitCost, gmvClonedLoad_eval]
         norm_num [gmvClonedGame, gmvClonedPaths, gmvPaths, gmvLatency, Function.update,
           Fin.isValue])
  · fin_cases b <;> simp only [toCostGame_cost, unitCost, gmvClonedLoad_eval] <;>
      norm_num [gmvClonedGame, gmvClonedPaths, gmvPaths, gmvLatency, Function.update, Fin.isValue]
  · fin_cases b <;> simp only [toCostGame_cost, unitCost, gmvClonedLoad_eval] <;>
      norm_num [gmvClonedGame, gmvClonedPaths, gmvPaths, gmvLatency, Function.update, Fin.isValue]
  · fin_cases b <;> simp only [toCostGame_cost, unitCost, gmvClonedLoad_eval] <;>
      norm_num [gmvClonedGame, gmvClonedPaths, gmvPaths, gmvLatency, Function.update, Fin.isValue]
  · fin_cases c <;>
      first
      | exact absurd rfl hc
      | (simp only [toCostGame_cost, unitCost, gmvClonedLoad_eval]
         norm_num [gmvClonedGame, gmvClonedPaths, gmvPaths, gmvLatency, Function.update,
           Fin.isValue])
  · rcases hc with rfl | rfl | rfl <;> fin_cases b <;>
      simp only [toCostGame_cost, unitCost, gmvClonedLoad_eval] <;>
      norm_num [gmvClonedGame, gmvClonedPaths, gmvPaths, gmvLatency, Function.update, Fin.isValue]
  · fin_cases b <;> simp only [toCostGame_cost, unitCost, gmvClonedLoad_eval] <;>
      norm_num [gmvClonedGame, gmvClonedPaths, gmvPaths, gmvLatency, Function.update, Fin.isValue]
  · fin_cases b <;> simp only [toCostGame_cost, unitCost, gmvClonedLoad_eval] <;>
      norm_num [gmvClonedGame, gmvClonedPaths, gmvPaths, gmvLatency, Function.update, Fin.isValue]
  · fin_cases c <;>
      first
      | exact absurd rfl hc
      | (simp only [toCostGame_cost, unitCost, gmvClonedLoad_eval]
         norm_num [gmvClonedGame, gmvClonedPaths, gmvPaths, gmvLatency, Function.update,
           Fin.isValue])

private lemma gmvCloned_cycle_steps (x : Fin 6) (hx : x = 0 ∨ x = 4 ∨ x = 5) :
    Relation.ReflTransGen gmvClonedGame.toCostGame.BestResponseStep ![3, 1] ![2, 1] ∧
    Relation.ReflTransGen gmvClonedGame.toCostGame.BestResponseStep ![2, 1] ![2, x] ∧
    Relation.ReflTransGen gmvClonedGame.toCostGame.BestResponseStep ![2, x] ![3, x] ∧
    Relation.ReflTransGen gmvClonedGame.toCostGame.BestResponseStep ![3, x] ![3, 1] := by
  obtain ⟨h31_0, -, -, h20_0, -, -, h30_1⟩ := gmvCloned_core_br
  refine ⟨gmvCloned_step 0 2 (by decide) ((h31_0 2).2 rfl) ?_,
    gmvCloned_step 1 x (gmvCloned_update_one 2 1 x).symm ((gmvCloned_isBestResponse_21_one x).2 hx)
      ?_,
    gmvCloned_step 0 3 (gmvCloned_update_zero 2 x 3).symm
      ((gmvCloned_isBestResponse_clone hx 0).2 ((h20_0 3).2 rfl)) ?_,
    gmvCloned_step 1 1 (gmvCloned_update_one 3 x 1).symm
      ((gmvCloned_isBestResponse_clone hx 1).2 ((h30_1 1).2 rfl)) ?_⟩
  · simp only [toCostGame_cost, unitCost, gmvClonedLoad_eval]
    norm_num [gmvClonedGame, gmvClonedPaths, gmvPaths, gmvLatency, Function.update, Fin.isValue]
  · rw [gmvCloned_update_one, gmvCloned_cost_clone hx]
    simp only [toCostGame_cost, unitCost, gmvClonedLoad_eval]
    norm_num [gmvClonedGame, gmvClonedPaths, gmvPaths, gmvLatency, Fin.isValue]
  · rw [gmvCloned_update_zero, gmvCloned_cost_clone hx, gmvCloned_cost_clone hx]
    simp only [toCostGame_cost, unitCost, gmvClonedLoad_eval]
    norm_num [gmvClonedGame, gmvClonedPaths, gmvPaths, gmvLatency, Fin.isValue]
  · rw [gmvCloned_update_one, gmvCloned_cost_clone hx]
    simp only [toCostGame_cost, unitCost, gmvClonedLoad_eval]
    norm_num [gmvClonedGame, gmvClonedPaths, gmvPaths, gmvLatency, Fin.isValue]

/-- `gmvClonedSink` is an 8-state sink equilibrium of `gmvClonedGame`. -/
theorem isSinkEquilibrium_gmvClonedSink :
    gmvClonedGame.toCostGame.IsSinkEquilibrium gmvClonedSink := by
  obtain ⟨h31_21, h21_20, h20_30, h30_31⟩ := gmvCloned_cycle_steps 0 (Or.inl rfl)
  obtain ⟨_, h21_24, h24_34, h34_31⟩ := gmvCloned_cycle_steps 4 (Or.inr (Or.inl rfl))
  obtain ⟨_, h21_25, h25_35, h35_31⟩ := gmvCloned_cycle_steps 5 (Or.inr (Or.inr rfl))
  have hfrom : ∀ v ∈ gmvClonedSink,
      Relation.ReflTransGen gmvClonedGame.toCostGame.BestResponseStep ![2, 1] v := by
    intro v hv
    simp only [gmvClonedSink, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (h21_20.trans h20_30).trans h30_31
    · exact .refl
    · exact h21_20
    · exact h21_24
    · exact h21_25
    · exact h21_20.trans h20_30
    · exact h21_24.trans h24_34
    · exact h21_25.trans h25_35
  have hto : ∀ u ∈ gmvClonedSink,
      Relation.ReflTransGen gmvClonedGame.toCostGame.BestResponseStep u ![2, 1] := by
    intro u hu
    simp only [gmvClonedSink, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h31_21
    · exact .refl
    · exact (h20_30.trans h30_31).trans h31_21
    · exact (h24_34.trans h34_31).trans h31_21
    · exact (h25_35.trans h35_31).trans h31_21
    · exact h30_31.trans h31_21
    · exact h34_31.trans h31_21
    · exact h35_31.trans h31_21
  refine ⟨⟨![2, 1], by simp [gmvClonedSink]⟩, ?_, fun u v hu hv => (hto u hu).trans (hfrom v hv)⟩
  intro u v hu ⟨i, a, hv, _, hlt⟩
  subst hv
  simp only [gmvClonedSink, Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;> fin_cases a <;>
    first
    | decide
    | (exfalso
       simp only [toCostGame_cost, unitCost, gmvClonedLoad_eval] at hlt
       norm_num [gmvClonedGame, gmvClonedPaths, gmvPaths, gmvLatency, Function.update,
         Fin.isValue] at hlt)

private lemma gmvCloned_lazy_of_br_set (s : Fin 2 → Fin 6) (i : Fin 2) (B : Finset (Fin 6))
    (hB : ∀ a, gmvClonedGame.toCostGame.IsBestResponse i s a ↔ a ∈ B) (a : Fin 6) :
    CostGame.lazyUniformBestResponseKernel gmvClonedGame.toCostGame s i a =
      if s i ∈ B then (if a = s i then 1 else 0)
      else if a ∈ B then (1 : ℝ) / B.card else 0 := by
  classical
  simp only [CostGame.lazyUniformBestResponseKernel, hB, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  split_ifs <;> rfl

private lemma gmvCloned_sink_kernels (x : Fin 6) (hx : x = 0 ∨ x = 4 ∨ x = 5) :
    (∀ a, CostGame.lazyUniformBestResponseKernel gmvClonedGame.toCostGame ![3, 1] 0 a =
      if a = 2 then 1 else 0) ∧
    (∀ a, CostGame.lazyUniformBestResponseKernel gmvClonedGame.toCostGame ![3, 1] 1 a =
      if a = 1 then 1 else 0) ∧
    (∀ a, CostGame.lazyUniformBestResponseKernel gmvClonedGame.toCostGame ![2, 1] 0 a =
      if a = 2 then 1 else 0) ∧
    (∀ a, CostGame.lazyUniformBestResponseKernel gmvClonedGame.toCostGame ![2, 1] 1 a =
      if a ∈ ({0, 4, 5} : Finset (Fin 6)) then 1 / 3 else 0) ∧
    (∀ a, CostGame.lazyUniformBestResponseKernel gmvClonedGame.toCostGame ![2, x] 0 a =
      if a = 3 then 1 else 0) ∧
    (∀ a, CostGame.lazyUniformBestResponseKernel gmvClonedGame.toCostGame ![2, x] 1 a =
      if a = x then 1 else 0) ∧
    (∀ a, CostGame.lazyUniformBestResponseKernel gmvClonedGame.toCostGame ![3, x] 0 a =
      if a = 3 then 1 else 0) ∧
    (∀ a, CostGame.lazyUniformBestResponseKernel gmvClonedGame.toCostGame ![3, x] 1 a =
      if a = 1 then 1 else 0) := by
  obtain ⟨h31_0, h31_1, h21_0, h20_0, h20_1, h30_0, h30_1⟩ := gmvCloned_core_br
  have hstay (s : Fin 2 → Fin 6) (i : Fin 2)
      (h : gmvClonedGame.toCostGame.IsBestResponse i s (s i)) (a : Fin 6) :
      CostGame.lazyUniformBestResponseKernel gmvClonedGame.toCostGame s i a =
        if a = s i then 1 else 0 := by
    simp only [CostGame.lazyUniformBestResponseKernel, h, ↓reduceIte]
    split_ifs <;> rfl
  have huniq (s : Fin 2 → Fin 6) (i : Fin 2) (a₀ : Fin 6) (hneq : s i ≠ a₀)
      (hB : ∀ c, gmvClonedGame.toCostGame.IsBestResponse i s c ↔ c = a₀) (a : Fin 6) :
      CostGame.lazyUniformBestResponseKernel gmvClonedGame.toCostGame s i a =
        if a = a₀ then 1 else 0 := by
    rw [gmvCloned_lazy_of_br_set s i {a₀} (by simpa only [mem_singleton] using hB)]
    simp [hneq]
  refine ⟨huniq ![3, 1] 0 2 (by decide) h31_0, hstay ![3, 1] 1 h31_1, hstay ![2, 1] 0 h21_0,
    fun a => ?_,
    huniq ![2, x] 0 3 (by simp) fun c => (gmvCloned_isBestResponse_clone hx 0).trans (h20_0 c),
    hstay ![2, x] 1 ((gmvCloned_isBestResponse_clone hx 1).2 (h20_1 x hx)),
    hstay ![3, x] 0 ((gmvCloned_isBestResponse_clone hx 0).2 h30_0),
    huniq ![3, x] 1 1 (by rcases hx with rfl | rfl | rfl <;> decide) fun c =>
      (gmvCloned_isBestResponse_clone hx 1).trans (h30_1 c)⟩
  rw [gmvCloned_lazy_of_br_set ![2, 1] 1 {0, 4, 5}
    (fun c => (gmvCloned_isBestResponse_21_one c).trans (by simp))]
  norm_num

/-- `gmvClonedPi` is stationary for the canonical lazy uniform best-response kernel on
`gmvClonedGame`. -/
theorem gmvClonedPi_isBestResponseKernelStationary :
    CostGame.IsBestResponseKernelStationary
      (CostGame.lazyUniformBestResponseKernel gmvClonedGame.toCostGame) gmvClonedPi := by
  classical
  let S8 : Finset (Fin 2 → Fin 6) :=
    {![3, 1], ![2, 1], ![2, 0], ![2, 4], ![2, 5], ![3, 0], ![3, 4], ![3, 5]}
  have hzero : ∀ s ∉ S8, gmvClonedPi s = 0 := fun s hs => by
    simp only [S8, mem_insert, mem_singleton, not_or] at hs
    rcases hs with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    simp only [gmvClonedPi, h1, h2, h3, h4, h5, h6, h7, h8, or_self, ↓reduceIte]
  have hsum8 (f : (Fin 2 → Fin 6) → ℝ) (hf : ∀ s ∉ S8, f s = 0) :
      ∑ s, f s = f ![3, 1] + (f ![2, 1] + (f ![2, 0] + (f ![2, 4] + (f ![2, 5] +
        (f ![3, 0] + (f ![3, 4] + f ![3, 5])))))) := by
    rw [← Finset.sum_subset (subset_univ S8) fun s _ hs => hf s hs]
    dsimp only [S8]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
  refine ⟨isMixedStrategy_iff.2 ⟨fun s => ?_, ?_⟩, funext fun t => ?_⟩
  · unfold gmvClonedPi
    split_ifs <;> norm_num
  · rw [hsum8 _ hzero]
    norm_num [gmvClonedPi]
  · simp only [Matrix.vecMul, dotProduct]
    rw [hsum8 _ fun s hs => by rw [hzero s hs, zero_mul]]
    obtain ⟨h31_0, h31_1, h21_0, h21_1, h20_0, h20_1, h30_0, h30_1⟩ :=
      gmvCloned_sink_kernels 0 (Or.inl rfl)
    obtain ⟨-, -, -, -, h24_0, h24_1, h34_0, h34_1⟩ :=
      gmvCloned_sink_kernels 4 (Or.inr (Or.inl rfl))
    obtain ⟨-, -, -, -, h25_0, h25_1, h35_0, h35_1⟩ :=
      gmvCloned_sink_kernels 5 (Or.inr (Or.inr rfl))
    have ht_eq : t = ![t 0, t 1] := by
      ext i
      fin_cases i <;> rfl
    rw [ht_eq]
    generalize t 0 = a
    generalize t 1 = b
    simp only [CostGame.bestResponseKernelMatrix_apply, Fintype.card_fin, Nat.cast_ofNat,
      Fin.sum_univ_two, sum_filter, Fin.sum_univ_six,
      h31_0, h31_1, h21_0, h21_1, h20_0, h20_1, h30_0, h30_1,
      h24_0, h24_1, h34_0, h34_1, h25_0, h25_1, h35_0, h35_1,
      gmvCloned_update_zero, gmvCloned_update_one]
    simp only [Fin.isValue, Fin.reduceEq, mem_insert, mem_singleton, or_false, or_true,
      ↓reduceIte, ite_self, add_zero, zero_add]
    fin_cases a <;> fin_cases b <;> norm_num [gmvClonedPi]

/-- **No deterministic best-response selector `br` can make `gmvClonedPi` stationary**: at
`![2, 1]`, any deterministic selector chooses one clone `a ∈ {0, 4, 5}`, sending mass at least
`(1/4) * (1/2) = 1/8 > 1/12 = gmvClonedPi ![2, a]` into `![2, a]`. -/
theorem gmvClonedPi_not_deterministic_stationary (br : (Fin 2 → Fin 6) → Fin 2 → Fin 6)
    (hbr : ∀ s i, gmvClonedGame.toCostGame.IsBestResponse i s (br s i)) :
    ¬ CostGame.IsBestResponseStationary br gmvClonedPi := by
  classical
  intro hstat
  set a : Fin 6 := br ![2, 1] 1
  have ha_mem : a = 0 ∨ a = 4 ∨ a = 5 := (gmvCloned_isBestResponse_21_one a).1 (hbr ![2, 1] 1)
  set t : Fin 2 → Fin 6 := Function.update ![2, 1] 1 a
  have ht_pi : gmvClonedPi t = 1 / 12 := by
    rcases ha_mem with ha | ha | ha <;>
      simp only [t, ha, show Function.update (![2, 1] : Fin 2 → Fin 6) 1 0 = ![2, 0] by decide,
        show Function.update (![2, 1] : Fin 2 → Fin 6) 1 4 = ![2, 4] by decide,
        show Function.update (![2, 1] : Fin 2 → Fin 6) 1 5 = ![2, 5] by decide, gmvClonedPi] <;>
      norm_num
  have hmat_ge : (1 / 2 : ℝ) ≤ CostGame.bestResponseMatrix br ![2, 1] t := by
    rw [CostGame.bestResponseMatrix_apply]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    refine (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).2 ?_
    refine Nat.one_le_cast.2 (Finset.card_pos.2 ⟨(1 : Fin 2), ?_⟩)
    simp only [mem_filter, mem_univ, true_and]
    rfl
  have hvec_ge : (1 / 8 : ℝ) ≤ (gmvClonedPi ᵥ* CostGame.bestResponseMatrix br) t := by
    have hle : gmvClonedPi ![2, 1] * CostGame.bestResponseMatrix br ![2, 1] t ≤
        ∑ s : Fin 2 → Fin 6, gmvClonedPi s * CostGame.bestResponseMatrix br s t :=
      single_le_sum (fun s _ => mul_nonneg (hstat.isMixedStrategy.nonneg s)
        (Matrix.nonneg_of_mem_rowStochastic (i := s) (j := t)
          (CostGame.bestResponseMatrix_mem_rowStochastic br)))
        (mem_univ ![2, 1])
    have h21 : gmvClonedPi ![2, 1] = 1 / 4 := by norm_num [gmvClonedPi]
    calc (1 / 8 : ℝ) = (1 / 4) * (1 / 2) := by norm_num
      _ ≤ gmvClonedPi ![2, 1] * CostGame.bestResponseMatrix br ![2, 1] t := by
          rw [h21]
          linarith
      _ ≤ (gmvClonedPi ᵥ* CostGame.bestResponseMatrix br) t := hle
  have hstat_t : (gmvClonedPi ᵥ* CostGame.bestResponseMatrix br) t = gmvClonedPi t :=
    congrFun hstat.stationary t
  linarith

/-- End-to-end check on `gmvClonedGame`: `gmvClonedPi` is stationary for the lazy uniform kernel
and satisfies the `1014 * socialCost` bound, no deterministic selector makes `gmvClonedPi`
stationary, and `forall_isSinkEquilibrium_exists_stationary_socialCost_le_hasPolynomialLatencies`
applies directly to `gmvClonedSink`. -/
theorem gmvClonedGame_randomized_vs_deterministic_checked :
    (∀ s', ∑ s, gmvClonedPi s * gmvClonedGame.toCostGame.socialCost s ≤
      1014 * gmvClonedGame.toCostGame.socialCost s') ∧
    (∀ br, (∀ s i, gmvClonedGame.toCostGame.IsBestResponse i s (br s i)) →
      ¬ CostGame.IsBestResponseStationary br gmvClonedPi) ∧
    (∃ π : (Fin 2 → Fin 6) → ℝ,
      CostGame.IsBestResponseKernelStationary
        (CostGame.lazyUniformBestResponseKernel gmvClonedGame.toCostGame) π ∧
      (∀ s, s ∉ gmvClonedSink → π s = 0) ∧
      ∀ s', ∑ s, π s * gmvClonedGame.toCostGame.socialCost s ≤
        1014 * gmvClonedGame.toCostGame.socialCost s') := by
  have hw : ∀ i : Fin 2, 0 ≤ gmvClonedGame.weight i := fun i => by
    fin_cases i <;> norm_num [gmvClonedGame]
  obtain ⟨π, hπ, hsupp, hpoa⟩ :=
    forall_isSinkEquilibrium_exists_stationary_socialCost_le_hasPolynomialLatencies
      (d := 2) hw hasPolynomialLatencies_gmvClonedGame isSinkEquilibrium_gmvClonedSink
  refine ⟨fun s' => ?_, gmvClonedPi_not_deterministic_stationary, π, hπ, hsupp, fun s' => ?_⟩
  · have hb := expected_socialCost_le_of_isBestResponseKernelStationary_hasPolynomialLatencies
      (d := 2) hw hasPolynomialLatencies_gmvClonedGame
      gmvClonedGame.toCostGame.isLazyBestResponseKernel_lazyUniform.toIsBestResponseKernel
      gmvClonedPi_isBestResponseKernelStationary s'
    norm_num at hb
    exact hb
  · have hb := hpoa s'
    norm_num at hb
    exact hb

/-! ### 4. Zero-player (`Fin 0`) transition-matrix boundary witness -/

/-- Empty-player weighted congestion game exercising the `IsEmpty ι` identity boundary. -/
private def emptyPlayerGame : WeightedCongestionGame (Fin 0) (fun _ => Unit) Unit where
  resources i := Fin.elim0 i
  weight i := Fin.elim0 i
  latency _ _ := 0

/-- On an empty-player game, `bestResponseKernelMatrix` equals the identity matrix `1`, is
row-stochastic, admits the stationary point mass `fun _ => 1` with zero deterministic drift, and
satisfies the universal sink-equilibrium bound. -/
example :
    CostGame.bestResponseKernelMatrix
        (CostGame.lazyUniformBestResponseKernel emptyPlayerGame.toCostGame) = 1 ∧
    CostGame.bestResponseKernelMatrix
        (CostGame.lazyUniformBestResponseKernel emptyPlayerGame.toCostGame) ∈
      Matrix.rowStochastic ℝ (Fin 0 → Unit) ∧
    CostGame.IsBestResponseKernelStationary
      (CostGame.lazyUniformBestResponseKernel emptyPlayerGame.toCostGame) (fun _ => 1) ∧
    (∑ s : Fin 0 → Unit, (1 : ℝ) * ∑ i : Fin 0,
      (emptyPlayerGame.toCostGame.socialCost (Function.update s i (Fin.elim0 i)) -
        emptyPlayerGame.toCostGame.socialCost s) = 0) ∧
    (∃ π : (Fin 0 → Unit) → ℝ,
      CostGame.IsBestResponseKernelStationary
        (CostGame.lazyUniformBestResponseKernel emptyPlayerGame.toCostGame) π ∧
      ∀ s', ∑ s, π s * emptyPlayerGame.toCostGame.socialCost s ≤
        2 * emptyPlayerGame.toCostGame.socialCost s') := by
  have hmat : CostGame.bestResponseKernelMatrix
      (CostGame.lazyUniformBestResponseKernel emptyPlayerGame.toCostGame) = 1 :=
    CostGame.bestResponseKernelMatrix_of_isEmpty _
  have hstoch := CostGame.bestResponseKernelMatrix_mem_rowStochastic
    emptyPlayerGame.toCostGame.isLazyBestResponseKernel_lazyUniform.isMixedStrategy
  have hstat : CostGame.IsBestResponseKernelStationary
      (CostGame.lazyUniformBestResponseKernel emptyPlayerGame.toCostGame) (fun _ => 1) := by
    refine ⟨isMixedStrategy_iff.2 ⟨fun _ => zero_le_one, by simp⟩, ?_⟩
    rw [hmat, Matrix.vecMul_one]
  have hdetStat : CostGame.IsBestResponseStationary (fun _ i => Fin.elim0 i) (fun _ => 1) :=
    ⟨hstat.isMixedStrategy, by
      rw [CostGame.bestResponseKernelMatrix_of_isEmpty, Matrix.vecMul_one]⟩
  have hdrift :=
    CostGame.IsBestResponseStationary.sum_drift_eq_zero hdetStat
      emptyPlayerGame.toCostGame.socialCost
  have hpoly : emptyPlayerGame.HasPolynomialLatencies 0 :=
    ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ _ => by simp [emptyPlayerGame]⟩
  have hQ : emptyPlayerGame.toCostGame.IsSinkEquilibrium Set.univ :=
    ⟨⟨fun i => Fin.elim0 i, trivial⟩, fun _ _ _ _ => trivial,
      fun u v _ _ => (Subsingleton.elim u v) ▸ .refl⟩
  obtain ⟨π, hπ, _, hpoa⟩ :=
    forall_isSinkEquilibrium_exists_stationary_socialCost_le_hasPolynomialLatencies
      (d := 0) (fun i => Fin.elim0 i) hpoly hQ
  exact ⟨hmat, hstoch, hstat, hdrift, π, hπ, fun s' => by simpa using hpoa s'⟩

end CslibFrontierTests.GameTheory.SinkAndWeightedPolynomial
