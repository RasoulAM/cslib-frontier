/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.Composition
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.PMF.ExactCoupling
public import CslibFrontier.Probability.StochasticDomination.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Privacy.DifferentialPrivacy.RandomizedResponse
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Privacy loss distributions, dominating pairs, and discretization accounting

This module formalizes the discrete **privacy loss distribution (PLD)** and **dominating pair**
accounting framework for discrete `PMF` mechanisms:

* **Discrete privacy loss distribution (`privacyLoss`, `privacyLossDist`):** for discrete laws
  `p, q : PMF α`, `privacyLossDist p q : PMF (WithTop ℝ)` is the pushforward of `p` under
  `a ↦ ln (p a / q a)`, mapping outcomes with `p a > 0` and `q a = 0` to `⊤` (`+∞`)
  [DoroshenkoGhaziKamathKumarManurangsi2022, Definition 2.5;
  KoskelaJalkoPredigerHonkela2021, Definition 3; ZhuDongWang2022, Definition 4].
  Using `WithTop ℝ` bundles the infinite-loss mass `δ(∞)` into a single probability mass function
  whose `⊤` atom equals `hockeyStick ⊤ p q` (`privacyLossDist_top_apply`).
* **Exact hockey-stick / privacy-profile identity (`pldDelta`, `hockeyStick_eq_pldDelta`):** for
  every `ε : ℝ`, `hockeyStick (ofReal (exp ε)) p q = pldDelta (privacyLossDist p q) ε`, where
  `pldDelta μ ε = ∑' s, μ s * pldWeight ε s` evaluates `(1 - exp (ε - s))₊` (with value `1` at
  `⊤`) [DoroshenkoGhaziKamathKumarManurangsi2022, Lemma 2.6;
  KoskelaJalkoPredigerHonkela2021, Lemma 4]. This yields the exact characterization
  `DifferentiallyPrivate Adj M ε δ ↔`
  `∀ ⦃x y⦄, Adj x y → pldDelta (privacyLossDist (M x) (M y)) ε ≤ δ`
  (`differentiallyPrivate_iff_pldDelta_le`).
* **Exact convolution composition (`pldConv`, `pldConvRange`, `pldPow`):** independent product
  pairs map to additive convolution on `WithTop ℝ`:
  `privacyLossDist (indepCoupling p₁ p₂) (indepCoupling q₁ q₂)` equals
  `pldConv (privacyLossDist p₁ q₁) (privacyLossDist p₂ q₂)` (`privacyLossDist_indepCoupling`)
  [DoroshenkoGhaziKamathKumarManurangsi2022, Lemma 2.7;
  KoskelaJalkoPredigerHonkela2021, Theorem 5 & Theorem A.4].
* **Dominating pairs & adaptive composition (`HockeyStickDominates`, `IsDominatingPair`):**
  `(p', q')` hockey-stick dominates `(p, q)` across all `c : ℝ≥0∞` iff
  `∀ ε : ℝ, pldDelta (privacyLossDist p q) ε ≤ pldDelta (privacyLossDist p' q') ε`
  (`hockeyStickDominates_iff_pldDelta_le`). Adaptive two-stage composition
  (`HockeyStickDominates.bind_pair`, `IsDominatingPair.bind_pair`) and `k`-fold heterogeneous
  adaptive composition (`IsDominatingPair.adaptiveComposition`,
  `differentiallyPrivate_adaptiveComposition_of_dominating`) are dominated by the independent
  product of per-round dominating pairs, bounding `adaptiveComposition` directly by the `k`-fold
  PLD convolution [ZhuDongWang2022, Definition 7, Theorem 10 & Theorem 27;
  DoroshenkoGhaziKamathKumarManurangsi2022, Definition 2.3 & Theorem 2.4].
* **Pessimistic and optimistic grid discretization (`ceilGrid`, `floorGrid`):** reusing
  `Cslib.Probability.PMF.StochasticallyDominates` on `WithTop ℝ`, first-order stochastic
  domination preserves both `pldDelta` (`pldDelta_le_of_stochasticallyDominates`) and convolution
  (`stochasticallyDominates_pldConv`). Uniform grid rounding yields the single-step and `k`-fold
  convolved sandwich `pldDelta_floorGrid_le`, `pldDelta_le_ceilGrid`,
  `pldDelta_pldPow_floorGrid_le`, `pldDelta_le_pldPow_ceilGrid`
  [KoskelaJalkoPredigerHonkela2021, Lemma 6, Lemma B.1 & Corollary B.2], the additive grid-width
  error bound `pldDelta_pldPow_ceilGrid_le_shift`, and the end-to-end discretized adaptive
  accounting theorem `differentiallyPrivate_adaptiveComposition_of_pessimistic`.

## Main definitions

* `Cslib.Privacy.privacyLoss`, `Cslib.Privacy.privacyLossDist`: pointwise privacy loss in
  `WithTop ℝ` and discrete privacy loss distribution.
* `Cslib.Privacy.pldWeight`, `Cslib.Privacy.pldDelta`: hockey-stick weight `(1 - exp (ε - s))₊`
  and PLD privacy profile `δ(ε)`.
* `Cslib.Privacy.pldConv`, `Cslib.Privacy.pldConvRange`, `Cslib.Privacy.pldPow`: additive
  convolution of PLDs on `WithTop ℝ`.
* `Cslib.Privacy.HockeyStickDominates`, `Cslib.Privacy.IsDominatingPair`: pairwise and
  mechanism-level hockey-stick dominance (composing over `Cslib.Probability.PMF.piFin`).
* `Cslib.Privacy.ceilGrid`, `Cslib.Privacy.floorGrid`: pessimistic upward and optimistic downward
  uniform-grid rounding maps on `WithTop ℝ`.

## Main results

* `Cslib.Privacy.hockeyStick_eq_pldDelta`, `Cslib.Privacy.differentiallyPrivate_iff_pldDelta_le`:
  exact PLD representation of hockey-stick divergence and `(ε, δ)`-DP.
* `Cslib.Privacy.privacyLossDist_indepCoupling`: exact product-to-convolution identity.
* `Cslib.Privacy.hockeyStickDominates_iff_pldDelta_le`: equivalence of all-`c` hockey-stick
  dominance and all-`ε` PLD privacy-profile dominance.
* `Cslib.Privacy.IsDominatingPair.bind_pair`, `Cslib.Privacy.IsDominatingPair.adaptiveComposition`,
  `Cslib.Privacy.differentiallyPrivate_adaptiveComposition_of_dominating`: adaptive composition
  dominance and exact `k`-fold PLD convolution privacy guarantee.
* `Cslib.Privacy.pldDelta_floorGrid_le`, `Cslib.Privacy.pldDelta_le_ceilGrid`,
  `Cslib.Privacy.pldDelta_pldPow_floorGrid_le`, `Cslib.Privacy.pldDelta_le_pldPow_ceilGrid`,
  `Cslib.Privacy.pldDelta_pldPow_ceilGrid_le_shift`,
  `Cslib.Privacy.differentiallyPrivate_adaptiveComposition_of_pessimistic`: sound optimistic and
  pessimistic discretization bounds and end-to-end discretized adaptive accounting.

## References

* [DoroshenkoGhaziKamathKumarManurangsi2022]
* [KoskelaJalkoPredigerHonkela2021]
* [ZhuDongWang2022]
-/

open scoped ENNReal
open Cslib.Probability.PMF

public section

namespace Cslib.Privacy

/-! ### Pointwise privacy loss and discrete privacy loss distribution -/

section PrivacyLossDef

variable {α β : Type*}

/-- Pointwise privacy loss `ln (p a / q a)` in `WithTop ℝ`: takes `⊤` (`+∞`) when `p a ≠ 0` and
`q a = 0`, and `0` on the `p`-null case `p a = 0` (which carries zero mass under `p`)
[ZhuDongWang2022, Definition 4; KoskelaJalkoPredigerHonkela2021, Definition 3]. -/
@[expose] noncomputable def privacyLoss (p q : PMF α) (a : α) : WithTop ℝ :=
  if p a = 0 then (0 : ℝ)
  else if q a = 0 then ⊤
  else (Real.log ((p a).toReal / (q a).toReal) : ℝ)

theorem privacyLoss_of_apply_eq_zero {p q : PMF α} {a : α} (hp : p a = 0) :
    privacyLoss p q a = (0 : ℝ) := by
  simp [privacyLoss, hp]

theorem privacyLoss_of_q_eq_zero {p q : PMF α} {a : α} (hp : p a ≠ 0) (hq : q a = 0) :
    privacyLoss p q a = ⊤ := by
  simp [privacyLoss, hp, hq]

theorem privacyLoss_of_ne_zero {p q : PMF α} {a : α} (hp : p a ≠ 0) (hq : q a ≠ 0) :
    privacyLoss p q a = (Real.log ((p a).toReal / (q a).toReal) : ℝ) := by
  simp [privacyLoss, hp, hq]

theorem privacyLoss_self (p : PMF α) (a : α) : privacyLoss p p a = (0 : ℝ) := by
  by_cases hp : p a = 0
  · exact privacyLoss_of_apply_eq_zero hp
  · rw [privacyLoss_of_ne_zero hp hp,
      div_self (ENNReal.toReal_pos hp (p.apply_ne_top a)).ne', Real.log_one]

/-- The discrete **privacy loss distribution** `PLD(p, q)` of a pair of discrete distributions
`p, q : PMF α`: the pushforward of `p` under `privacyLoss p q` in `WithTop ℝ`, bundling infinite
privacy loss (`p a > 0, q a = 0`) at the atom `⊤`
[DoroshenkoGhaziKamathKumarManurangsi2022, Definition 2.5;
KoskelaJalkoPredigerHonkela2021, Definition 3; ZhuDongWang2022, Definition 4]. -/
@[expose] noncomputable def privacyLossDist (p q : PMF α) : PMF (WithTop ℝ) :=
  p.map (privacyLoss p q)

/-- The privacy loss distribution of a distribution against itself is the point mass at `0`. -/
theorem privacyLossDist_self (p : PMF α) :
    privacyLossDist p p = PMF.pure (0 : WithTop ℝ) := by
  rw [privacyLossDist]
  have h : privacyLoss p p = Function.const α (0 : WithTop ℝ) := funext (privacyLoss_self p)
  rw [h, PMF.map_const]

/-- The atom of `privacyLossDist p q` at `⊤` equals `hockeyStick ⊤ p q`, the total `p`-mass on
outcomes outside `q.support`. -/
theorem privacyLossDist_top_apply (p q : PMF α) :
    privacyLossDist p q ⊤ = hockeyStick ⊤ p q := by
  classical
  rw [privacyLossDist, PMF.map_apply, hockeyStick_def]
  refine tsum_congr fun a => ?_
  by_cases hp : p a = 0
  · simp [privacyLoss_of_apply_eq_zero hp, hp]
  · by_cases hq : q a = 0
    · simp [privacyLoss_of_q_eq_zero hp hq, hq]
    · simp [privacyLoss_of_ne_zero hp hq, ENNReal.top_mul hq]

/-- Relabeling both distributions by a bijection preserves their privacy loss distribution. -/
theorem privacyLossDist_map_equiv (p q : PMF α) (e : α ≃ β) :
    privacyLossDist (p.map e) (q.map e) = privacyLossDist p q := by
  rw [privacyLossDist, privacyLossDist, PMF.map_comp]
  congr 1
  funext a
  simp only [Function.comp_def, privacyLoss, map_equiv_apply, e.symm_apply_apply]

end PrivacyLossDef

/-! ### Hockey-stick weight and exact privacy profile from a PLD -/

section PldDelta

variable {α : Type*}

/-- The hockey-stick weight `(1 - exp (ε - s))₊` on `WithTop ℝ`, taking value `1` at `⊤`. -/
@[expose] noncomputable def pldWeight (ε : ℝ) : WithTop ℝ → ℝ≥0∞
  | ⊤ => 1
  | (r : ℝ) => ENNReal.ofReal (1 - Real.exp (ε - r))

@[simp] theorem pldWeight_top (ε : ℝ) : pldWeight ε ⊤ = 1 := rfl

@[simp] theorem pldWeight_coe (ε r : ℝ) :
    pldWeight ε (r : WithTop ℝ) = ENNReal.ofReal (1 - Real.exp (ε - r)) := rfl

theorem pldWeight_coe_of_le {ε r : ℝ} (h : r ≤ ε) :
    pldWeight ε (r : WithTop ℝ) = 0 := by
  rw [pldWeight_coe, ENNReal.ofReal_eq_zero]
  have h1 : (1 : ℝ) ≤ Real.exp (ε - r) := Real.one_le_exp (sub_nonneg.mpr h)
  linarith

theorem pldWeight_le_one (ε : ℝ) (s : WithTop ℝ) : pldWeight ε s ≤ 1 := by
  cases s with
  | top => exact le_rfl
  | coe r =>
    rw [pldWeight_coe, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (ε - r)])

/-- `pldWeight ε` is monotone on `WithTop ℝ`. -/
theorem pldWeight_mono (ε : ℝ) : Monotone (pldWeight ε) := by
  intro s₁ s₂ h
  cases s₂ with
  | top => exact pldWeight_le_one ε s₁
  | coe r₂ =>
    cases s₁ with
    | top => exact absurd h (not_le_of_gt (WithTop.coe_lt_top r₂))
    | coe r₁ =>
      have hr : r₁ ≤ r₂ := WithTop.coe_le_coe.mp h
      rw [pldWeight_coe, pldWeight_coe]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) 1)

/-- `pldWeight ε s` is antitone in `ε`. -/
theorem pldWeight_anti (s : WithTop ℝ) : Antitone (fun ε => pldWeight ε s) := by
  intro ε₁ ε₂ h
  dsimp only
  cases s with
  | top => exact le_rfl
  | coe r =>
    rw [pldWeight_coe, pldWeight_coe]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) 1)

/-- Adding a finite shift `Δ` to the privacy loss is equivalent to subtracting `Δ` from `ε`. -/
theorem pldWeight_add_coe (ε Δ : ℝ) (s : WithTop ℝ) :
    pldWeight ε (s + (Δ : WithTop ℝ)) = pldWeight (ε - Δ) s := by
  cases s with
  | top => simp
  | coe r =>
    rw [← WithTop.coe_add, pldWeight_coe, pldWeight_coe, show ε - (r + Δ) = ε - Δ - r by ring]

/-- The privacy profile `δ(ε)` of a privacy loss distribution `μ : PMF (WithTop ℝ)`:
`∑' s, μ s * pldWeight ε s`
[DoroshenkoGhaziKamathKumarManurangsi2022, Lemma 2.6;
KoskelaJalkoPredigerHonkela2021, Lemma 4]. -/
@[expose] noncomputable def pldDelta (μ : PMF (WithTop ℝ)) (ε : ℝ) : ℝ≥0∞ :=
  ∑' s, μ s * pldWeight ε s

theorem pldDelta_le_one (μ : PMF (WithTop ℝ)) (ε : ℝ) : pldDelta μ ε ≤ 1 :=
  tsum_mul_le_of_forall_le μ (pldWeight_le_one ε)

theorem pldDelta_ne_top (μ : PMF (WithTop ℝ)) (ε : ℝ) : pldDelta μ ε ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (pldDelta_le_one μ ε)

theorem pldDelta_anti (μ : PMF (WithTop ℝ)) : Antitone (pldDelta μ) :=
  fun _ _ h => tsum_le_tsum fun s => mul_le_mul_right (pldWeight_anti s h) (μ s)

@[simp] theorem pldDelta_pure_top (ε : ℝ) : pldDelta (PMF.pure ⊤) ε = 1 := by
  rw [pldDelta, tsum_pure_mul, pldWeight_top]

@[simp] theorem pldDelta_pure_coe (r ε : ℝ) :
    pldDelta (PMF.pure (r : WithTop ℝ)) ε = ENNReal.ofReal (1 - Real.exp (ε - r)) := by
  rw [pldDelta, tsum_pure_mul, pldWeight_coe]

theorem pldDelta_map (μ : PMF α) (f : α → WithTop ℝ) (ε : ℝ) :
    pldDelta (μ.map f) ε = ∑' a, μ a * pldWeight ε (f a) :=
  tsum_map_mul μ f (pldWeight ε)

/-- Explicit decomposition of `pldDelta μ ε` into the infinite-loss atom `μ ⊤` plus the finite
sum over `ℝ` [KoskelaJalkoPredigerHonkela2021, Lemma 4, eq. (3.5)]. -/
theorem pldDelta_eq_top_add_tsum_coe (μ : PMF (WithTop ℝ)) (ε : ℝ) :
    pldDelta μ ε =
      μ ⊤ + ∑' r : ℝ, μ (r : WithTop ℝ) * ENNReal.ofReal (1 - Real.exp (ε - r)) := by
  rw [pldDelta, tsum_eq_add_tsum_ite (⊤ : WithTop ℝ), pldWeight_top, mul_one]
  congr 1
  symm
  have h := Function.Injective.tsum_eq (f := fun s : WithTop ℝ =>
      if s = ⊤ then 0 else μ s * pldWeight ε s) WithTop.coe_injective (by
    intro s hs
    cases s with
    | top => simp at hs
    | coe r => exact ⟨r, rfl⟩)
  convert h using 1
  · refine tsum_congr fun r => ?_
    simp [pldWeight_coe]
  · refine tsum_congr fun s => ?_
    by_cases hs : s = ⊤
    · simp [hs]
    · simp [hs]

/-- Shifting a PLD by a constant finite offset `Δ` shifts its privacy profile by `-Δ`. -/
theorem pldDelta_map_add_const (μ : PMF (WithTop ℝ)) (Δ ε : ℝ) :
    pldDelta (μ.map (· + (Δ : WithTop ℝ))) ε = pldDelta μ (ε - Δ) := by
  rw [pldDelta_map, pldDelta]
  exact tsum_congr fun s => by rw [pldWeight_add_coe]

/-- The infimum of `pldDelta μ ε` over all `ε : ℝ` equals the infinite-loss atom `μ ⊤`. -/
theorem iInf_pldDelta_eq_top (μ : PMF (WithTop ℝ)) :
    ⨅ ε : ℝ, pldDelta μ ε = μ ⊤ := by
  classical
  refine le_antisymm ?_ (le_iInf fun ε => by
    rw [pldDelta_eq_top_add_tsum_coe]
    exact le_self_add)
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  have hlt : 1 - (δ : ℝ≥0∞) < ∑' s, μ s := by
    rw [μ.tsum_coe]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.coe_pos.mpr hδ).ne'
  obtain ⟨S, hS⟩ := lt_iSup_iff.mp ((tsum_eq_iSup_sum (f := μ)).symm ▸ hlt)
  let vals : Finset ℝ := S.biUnion fun s => match s with
    | ⊤ => ∅
    | (r : ℝ) => {r}
  let M : ℝ := (insert (0 : ℝ) vals).max' (Finset.insert_nonempty 0 vals)
  have hbound : ∀ s ∈ S, s ≠ ⊤ → pldWeight M s = 0 := by
    intro s hs htop
    cases s with
    | top => exact absurd rfl htop
    | coe r =>
      refine pldWeight_coe_of_le (Finset.le_max' (insert (0 : ℝ) vals) r ?_)
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨(r : WithTop ℝ), hs, by simp⟩)
  have hcompl : ∑' s, (if s ∈ S then 0 else μ s) ≤ (δ : ℝ≥0∞) := by
    have hsplit : (∑ s ∈ S, μ s) + ∑' s, (if s ∈ S then 0 else μ s) = 1 := by
      rw [← μ.tsum_coe]
      have hSsum : (∑ s ∈ S, μ s) = ∑' s, if s ∈ S then μ s else 0 := by
        rw [tsum_eq_sum (s := S) fun s hs => ite_eq_right fun h => absurd h hs]
        simp only [Finset.sum_ite_mem, Finset.inter_self]
      rw [hSsum, ← tsum_add]
      refine tsum_congr fun s => ?_
      by_cases hs : s ∈ S
      · simp [hs]
      · simp [hs]
    have h1 : (1 - (δ : ℝ≥0∞)) + ∑' s, (if s ∈ S then 0 else μ s) ≤ 1 := by
      calc (1 - (δ : ℝ≥0∞)) + ∑' s, (if s ∈ S then 0 else μ s)
          ≤ (∑ s ∈ S, μ s) + ∑' s, (if s ∈ S then 0 else μ s) := by gcongr
        _ = 1 := hsplit
    have hle : ∑' s, (if s ∈ S then 0 else μ s) ≤ 1 - (1 - (δ : ℝ≥0∞)) :=
      ENNReal.le_sub_of_add_le_left
        (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) h1
    exact hle.trans tsub_tsub_le
  calc ⨅ ε' : ℝ, pldDelta μ ε'
      ≤ pldDelta μ M := iInf_le _ M
    _ ≤ ∑' s, ((if s = ⊤ then μ ⊤ else 0) + (if s ∈ S then 0 else μ s)) := by
        refine tsum_le_tsum fun s => ?_
        by_cases htop : s = ⊤
        · subst htop
          simp
        · by_cases hs : s ∈ S
          · simp [htop, hs, hbound s hs htop]
          · simp only [htop, ↓reduceIte, hs, zero_add]
            exact mul_le_of_le_one_right' (pldWeight_le_one M s)
    _ = μ ⊤ + ∑' s, (if s ∈ S then 0 else μ s) := by
        rw [tsum_add, tsum_ite_eq ⊤ (fun _ => μ ⊤)]
    _ ≤ μ ⊤ + (δ : ℝ≥0∞) := add_le_add le_rfl hcompl

/-- Pointwise identity underlying the PLD representation of hockey-stick divergence:
`p a - exp ε · q a = p a * pldWeight ε (privacyLoss p q a)`. -/
private theorem tsub_exp_mul_eq_mul_pldWeight (ε : ℝ) (p q : PMF α) (a : α) :
    p a - ENNReal.ofReal (Real.exp ε) * q a = p a * pldWeight ε (privacyLoss p q a) := by
  by_cases hp : p a = 0
  · simp [hp]
  · by_cases hq : q a = 0
    · simp [privacyLoss_of_q_eq_zero hp hq, hq]
    · rw [privacyLoss_of_ne_zero hp hq, pldWeight_coe]
      have hp_pos : 0 < (p a).toReal := ENNReal.toReal_pos hp (p.apply_ne_top a)
      have hq_pos : 0 < (q a).toReal := ENNReal.toReal_pos hq (q.apply_ne_top a)
      have hexp :
          Real.exp (ε - Real.log ((p a).toReal / (q a).toReal)) =
            Real.exp ε * (q a).toReal / (p a).toReal := by
        rw [Real.exp_sub, Real.exp_log (div_pos hp_pos hq_pos), div_div_eq_mul_div]
      have hmul :
          (p a).toReal * (1 - Real.exp (ε - Real.log ((p a).toReal / (q a).toReal))) =
            (p a).toReal - Real.exp ε * (q a).toReal := by
        rw [hexp, mul_sub, mul_one, mul_div_cancel₀ _ hp_pos.ne']
      conv_rhs =>
        arg 1
        rw [← ENNReal.ofReal_toReal (p.apply_ne_top a)]
      rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, hmul,
        ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos ε).le ENNReal.toReal_nonneg),
        ENNReal.ofReal_toReal (p.apply_ne_top a), ENNReal.ofReal_mul (Real.exp_pos ε).le,
        ENNReal.ofReal_toReal (q.apply_ne_top a)]

/-- **Exact hockey-stick divergence from a discrete PLD**
[DoroshenkoGhaziKamathKumarManurangsi2022, Lemma 2.6;
KoskelaJalkoPredigerHonkela2021, Lemma 4]:
for any discrete distributions `p, q : PMF α` and any `ε : ℝ`,
`hockeyStick (ofReal (exp ε)) p q = pldDelta (privacyLossDist p q) ε`. -/
theorem hockeyStick_eq_pldDelta (p q : PMF α) (ε : ℝ) :
    hockeyStick (ENNReal.ofReal (Real.exp ε)) p q = pldDelta (privacyLossDist p q) ε := by
  rw [hockeyStick_def, privacyLossDist, pldDelta_map]
  exact tsum_congr (tsub_exp_mul_eq_mul_pldWeight ε p q)

/-- **Exact PLD characterization of `(ε, δ)`-differential privacy**:
a discrete mechanism `M` is `(ε, δ)`-differentially private for `Adj` if and only if
`pldDelta (privacyLossDist (M x) (M y)) ε ≤ δ` for every adjacent pair `x, y`
[DoroshenkoGhaziKamathKumarManurangsi2022, Definition 2.2 & Lemma 2.6;
KoskelaJalkoPredigerHonkela2021, Lemma 4]. -/
theorem differentiallyPrivate_iff_pldDelta_le {D R : Type*} {Adj : D → D → Prop}
    {M : D → PMF R} {ε : ℝ} {δ : ℝ≥0∞} :
    DifferentiallyPrivate Adj M ε δ ↔
      ∀ ⦃x y⦄, Adj x y → pldDelta (privacyLossDist (M x) (M y)) ε ≤ δ := by
  rw [DifferentiallyPrivate.iff_hockeyStick_le]
  simp_rw [hockeyStick_eq_pldDelta]

end PldDelta

/-! ### Exact convolution composition of privacy loss distributions -/

section Convolution

variable {α β : Type*}

/-- Additive convolution `μ₁ * μ₂` of two privacy loss distributions on `WithTop ℝ`, representing
the law of `L₁ + L₂` for independent `L₁ ∼ μ₁` and `L₂ ∼ μ₂` (with `⊤ + s = s + ⊤ = ⊤`)
[DoroshenkoGhaziKamathKumarManurangsi2022, Lemma 2.7;
KoskelaJalkoPredigerHonkela2021, Section 3.3]. -/
@[expose] noncomputable def pldConv (μ₁ μ₂ : PMF (WithTop ℝ)) : PMF (WithTop ℝ) :=
  μ₁.bind fun s₁ => μ₂.map (s₁ + ·)

theorem pldConv_comm (μ₁ μ₂ : PMF (WithTop ℝ)) : pldConv μ₁ μ₂ = pldConv μ₂ μ₁ := by
  simp only [pldConv, PMF.map, Function.comp_def]
  pmf_swap
  rw [add_comm]

theorem pldConv_assoc (μ₁ μ₂ μ₃ : PMF (WithTop ℝ)) :
    pldConv (pldConv μ₁ μ₂) μ₃ = pldConv μ₁ (pldConv μ₂ μ₃) := by
  simp only [pldConv, PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, add_assoc]

@[simp] theorem pldConv_pure_zero_left (μ : PMF (WithTop ℝ)) :
    pldConv (PMF.pure 0) μ = μ := by
  simp only [pldConv, PMF.pure_bind, zero_add]
  exact PMF.map_id μ

@[simp] theorem pldConv_pure_zero_right (μ : PMF (WithTop ℝ)) :
    pldConv μ (PMF.pure 0) = μ := by
  rw [pldConv_comm, pldConv_pure_zero_left]

/-- Exact infinite-loss atom under PLD convolution:
`(μ₁ * μ₂) ⊤ = 1 - (1 - μ₁ ⊤) * (1 - μ₂ ⊤)`
[KoskelaJalkoPredigerHonkela2021, Theorem 5, Theorem A.4 & Corollary A.5;
ZhuDongWang2022, Proposition 38]. -/
theorem pldConv_top_apply (μ₁ μ₂ : PMF (WithTop ℝ)) :
    pldConv μ₁ μ₂ ⊤ = 1 - (1 - μ₁ ⊤) * (1 - μ₂ ⊤) := by
  have hmap : ∀ s : WithTop ℝ, μ₂.map (s + ·) ⊤ = if s = ⊤ then 1 else μ₂ ⊤ := by
    intro s
    cases s with
    | top =>
      have hconst : ((⊤ : WithTop ℝ) + ·) = Function.const _ (⊤ : WithTop ℝ) :=
        funext fun _ => rfl
      rw [hconst, PMF.map_const]
      simp
    | coe r =>
      have hinj : Function.Injective (fun x : WithTop ℝ => (r : WithTop ℝ) + x) := by
        intro x y hxy
        cases x <;> cases y <;> simp_all [← WithTop.coe_add]
      simpa using map_apply_of_injective μ₂ hinj ⊤
  have hconv : pldConv μ₁ μ₂ ⊤ = μ₁ ⊤ + (1 - μ₁ ⊤) * μ₂ ⊤ := by
    rw [pldConv, PMF.bind_apply]
    simp_rw [hmap]
    rw [tsum_eq_add_tsum_ite (⊤ : WithTop ℝ)]
    simp only [↓reduceIte, mul_one]
    congr 1
    have hrest : ∑' s : WithTop ℝ, (if s = ⊤ then 0 else μ₁ s) = 1 - μ₁ ⊤ := by
      have hadd : μ₁ ⊤ + ∑' s : WithTop ℝ, (if s = ⊤ then 0 else μ₁ s) = 1 := by
        have h0 := (tsum_eq_add_tsum_ite (f := μ₁) (⊤ : WithTop ℝ)).symm.trans μ₁.tsum_coe
        convert h0 using 2
        refine tsum_congr fun s => ?_
        by_cases hs : s = ⊤
        · simp [hs]
        · simp [hs]
      exact (ENNReal.add_right_inj (μ₁.apply_ne_top ⊤)).mp
        (hadd.trans (add_tsub_cancel_of_le (μ₁.coe_le_one ⊤)).symm)
    rw [← hrest, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun s => ?_
    by_cases hs : s = ⊤
    · simp [hs]
    · simp [hs]
  rw [hconv]
  have h1 : μ₁ ⊤ ≤ 1 := μ₁.coe_le_one ⊤
  have h2 : μ₂ ⊤ ≤ 1 := μ₂.coe_le_one ⊤
  have h12 : (1 - μ₁ ⊤) * (1 - μ₂ ⊤) ≤ 1 := mul_le_one tsub_le_self tsub_le_self
  ennreal_to_real
  ring

/-- Shifting both factors of a PLD convolution by constants shifts the convolution by their sum. -/
theorem pldConv_map_add_const (μ₁ μ₂ : PMF (WithTop ℝ)) (Δ₁ Δ₂ : ℝ) :
    pldConv (μ₁.map (· + (Δ₁ : WithTop ℝ))) (μ₂.map (· + (Δ₂ : WithTop ℝ))) =
      (pldConv μ₁ μ₂).map (· + ((Δ₁ + Δ₂ : ℝ) : WithTop ℝ)) := by
  simp only [pldConv, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
  congr 1
  funext s₁
  congr 1
  funext s₂
  rw [WithTop.coe_add]
  ac_rfl

/-- **Exact product-to-convolution identity for discrete PLDs**
[DoroshenkoGhaziKamathKumarManurangsi2022, Lemma 2.7;
KoskelaJalkoPredigerHonkela2021, Theorem A.4]:
the privacy loss distribution of independent product distributions is the additive convolution of
their individual privacy loss distributions. -/
theorem privacyLossDist_indepCoupling (p₁ q₁ : PMF α) (p₂ q₂ : PMF β) :
    privacyLossDist (indepCoupling p₁ p₂) (indepCoupling q₁ q₂) =
      pldConv (privacyLossDist p₁ q₁) (privacyLossDist p₂ q₂) := by
  have hadd : ∀ ab ∈ (indepCoupling p₁ p₂).support,
      privacyLoss (indepCoupling p₁ p₂) (indepCoupling q₁ q₂) ab =
        privacyLoss p₁ q₁ ab.1 + privacyLoss p₂ q₂ ab.2 := by
    rintro ⟨a, b⟩ hab
    have hab₀ : indepCoupling p₁ p₂ (a, b) ≠ 0 := Function.mem_support.mp hab
    have hab' : p₁ a * p₂ b ≠ 0 := by
      simpa [indepCoupling, bind_map_prodMk_apply] using hab₀
    have hp₁ : p₁ a ≠ 0 := left_ne_zero_of_mul hab'
    have hp₂ : p₂ b ≠ 0 := right_ne_zero_of_mul hab'
    by_cases hq₁ : q₁ a = 0
    · have hq : indepCoupling q₁ q₂ (a, b) = 0 := by
        rw [indepCoupling, bind_map_prodMk_apply, hq₁, zero_mul]
      rw [privacyLoss_of_q_eq_zero hab₀ hq, privacyLoss_of_q_eq_zero hp₁ hq₁, WithTop.top_add]
    · by_cases hq₂ : q₂ b = 0
      · have hq : indepCoupling q₁ q₂ (a, b) = 0 := by
          rw [indepCoupling, bind_map_prodMk_apply, hq₂, mul_zero]
        rw [privacyLoss_of_q_eq_zero hab₀ hq, privacyLoss_of_q_eq_zero hp₂ hq₂, WithTop.add_top]
      · have hq : indepCoupling q₁ q₂ (a, b) ≠ 0 := by
          rw [indepCoupling, bind_map_prodMk_apply]
          exact mul_ne_zero hq₁ hq₂
        rw [privacyLoss_of_ne_zero hab₀ hq, privacyLoss_of_ne_zero hp₁ hq₁,
          privacyLoss_of_ne_zero hp₂ hq₂, ← WithTop.coe_add]
        congr 1
        rw [indepCoupling, indepCoupling, bind_map_prodMk_apply, bind_map_prodMk_apply,
          ENNReal.toReal_mul, ENNReal.toReal_mul, mul_div_mul_comm]
        exact Real.log_mul
          (div_pos (ENNReal.toReal_pos hp₁ (p₁.apply_ne_top a))
            (ENNReal.toReal_pos hq₁ (q₁.apply_ne_top a))).ne'
          (div_pos (ENNReal.toReal_pos hp₂ (p₂.apply_ne_top b))
            (ENNReal.toReal_pos hq₂ (q₂.apply_ne_top b))).ne'
  rw [privacyLossDist, map_congr_on_support _ _ _ hadd]
  simp only [indepCoupling, pldConv, privacyLossDist, PMF.map_bind, PMF.bind_map, PMF.map_comp,
    Function.comp_def]

/-- Heterogeneous `k`-fold convolution `μ 0 * μ 1 * … * μ (k - 1)` of a sequence of PLDs. -/
@[expose] noncomputable def pldConvRange (μ : ℕ → PMF (WithTop ℝ)) : ℕ → PMF (WithTop ℝ)
  | 0 => PMF.pure 0
  | k + 1 => pldConv (pldConvRange μ k) (μ k)

@[simp] theorem pldConvRange_zero (μ : ℕ → PMF (WithTop ℝ)) :
    pldConvRange μ 0 = PMF.pure 0 := rfl

@[simp] theorem pldConvRange_succ (μ : ℕ → PMF (WithTop ℝ)) (k : ℕ) :
    pldConvRange μ (k + 1) = pldConv (pldConvRange μ k) (μ k) := rfl

/-- Homogeneous `k`-fold self-convolution `μ^{*k}` of a privacy loss distribution
[KoskelaJalkoPredigerHonkela2021, Theorem 5]. -/
@[expose] noncomputable def pldPow (μ : PMF (WithTop ℝ)) (k : ℕ) : PMF (WithTop ℝ) :=
  pldConvRange (fun _ => μ) k

@[simp] theorem pldPow_zero (μ : PMF (WithTop ℝ)) : pldPow μ 0 = PMF.pure 0 := rfl

@[simp] theorem pldPow_succ (μ : PMF (WithTop ℝ)) (k : ℕ) :
    pldPow μ (k + 1) = pldConv (pldPow μ k) μ := rfl

/-- Shifting a PLD by a constant `Δ` before `k`-fold self-convolution shifts the result by
`k * Δ`. -/
theorem pldPow_map_add_const (μ : PMF (WithTop ℝ)) (Δ : ℝ) (k : ℕ) :
    pldPow (μ.map (· + (Δ : WithTop ℝ))) k =
      (pldPow μ k).map (· + ((k * Δ : ℝ) : WithTop ℝ)) := by
  induction k with
  | zero =>
    simp [pldPow]
  | succ k ih =>
    rw [pldPow_succ, pldPow_succ, ih, pldConv_map_add_const]
    congr 2
    funext s
    congr 2
    push_cast
    ring

end Convolution

/-! ### Dominating pairs and adaptive composition dominance -/

section DominatingPairs

variable {D R R' α β α₁ α₂ β₁ β₂ Ω Ω' : Type*}

/-- Pairwise hockey-stick dominance: `(p', q')` dominates `(p, q)` if
`hockeyStick c p q ≤ hockeyStick c p' q'` for every factor `c : ℝ≥0∞`
[DoroshenkoGhaziKamathKumarManurangsi2022, Definition 2.3; ZhuDongWang2022, Definition 7]. -/
@[expose] def HockeyStickDominates (p q : PMF α) (p' q' : PMF β) : Prop :=
  ∀ c : ℝ≥0∞, hockeyStick c p q ≤ hockeyStick c p' q'

namespace HockeyStickDominates

theorem refl (p q : PMF α) : HockeyStickDominates p q p q :=
  fun _ => le_rfl

theorem trans {γ : Type*} {p q : PMF α} {p' q' : PMF β} {p'' q'' : PMF γ}
    (h₁ : HockeyStickDominates p q p' q') (h₂ : HockeyStickDominates p' q' p'' q'') :
    HockeyStickDominates p q p'' q'' :=
  fun c => (h₁ c).trans (h₂ c)

/-- Randomized post-processing preserves hockey-stick dominance. -/
theorem bind {p q : PMF α} {p' q' : PMF β} (h : HockeyStickDominates p q p' q')
    (K : α → PMF R) : HockeyStickDominates (p.bind K) (q.bind K) p' q' :=
  fun c => (hockeyStick_bind_le c p q K).trans (h c)

/-- Deterministic post-processing preserves hockey-stick dominance. -/
theorem map {p q : PMF α} {p' q' : PMF β} (h : HockeyStickDominates p q p' q')
    (f : α → R) : HockeyStickDominates (p.map f) (q.map f) p' q' :=
  fun c => (hockeyStick_map_le c p q f).trans (h c)

end HockeyStickDominates

/-- **Equivalence of all-`c` hockey-stick dominance and all-`ε` PLD privacy-profile dominance**:
`(p', q')` dominates `(p, q)` across all `c : ℝ≥0∞` (including `c = 0` and `c = ⊤`) if and only
if `pldDelta (privacyLossDist p q) ε ≤ pldDelta (privacyLossDist p' q') ε` for all `ε : ℝ`. -/
theorem hockeyStickDominates_iff_pldDelta_le (p q : PMF α) (p' q' : PMF β) :
    HockeyStickDominates p q p' q' ↔
      ∀ ε : ℝ, pldDelta (privacyLossDist p q) ε ≤ pldDelta (privacyLossDist p' q') ε := by
  constructor
  · intro h ε
    rw [← hockeyStick_eq_pldDelta, ← hockeyStick_eq_pldDelta]
    exact h (ENNReal.ofReal (Real.exp ε))
  · intro h c
    rcases eq_or_ne c 0 with rfl | hc0
    · simp [hockeyStick_def]
    · rcases eq_or_ne c ⊤ with rfl | hctop
      · rw [← privacyLossDist_top_apply, ← privacyLossDist_top_apply,
          ← iInf_pldDelta_eq_top, ← iInf_pldDelta_eq_top]
        exact iInf_mono h
      · have hcpos : 0 < c.toReal := ENNReal.toReal_pos hc0 hctop
        have hceq : c = ENNReal.ofReal (Real.exp (Real.log c.toReal)) := by
          rw [Real.exp_log hcpos, ENNReal.ofReal_toReal hctop]
        rw [hceq, hockeyStick_eq_pldDelta, hockeyStick_eq_pldDelta]
        exact h (Real.log c.toReal)

private theorem tsum_mul_tsub_eq_mul_hockeyStick {γ : Type*} {u v : ℝ≥0∞}
    (hu0 : u ≠ 0) (hu : u ≠ ⊤) (r s : PMF γ) :
    ∑' x, (u * r x - v * s x) = u * hockeyStick (v / u) r s := by
  have huc : u * (v / u) = v := ENNReal.mul_div_cancel hu0 hu
  rw [hockeyStick_def, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [ENNReal.mul_sub (fun _ _ => hu), ← mul_assoc, huc]

/-- Scaling step for two-stage adaptive dominance: multiplying a dominated pair by any finite
weight `u : ℝ≥0∞` and arbitrary `v : ℝ≥0∞` preserves the truncated-excess sum. -/
private theorem tsum_mul_tsub_le_of_hockeyStickDominates {u v : ℝ≥0∞} (hu : u ≠ ⊤)
    {p q : PMF α} {p' q' : PMF β} (h : HockeyStickDominates p q p' q') :
    ∑' a, (u * p a - v * q a) ≤ ∑' b, (u * p' b - v * q' b) := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  · rw [tsum_mul_tsub_eq_mul_hockeyStick hu0 hu p q,
      tsum_mul_tsub_eq_mul_hockeyStick hu0 hu p' q']
    exact mul_le_mul_right (h (v / u)) u

/-- **Adaptive two-stage dominance for discrete Markov kernels**
[ZhuDongWang2022, Theorem 10 & Theorem 27, Appendix C.2]:
if `(P₁, Q₁)` dominates `(p₁, q₁)` and `(P₂, Q₂)` dominates `(K a, L a)` for every
`a ∈ p₁.support`, then the independent product `(P₁ ⊗ P₂, Q₁ ⊗ Q₂)` dominates the adaptively
coupled pair `(p₁ ⋊ K, q₁ ⋊ L)`. -/
theorem HockeyStickDominates.bind_pair {p₁ q₁ : PMF α₁} {K L : α₁ → PMF α₂}
    {P₁ Q₁ : PMF β₁} {P₂ Q₂ : PMF β₂}
    (h₁ : HockeyStickDominates p₁ q₁ P₁ Q₁)
    (h₂ : ∀ a ∈ p₁.support, HockeyStickDominates (K a) (L a) P₂ Q₂) :
    HockeyStickDominates
      (p₁.bind fun a => (K a).map (a, ·))
      (q₁.bind fun a => (L a).map (a, ·))
      (indepCoupling P₁ P₂) (indepCoupling Q₁ Q₂) := by
  intro c
  have hstep1 :
      hockeyStick c (p₁.bind fun a => (K a).map (a, ·)) (q₁.bind fun a => (L a).map (a, ·)) ≤
        hockeyStick c (indepCoupling p₁ P₂) (indepCoupling q₁ Q₂) := by
    rw [hockeyStick_def, hockeyStick_def, tsum_prod', tsum_prod']
    refine tsum_le_tsum fun a => ?_
    simp_rw [indepCoupling, bind_map_prodMk_apply, ← mul_assoc c]
    by_cases ha : a ∈ p₁.support
    · exact tsum_mul_tsub_le_of_hockeyStickDominates (p₁.apply_ne_top a) (h₂ a ha)
    · have hp0 : p₁ a = 0 := (_root_.PMF.apply_eq_zero_iff p₁ a).mpr ha
      simp [hp0]
  have hstep2 :
      hockeyStick c (indepCoupling p₁ P₂) (indepCoupling q₁ Q₂) ≤
        hockeyStick c (indepCoupling P₁ P₂) (indepCoupling Q₁ Q₂) := by
    rw [hockeyStick_def, hockeyStick_def, tsum_prod', tsum_prod',
      tsum_comm (f := fun a b => indepCoupling p₁ P₂ (a, b) - c * indepCoupling q₁ Q₂ (a, b)),
      tsum_comm (f := fun a b => indepCoupling P₁ P₂ (a, b) - c * indepCoupling Q₁ Q₂ (a, b))]
    refine tsum_le_tsum fun b => ?_
    simp_rw [indepCoupling, bind_map_prodMk_apply, mul_comm _ (P₂ b), mul_comm _ (Q₂ b),
      ← mul_assoc c]
    exact tsum_mul_tsub_le_of_hockeyStickDominates (P₂.apply_ne_top b) h₁
  exact hstep1.trans hstep2

/-- Independent product dominance: if `(P₁, Q₁)` dominates `(p₁, q₁)` and `(P₂, Q₂)` dominates
`(p₂, q₂)`, then `(P₁ ⊗ P₂, Q₁ ⊗ Q₂)` dominates `(p₁ ⊗ p₂, q₁ ⊗ q₂)`. -/
theorem HockeyStickDominates.indepCoupling {p₁ q₁ : PMF α₁} {p₂ q₂ : PMF α₂}
    {P₁ Q₁ : PMF β₁} {P₂ Q₂ : PMF β₂}
    (h₁ : HockeyStickDominates p₁ q₁ P₁ Q₁) (h₂ : HockeyStickDominates p₂ q₂ P₂ Q₂) :
    HockeyStickDominates (indepCoupling p₁ p₂) (indepCoupling q₁ q₂)
      (indepCoupling P₁ P₂) (indepCoupling Q₁ Q₂) :=
  h₁.bind_pair fun _ _ => h₂

/-- A pair `(P, Q)` of discrete distributions is a **dominating pair** for a mechanism
`M : D → PMF R` under adjacency `Adj` if `(P, Q)` hockey-stick dominates `(M x, M y)` for every
adjacent pair `x, y`
[ZhuDongWang2022, Definition 7; DoroshenkoGhaziKamathKumarManurangsi2022, Definition 2.3]. -/
@[expose] def IsDominatingPair (Adj : D → D → Prop) (M : D → PMF R) (P Q : PMF Ω) : Prop :=
  ∀ ⦃x y⦄, Adj x y → HockeyStickDominates (M x) (M y) P Q

namespace IsDominatingPair

theorem mono_adj {Adj Adj' : D → D → Prop} {M : D → PMF R} {P Q : PMF Ω}
    (h : IsDominatingPair Adj M P Q) (hAdj : ∀ ⦃x y⦄, Adj' x y → Adj x y) :
    IsDominatingPair Adj' M P Q :=
  fun _ _ hxy => h (hAdj hxy)

theorem bind {Adj : D → D → Prop} {M : D → PMF R} {P Q : PMF Ω}
    (h : IsDominatingPair Adj M P Q) (K : R → PMF R') :
    IsDominatingPair Adj (fun x => (M x).bind K) P Q :=
  fun _ _ hxy => (h hxy).bind K

theorem map {Adj : D → D → Prop} {M : D → PMF R} {P Q : PMF Ω}
    (h : IsDominatingPair Adj M P Q) (f : R → R') :
    IsDominatingPair Adj (fun x => (M x).map f) P Q :=
  fun _ _ hxy => (h hxy).map f

theorem comp {D' : Type*} {Adj : D → D → Prop} {Adj' : D' → D' → Prop} {M : D → PMF R}
    {P Q : PMF Ω} (h : IsDominatingPair Adj M P Q) (f : D' → D)
    (hf : ∀ ⦃x y⦄, Adj' x y → Adj (f x) (f y)) :
    IsDominatingPair Adj' (M ∘ f) P Q :=
  fun _ _ hxy => h (hf hxy)

/-- Any privacy profile upper bound on a dominating pair `(P, Q)` certifies `(ε, δ)`-DP for `M`. -/
theorem differentiallyPrivate {Adj : D → D → Prop} {M : D → PMF R} {P Q : PMF Ω}
    (h : IsDominatingPair Adj M P Q) {ε : ℝ} {δ : ℝ≥0∞}
    (hδ : pldDelta (privacyLossDist P Q) ε ≤ δ) :
    DifferentiallyPrivate Adj M ε δ :=
  differentiallyPrivate_iff_pldDelta_le.mpr fun _ _ hxy =>
    ((hockeyStickDominates_iff_pldDelta_le _ _ _ _).mp (h hxy) ε).trans hδ

/-- **Adaptive two-stage composition of dominating pairs**
[ZhuDongWang2022, Theorem 10 & Theorem 27; DoroshenkoGhaziKamathKumarManurangsi2022, Theorem 2.4]:
if `(P₁, Q₁)` dominates `M₁` and `(P₂, Q₂)` dominates `M₂ r₁` for every first-stage output `r₁`,
then `(P₁ ⊗ P₂, Q₁ ⊗ Q₂)` dominates the adaptively composed mechanism. -/
theorem bind_pair {R₁ R₂ : Type*} {Adj : D → D → Prop}
    {M₁ : D → PMF R₁} {M₂ : R₁ → D → PMF R₂} {P₁ Q₁ : PMF Ω} {P₂ Q₂ : PMF Ω'}
    (h₁ : IsDominatingPair Adj M₁ P₁ Q₁)
    (h₂ : ∀ r₁, IsDominatingPair Adj (M₂ r₁) P₂ Q₂) :
    IsDominatingPair Adj
      (fun x => (M₁ x).bind fun r₁ => (M₂ r₁ x).map (r₁, ·))
      (indepCoupling P₁ P₂) (indepCoupling Q₁ Q₂) :=
  fun _ _ hxy => (h₁ hxy).bind_pair fun r₁ _ => h₂ r₁ hxy

/-- Non-adaptive composition of dominating pairs for two independent mechanisms. -/
theorem prod {R₁ R₂ : Type*} {Adj : D → D → Prop}
    {M₁ : D → PMF R₁} {M₂ : D → PMF R₂} {P₁ Q₁ : PMF Ω} {P₂ Q₂ : PMF Ω'}
    (h₁ : IsDominatingPair Adj M₁ P₁ Q₁) (h₂ : IsDominatingPair Adj M₂ P₂ Q₂) :
    IsDominatingPair Adj
      (fun x => indepCoupling (M₁ x) (M₂ x))
      (indepCoupling P₁ P₂) (indepCoupling Q₁ Q₂) :=
  h₁.bind_pair fun _ => h₂

end IsDominatingPair

/-- Equivalence splitting the last coordinate off a dependent `Fin (k + 1)` tuple via `Fin.snoc`. -/
private def finSnocEquiv {k : ℕ} (Ω : Fin (k + 1) → Type*) :
    ((i : Fin k) → Ω i.castSucc) × Ω (Fin.last k) ≃ ((i : Fin (k + 1)) → Ω i) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (fun i => f i.castSucc, f (Fin.last k))
  left_inv p := by
    ext i
    · simp only [Fin.snoc_castSucc]
    · simp only [Fin.snoc_last]
  right_inv f := by
    funext i
    cases i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]
    | cast j => simp only [Fin.snoc_castSucc]

/-- Peeling the last coordinate off `PMF.piFin` via `finSnocEquiv` yields `indepCoupling`. -/
private theorem piFin_succ_eq_map_snoc :
    ∀ {k : ℕ} {Ω : Fin (k + 1) → Type*} (P : (i : Fin (k + 1)) → PMF (Ω i)),
      piFin P =
        (indepCoupling (piFin fun i : Fin k => P i.castSucc) (P (Fin.last k))).map
          (finSnocEquiv Ω)
  | 0, Ω, P => by
    simp only [piFin, indepCoupling, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    congr 1
    funext a
    congr 1
    funext i
    fin_cases i
    rfl
  | k + 1, Ω, P => by
    have ih := piFin_succ_eq_map_snoc (fun j : Fin (k + 1) => P j.succ)
    change (P 0).bind (fun a => (piFin fun j : Fin (k + 1) => P j.succ).map (Fin.cons a)) = _
    rw [ih]
    simp only [indepCoupling, piFin, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    congr 1
    funext a
    congr 1
    funext v
    congr 1
    funext b
    congr 1
    funext i
    cases i using Fin.cases with
    | zero =>
      change a = Fin.snoc (Fin.cons a v) b (0 : Fin (k + 1)).castSucc
      simp only [Fin.snoc_castSucc]
      rfl
    | succ j =>
      cases j using Fin.lastCases with
      | last =>
        simp only [finSnocEquiv, Equiv.coe_fn_mk, Fin.cons_succ]
        change Fin.snoc (α := fun j : Fin (k + 1) => Ω j.succ) v b (Fin.last k) =
          Fin.snoc (Fin.cons a v) b (Fin.last (k + 1))
        simp only [Fin.snoc_last]
      | cast m =>
        simp only [finSnocEquiv, Equiv.coe_fn_mk, Fin.cons_succ]
        change Fin.snoc (α := fun j : Fin (k + 1) => Ω j.succ) v b m.castSucc =
          Fin.snoc (Fin.cons a v) b m.succ.castSucc
        simp only [Fin.snoc_castSucc]
        rfl

/-- The privacy loss distribution of `piFin (fun i : Fin k => P i)` against
`piFin (fun i : Fin k => Q i)` is the `k`-fold convolution
`pldConvRange (fun i => privacyLossDist (P i) (Q i)) k`. -/
theorem privacyLossDist_piFin {Ω : ℕ → Type*} (P Q : (i : ℕ) → PMF (Ω i)) (k : ℕ) :
    privacyLossDist (piFin fun i : Fin k => P i) (piFin fun i : Fin k => Q i) =
      pldConvRange (fun i => privacyLossDist (P i) (Q i)) k := by
  induction k with
  | zero =>
    exact privacyLossDist_self (PMF.pure fun i : Fin 0 => i.elim0)
  | succ k ih =>
    rw [piFin_succ_eq_map_snoc (fun i : Fin (k + 1) => P i),
      piFin_succ_eq_map_snoc (fun i : Fin (k + 1) => Q i),
      privacyLossDist_map_equiv, privacyLossDist_indepCoupling, pldConvRange_succ]
    exact congrArg (fun μ => pldConv μ (privacyLossDist (P k) (Q k))) ih

/-- **`k`-fold adaptive composition of dominating pairs**
[ZhuDongWang2022, Theorem 10; DoroshenkoGhaziKamathKumarManurangsi2022, Theorem 2.4]:
if every round with prior transcript `history` of length `< k` is dominated by
`(P history.length, Q history.length)`, then `adaptiveComposition M k` is dominated by the
independent product `(piFin fun i : Fin k => P i, piFin fun i : Fin k => Q i)`. -/
theorem IsDominatingPair.adaptiveComposition {Adj : D → D → Prop} {M : List R → D → PMF R}
    {Ω : ℕ → Type*} {P Q : (i : ℕ) → PMF (Ω i)} {k : ℕ}
    (hdom : ∀ history : List R, history.length < k →
      IsDominatingPair Adj (M history) (P history.length) (Q history.length)) :
    IsDominatingPair Adj (Privacy.adaptiveComposition M k)
      (piFin fun i : Fin k => P i) (piFin fun i : Fin k => Q i) := by
  induction k with
  | zero =>
    intro x y _ c
    rw [adaptiveComposition_zero, adaptiveComposition_zero, piFin, piFin]
    simp only [hockeyStick_def, PMF.pure_apply]
    rw [tsum_eq_single ([] : List R) (fun l hl => by simp [hl]),
      tsum_eq_single (fun i : Fin 0 => i.elim0) (fun u hu => by
        exact absurd (Subsingleton.elim u _) hu)]
    simp
  | succ k ih =>
    have hprev := ih fun history hl => hdom history (Nat.lt_succ_of_lt hl)
    intro x y hxy
    have hstep : HockeyStickDominates
        ((Privacy.adaptiveComposition M k x).bind fun history => (M history x).map (history, ·))
        ((Privacy.adaptiveComposition M k y).bind fun history => (M history y).map (history, ·))
        (indepCoupling (piFin fun i : Fin k => P i) (P k))
        (indepCoupling (piFin fun i : Fin k => Q i) (Q k)) := by
      refine (hprev hxy).bind_pair fun history hsupp => ?_
      have hlen : history.length = k :=
        length_of_mem_support_adaptiveComposition M k x hsupp
      have hcur := hdom history (hlen ▸ Nat.lt_succ_self k) hxy
      rwa [hlen] at hcur
    have hmap := hstep.map (fun pair : List R × R => pair.2 :: pair.1)
    have hEq (z : D) :
        ((Privacy.adaptiveComposition M k z).bind fun history =>
            (M history z).map (history, ·)).map (fun pair : List R × R => pair.2 :: pair.1) =
          Privacy.adaptiveComposition M (k + 1) z := by
      rw [adaptiveComposition_succ_eq_map]
      simp only [monad_bind_eq_bind, monad_pure_eq_pure, PMF.map]
      rfl
    rw [hEq x, hEq y] at hmap
    refine hmap.trans ?_
    rw [hockeyStickDominates_iff_pldDelta_le]
    intro ε
    rw [piFin_succ_eq_map_snoc (fun i : Fin (k + 1) => P i),
      piFin_succ_eq_map_snoc (fun i : Fin (k + 1) => Q i), privacyLossDist_map_equiv]
    exact le_rfl

/-- **Adaptive `k`-fold composition privacy via PLD convolution**
[ZhuDongWang2022, Theorem 10; DoroshenkoGhaziKamathKumarManurangsi2022, §2.5]:
if each adaptive round `i < k` is dominated by `(P i, Q i)`, then `adaptiveComposition M k` is
`(ε, δ)`-differentially private whenever the `k`-fold PLD convolution evaluates to at most `δ` at
`ε`. -/
theorem differentiallyPrivate_adaptiveComposition_of_dominating {Adj : D → D → Prop}
    {M : List R → D → PMF R} {Ω : ℕ → Type*} {P Q : (i : ℕ) → PMF (Ω i)} {k : ℕ}
    (hdom : ∀ history : List R, history.length < k →
      IsDominatingPair Adj (M history) (P history.length) (Q history.length))
    {ε : ℝ} {δ : ℝ≥0∞}
    (hδ : pldDelta (pldConvRange (fun i => privacyLossDist (P i) (Q i)) k) ε ≤ δ) :
    DifferentiallyPrivate Adj (adaptiveComposition M k) ε δ :=
  (IsDominatingPair.adaptiveComposition hdom).differentiallyPrivate
    (by rwa [privacyLossDist_piFin])

/-- Homogeneous specialization: if every adaptive round `history` with `history.length < k` is
dominated by the same pair `(P, Q)`, then `adaptiveComposition M k` is `(ε, δ)`-DP whenever
`pldDelta (pldPow (privacyLossDist P Q) k) ε ≤ δ`
[ZhuDongWang2022, Theorem 10; KoskelaJalkoPredigerHonkela2021, Theorem 5]. -/
theorem differentiallyPrivate_adaptiveComposition_of_dominating_homog {Adj : D → D → Prop}
    {M : List R → D → PMF R} {P Q : PMF Ω} {k : ℕ}
    (hdom : ∀ history : List R, history.length < k → IsDominatingPair Adj (M history) P Q)
    {ε : ℝ} {δ : ℝ≥0∞}
    (hδ : pldDelta (pldPow (privacyLossDist P Q) k) ε ≤ δ) :
    DifferentiallyPrivate Adj (adaptiveComposition M k) ε δ :=
  differentiallyPrivate_adaptiveComposition_of_dominating
    (P := fun _ => P) (Q := fun _ => Q) hdom hδ

end DominatingPairs

/-! ### Pessimistic and optimistic discretization via stochastic domination -/

section Discretization

/-- First-order stochastic domination on `WithTop ℝ` implies pointwise dominance of privacy
profiles `pldDelta`. -/
theorem pldDelta_le_of_stochasticallyDominates {μ ν : PMF (WithTop ℝ)}
    (h : StochasticallyDominates ν μ) (ε : ℝ) :
    pldDelta μ ε ≤ pldDelta ν ε :=
  h.tsum_mul_le (pldWeight_mono ε)

/-- Additive PLD convolution preserves first-order stochastic domination. -/
theorem stochasticallyDominates_pldConv {μ₁ μ₂ ν₁ ν₂ : PMF (WithTop ℝ)}
    (h₁ : StochasticallyDominates ν₁ μ₁) (h₂ : StochasticallyDominates ν₂ μ₂) :
    StochasticallyDominates (pldConv ν₁ ν₂) (pldConv μ₁ μ₂) :=
  h₁.bind_add h₂

/-- Heterogeneous `k`-fold PLD convolution preserves first-order stochastic domination. -/
theorem stochasticallyDominates_pldConvRange {μ ν : ℕ → PMF (WithTop ℝ)} {k : ℕ}
    (h : ∀ i < k, StochasticallyDominates (ν i) (μ i)) :
    StochasticallyDominates (pldConvRange ν k) (pldConvRange μ k) := by
  induction k with
  | zero => exact StochasticallyDominates.refl _
  | succ k ih =>
    exact stochasticallyDominates_pldConv
      (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h k (Nat.lt_succ_self k))

/-- Homogeneous `k`-fold PLD self-convolution preserves first-order stochastic domination. -/
theorem stochasticallyDominates_pldPow {μ ν : PMF (WithTop ℝ)}
    (h : StochasticallyDominates ν μ) (k : ℕ) :
    StochasticallyDominates (pldPow ν k) (pldPow μ k) :=
  stochasticallyDominates_pldConvRange fun _ _ => h

/-- Pushing a distribution pointwise along `f ≤ g` yields first-order stochastic domination. -/
private theorem stochasticallyDominates_map_of_le_map (μ : PMF (WithTop ℝ))
    {f g : WithTop ℝ → WithTop ℝ} (h : ∀ s, f s ≤ g s) :
    StochasticallyDominates (μ.map g) (μ.map f) := by
  intro U hU
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  exact MeasureTheory.OuterMeasure.mono _ fun s hs => hU (h s) hs

/-- Pessimistic upward rounding to the uniform grid `Δ · ℤ ∪ {⊤}` for `0 < Δ` (identity when
`Δ ≤ 0`) [KoskelaJalkoPredigerHonkela2021, §4.2, eq. (4.3)]. -/
@[expose] noncomputable def ceilGrid (Δ : ℝ) : WithTop ℝ → WithTop ℝ
  | ⊤ => ⊤
  | (r : ℝ) => if 0 < Δ then ((⌈r / Δ⌉ : ℤ) * Δ : ℝ) else (r : ℝ)

/-- Optimistic downward rounding to the uniform grid `Δ · ℤ ∪ {⊤}` for `0 < Δ` (identity when
`Δ ≤ 0`) [KoskelaJalkoPredigerHonkela2021, §4.2, eq. (4.3)]. -/
@[expose] noncomputable def floorGrid (Δ : ℝ) : WithTop ℝ → WithTop ℝ
  | ⊤ => ⊤
  | (r : ℝ) => if 0 < Δ then ((⌊r / Δ⌋ : ℤ) * Δ : ℝ) else (r : ℝ)

theorem le_ceilGrid (Δ : ℝ) (s : WithTop ℝ) : s ≤ ceilGrid Δ s := by
  cases s with
  | top => exact le_rfl
  | coe r =>
    simp only [ceilGrid]
    split_ifs with hΔ
    · exact WithTop.coe_le_coe.mpr ((div_le_iff₀ hΔ).mp (Int.le_ceil (r / Δ)))
    · exact le_rfl

theorem floorGrid_le (Δ : ℝ) (s : WithTop ℝ) : floorGrid Δ s ≤ s := by
  cases s with
  | top => exact le_rfl
  | coe r =>
    simp only [floorGrid]
    split_ifs with hΔ
    · exact WithTop.coe_le_coe.mpr ((le_div_iff₀ hΔ).mp (Int.floor_le (r / Δ)))
    · exact le_rfl

/-- For `0 ≤ Δ`, upward grid rounding adds at most `Δ` pointwise. -/
theorem ceilGrid_le_add {Δ : ℝ} (hΔ : 0 ≤ Δ) (s : WithTop ℝ) :
    ceilGrid Δ s ≤ s + (Δ : WithTop ℝ) := by
  cases s with
  | top => simp [ceilGrid]
  | coe r =>
    rw [← WithTop.coe_add]
    simp only [ceilGrid]
    split_ifs with hpos
    · refine WithTop.coe_le_coe.mpr ?_
      have hlt : ((⌈r / Δ⌉ : ℤ) : ℝ) < r / Δ + 1 := Int.ceil_lt_add_one (r / Δ)
      have hmul : ((⌈r / Δ⌉ : ℤ) : ℝ) * Δ < (r / Δ + 1) * Δ :=
        mul_lt_mul_of_pos_right hlt hpos
      rw [add_mul, div_mul_cancel₀ _ hpos.ne', one_mul] at hmul
      exact hmul.le
    · exact WithTop.coe_le_coe.mpr (by linarith)

/-- For `0 ≤ Δ`, downward grid rounding subtracts at most `Δ` pointwise. -/
theorem le_floorGrid_add {Δ : ℝ} (hΔ : 0 ≤ Δ) (s : WithTop ℝ) :
    s ≤ floorGrid Δ s + (Δ : WithTop ℝ) := by
  cases s with
  | top => simp [floorGrid]
  | coe r =>
    simp only [floorGrid]
    split_ifs with hpos
    · rw [← WithTop.coe_add]
      refine WithTop.coe_le_coe.mpr ?_
      have hlt : r / Δ - 1 < ((⌊r / Δ⌋ : ℤ) : ℝ) := Int.sub_one_lt_floor (r / Δ)
      have hmul : (r / Δ - 1) * Δ < ((⌊r / Δ⌋ : ℤ) : ℝ) * Δ :=
        mul_lt_mul_of_pos_right hlt hpos
      rw [sub_mul, div_mul_cancel₀ _ hpos.ne', one_mul] at hmul
      linarith
    · rw [← WithTop.coe_add]
      exact WithTop.coe_le_coe.mpr (by linarith)

/-- **Optimistic downward discretization lower bound**
[KoskelaJalkoPredigerHonkela2021, Lemma 6 & Lemma B.1]. -/
theorem pldDelta_floorGrid_le (μ : PMF (WithTop ℝ)) (Δ ε : ℝ) :
    pldDelta (μ.map (floorGrid Δ)) ε ≤ pldDelta μ ε :=
  pldDelta_le_of_stochasticallyDominates
    (by simpa only [PMF.map_id] using
      stochasticallyDominates_map_of_le_map μ (g := id) (floorGrid_le Δ)) ε

/-- **Pessimistic upward discretization upper bound**
[KoskelaJalkoPredigerHonkela2021, Lemma 6 & Lemma B.1]. -/
theorem pldDelta_le_ceilGrid (μ : PMF (WithTop ℝ)) (Δ ε : ℝ) :
    pldDelta μ ε ≤ pldDelta (μ.map (ceilGrid Δ)) ε :=
  pldDelta_le_of_stochasticallyDominates
    (by simpa only [PMF.map_id] using
      stochasticallyDominates_map_of_le_map μ (f := id) (le_ceilGrid Δ)) ε

/-- Heterogeneous `k`-fold convolved optimistic discretization lower bound. -/
theorem pldDelta_pldConvRange_floorGrid_le (μ : ℕ → PMF (WithTop ℝ)) (Δ : ℝ) (k : ℕ) (ε : ℝ) :
    pldDelta (pldConvRange (fun i => (μ i).map (floorGrid Δ)) k) ε ≤
      pldDelta (pldConvRange μ k) ε :=
  pldDelta_le_of_stochasticallyDominates
    (stochasticallyDominates_pldConvRange fun i _ => by
      simpa only [PMF.map_id] using
        stochasticallyDominates_map_of_le_map (μ i) (g := id) (floorGrid_le Δ)) ε

/-- Heterogeneous `k`-fold convolved pessimistic discretization upper bound. -/
theorem pldDelta_pldConvRange_le_ceilGrid (μ : ℕ → PMF (WithTop ℝ)) (Δ : ℝ) (k : ℕ) (ε : ℝ) :
    pldDelta (pldConvRange μ k) ε ≤
      pldDelta (pldConvRange (fun i => (μ i).map (ceilGrid Δ)) k) ε :=
  pldDelta_le_of_stochasticallyDominates
    (stochasticallyDominates_pldConvRange fun i _ => by
      simpa only [PMF.map_id] using
        stochasticallyDominates_map_of_le_map (μ i) (f := id) (le_ceilGrid Δ)) ε

/-- **`k`-fold convolved optimistic discretization lower bound**
[KoskelaJalkoPredigerHonkela2021, Corollary B.2]. -/
theorem pldDelta_pldPow_floorGrid_le (μ : PMF (WithTop ℝ)) (Δ : ℝ) (k : ℕ) (ε : ℝ) :
    pldDelta (pldPow (μ.map (floorGrid Δ)) k) ε ≤ pldDelta (pldPow μ k) ε :=
  pldDelta_pldConvRange_floorGrid_le (fun _ => μ) Δ k ε

/-- **`k`-fold convolved pessimistic discretization upper bound**
[KoskelaJalkoPredigerHonkela2021, Corollary B.2]. -/
theorem pldDelta_le_pldPow_ceilGrid (μ : PMF (WithTop ℝ)) (Δ : ℝ) (k : ℕ) (ε : ℝ) :
    pldDelta (pldPow μ k) ε ≤ pldDelta (pldPow (μ.map (ceilGrid Δ)) k) ε :=
  pldDelta_pldConvRange_le_ceilGrid (fun _ => μ) Δ k ε

/-- **Quantitative grid-width upper bound under `k`-fold convolution**: for `0 ≤ Δ`, rounding
upward to step size `Δ` before `k`-fold self-convolution inflates `pldDelta` at `ε` by at most
shifting the privacy parameter to `ε - k * Δ`. -/
theorem pldDelta_pldPow_ceilGrid_le_shift (μ : PMF (WithTop ℝ)) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (k : ℕ) (ε : ℝ) :
    pldDelta (pldPow (μ.map (ceilGrid Δ)) k) ε ≤ pldDelta (pldPow μ k) (ε - k * Δ) := by
  have hpow := stochasticallyDominates_pldPow
    (stochasticallyDominates_map_of_le_map μ (ceilGrid_le_add hΔ)) k
  rw [pldPow_map_add_const] at hpow
  exact (pldDelta_le_of_stochasticallyDominates hpow ε).trans_eq
    (pldDelta_map_add_const (pldPow μ k) (k * Δ) ε)

/-- **Quantitative grid-width lower bound under `k`-fold convolution**: for `0 ≤ Δ`, rounding
downward to step size `Δ` before `k`-fold self-convolution lowers `pldDelta` at `ε` by at most
shifting the privacy parameter to `ε + k * Δ`. -/
theorem pldDelta_shift_le_pldPow_floorGrid (μ : PMF (WithTop ℝ)) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (k : ℕ) (ε : ℝ) :
    pldDelta (pldPow μ k) (ε + k * Δ) ≤ pldDelta (pldPow (μ.map (floorGrid Δ)) k) ε := by
  have hstep : StochasticallyDominates ((μ.map (floorGrid Δ)).map (· + (Δ : WithTop ℝ))) μ := by
    rw [PMF.map_comp]
    simpa only [PMF.map_id, Function.comp_def] using
      stochasticallyDominates_map_of_le_map μ (f := id) (le_floorGrid_add hΔ)
  have hpow := stochasticallyDominates_pldPow hstep k
  rw [pldPow_map_add_const] at hpow
  have hdel := pldDelta_le_of_stochasticallyDominates hpow (ε + k * Δ)
  rwa [pldDelta_map_add_const, add_sub_cancel_right] at hdel

/-- **End-to-end sound discretized adaptive PLD accounting**: if each adaptive round `i < k` is
dominated by `(P i, Q i)` and each per-round PLD is rounded upward by any map `f i` with
`∀ s, s ≤ f i s` (in particular `ceilGrid Δ`), then any upper bound `δ` on the `k`-fold
convolution of the rounded PLDs certifies `(ε, δ)`-DP for `adaptiveComposition M k`
[ZhuDongWang2022, Theorem 10; DoroshenkoGhaziKamathKumarManurangsi2022, §2.5;
KoskelaJalkoPredigerHonkela2021, Lemma 6 & Corollary B.2]. -/
theorem differentiallyPrivate_adaptiveComposition_of_pessimistic {D R : Type*}
    {Adj : D → D → Prop} {M : List R → D → PMF R}
    {Ω : ℕ → Type*} {P Q : (i : ℕ) → PMF (Ω i)} {k : ℕ}
    (hdom : ∀ history : List R, history.length < k →
      IsDominatingPair Adj (M history) (P history.length) (Q history.length))
    (f : ℕ → WithTop ℝ → WithTop ℝ) (hf : ∀ i < k, ∀ s, s ≤ f i s)
    {ε : ℝ} {δ : ℝ≥0∞}
    (hδ : pldDelta (pldConvRange (fun i => (privacyLossDist (P i) (Q i)).map (f i)) k) ε ≤ δ) :
    DifferentiallyPrivate Adj (adaptiveComposition M k) ε δ :=
  differentiallyPrivate_adaptiveComposition_of_dominating hdom <|
    (pldDelta_le_of_stochasticallyDominates
      (stochasticallyDominates_pldConvRange fun i hi => by
        simpa only [PMF.map_id] using
          stochasticallyDominates_map_of_le_map _ (f := id) (hf i hi)) ε).trans hδ

end Discretization

/-! ### Non-vacuous concrete witnesses -/

section Witnesses

open scoped unitInterval

private noncomputable def rrThreeFourths : I := ⟨3 / 4, by norm_num, by norm_num⟩
private noncomputable def rrTrue : PMF Bool := randomizedResponseLaw rrThreeFourths true
private noncomputable def rrFalse : PMF Bool := randomizedResponseLaw rrThreeFourths false

private theorem rrTrue_true : rrTrue true = ENNReal.ofReal (3 / 4) := by
  simp [rrTrue, randomizedResponseLaw_apply, rrThreeFourths]

private theorem rrTrue_false : rrTrue false = ENNReal.ofReal (1 / 4) := by
  simp only [rrTrue, randomizedResponseLaw_apply, Bool.false_eq_true, ↓reduceIte, rrThreeFourths]
  norm_num

private theorem rrFalse_true : rrFalse true = ENNReal.ofReal (1 / 4) := by
  simp only [rrFalse, randomizedResponseLaw_apply, Bool.true_eq_false, ↓reduceIte, rrThreeFourths]
  norm_num

private theorem rrFalse_false : rrFalse false = ENNReal.ofReal (3 / 4) := by
  simp [rrFalse, randomizedResponseLaw_apply, rrThreeFourths]

private theorem privacyLoss_rr_true :
    privacyLoss rrTrue rrFalse true = (Real.log 3 : ℝ) := by
  have hp : rrTrue true ≠ 0 := by
    rw [rrTrue_true]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hq : rrFalse true ≠ 0 := by
    rw [rrFalse_true]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  rw [privacyLoss_of_ne_zero hp hq, rrTrue_true, rrFalse_true,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private theorem privacyLoss_rr_false :
    privacyLoss rrTrue rrFalse false = (-Real.log 3 : ℝ) := by
  have hp : rrTrue false ≠ 0 := by
    rw [rrTrue_false]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hq : rrFalse false ≠ 0 := by
    rw [rrFalse_false]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  rw [privacyLoss_of_ne_zero hp hq, rrTrue_false, rrFalse_false,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  rw [show ((1 / 4 : ℝ) / (3 / 4)) = (3 : ℝ)⁻¹ by norm_num, Real.log_inv]

private theorem pldDelta_rr_eq (ε : ℝ) :
    pldDelta (privacyLossDist rrTrue rrFalse) ε =
      ENNReal.ofReal (3 / 4) * ENNReal.ofReal (1 - Real.exp (ε - Real.log 3)) +
        ENNReal.ofReal (1 / 4) * ENNReal.ofReal (1 - Real.exp (ε + Real.log 3)) := by
  rw [privacyLossDist, pldDelta_map, tsum_fintype, Fintype.sum_bool, rrTrue_true, rrTrue_false,
    privacyLoss_rr_true, privacyLoss_rr_false, pldWeight_coe, pldWeight_coe, sub_neg_eq_add]

private theorem pldDelta_pure_zero_le_rr (ε : ℝ) :
    pldDelta (PMF.pure (0 : WithTop ℝ)) ε ≤ pldDelta (privacyLossDist rrTrue rrFalse) ε := by
  rw [← WithTop.coe_zero, pldDelta_pure_coe, pldDelta_rr_eq]
  by_cases hε : 0 ≤ ε
  · rw [sub_zero, ENNReal.ofReal_eq_zero.mpr (by linarith [Real.one_le_exp hε])]
    exact zero_le
  · have hε' : ε < 0 := not_le.mp hε
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have h34 : 0 ≤ (3 / 4 : ℝ) := by norm_num
    have h14 : 0 ≤ (1 / 4 : ℝ) := by norm_num
    have h1 : 0 ≤ 1 - Real.exp (ε - Real.log 3) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    rw [← ENNReal.ofReal_mul h34, ← ENNReal.ofReal_mul h14]
    have hpos : (0 : ℝ) < 3 := by norm_num
    by_cases h2 : 0 ≤ 1 - Real.exp (ε + Real.log 3)
    · rw [← ENNReal.ofReal_add (mul_nonneg h34 h1) (mul_nonneg h14 h2)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [sub_zero, Real.exp_sub, Real.exp_add, Real.exp_log hpos]
      linarith
    · have hzero : ENNReal.ofReal (1 / 4 * (1 - Real.exp (ε + Real.log 3))) = 0 :=
        ENNReal.ofReal_eq_zero.mpr (by nlinarith)
      rw [hzero, add_zero]
      refine ENNReal.ofReal_le_ofReal ?_
      have hge : 1 ≤ Real.exp (ε + Real.log 3) := by linarith
      rw [Real.exp_add, Real.exp_log hpos] at hge
      rw [sub_zero, Real.exp_sub, Real.exp_log hpos]
      linarith

private theorem isDominatingPair_rr :
    IsDominatingPair (fun _ _ => True) (randomizedResponseLaw rrThreeFourths) rrTrue rrFalse := by
  intro x y _
  cases x <;> cases y
  · rw [hockeyStickDominates_iff_pldDelta_le]
    intro ε
    rw [privacyLossDist_self]
    exact pldDelta_pure_zero_le_rr ε
  · rw [hockeyStickDominates_iff_pldDelta_le]
    intro ε
    let eNot : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
    have hmap (b : Bool) :
        randomizedResponseLaw rrThreeFourths (!b) =
          (randomizedResponseLaw rrThreeFourths b).map eNot := by
      ext a
      rw [map_equiv_apply, randomizedResponseLaw_apply, randomizedResponseLaw_apply]
      cases b <;> cases a <;> simp [eNot]
    have heq : privacyLossDist rrFalse rrTrue = privacyLossDist rrTrue rrFalse := by
      change privacyLossDist (randomizedResponseLaw rrThreeFourths (!true))
          (randomizedResponseLaw rrThreeFourths (!false)) = _
      rw [hmap true, hmap false, privacyLossDist_map_equiv]
      rfl
    change pldDelta (privacyLossDist rrFalse rrTrue) ε ≤ _
    rw [heq]
  · exact HockeyStickDominates.refl rrTrue rrFalse
  · rw [hockeyStickDominates_iff_pldDelta_le]
    intro ε
    rw [privacyLossDist_self]
    exact pldDelta_pure_zero_le_rr ε

/-- Exact binary randomized response PLD evaluations (`p = 3 / 4`) and strict falsification
[KoskelaJalkoPredigerHonkela2021, §3.2, p. 5]: `δ(0) = 1 / 2`, `δ(ln 2) = 1 / 4`, `δ(ln 3) = 0`,
and `randomizedResponseLaw (3 / 4)` is strictly NOT `(ln 2, 1 / 5)`-DP. -/
private example :
    pldDelta (privacyLossDist rrTrue rrFalse) 0 = ENNReal.ofReal (1 / 2) ∧
      pldDelta (privacyLossDist rrTrue rrFalse) (Real.log 2) = ENNReal.ofReal (1 / 4) ∧
      pldDelta (privacyLossDist rrTrue rrFalse) (Real.log 3) = 0 ∧
      ¬ DifferentiallyPrivate (fun _ _ => True) (randomizedResponseLaw rrThreeFourths)
          (Real.log 2) (ENNReal.ofReal (1 / 5)) := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h0 : pldDelta (privacyLossDist rrTrue rrFalse) 0 = ENNReal.ofReal (1 / 2) := by
    rw [pldDelta_rr_eq, zero_sub, zero_add, Real.exp_neg, Real.exp_log h3,
      ENNReal.ofReal_eq_zero.mpr (by norm_num : 1 - (3 : ℝ) ≤ 0), mul_zero, add_zero,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hlog2 : pldDelta (privacyLossDist rrTrue rrFalse) (Real.log 2) = ENNReal.ofReal (1 / 4) := by
    rw [pldDelta_rr_eq, Real.exp_sub, Real.exp_add, Real.exp_log h2, Real.exp_log h3,
      ENNReal.ofReal_eq_zero.mpr (by norm_num : 1 - (2 : ℝ) * 3 ≤ 0), mul_zero, add_zero,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hlog3 : pldDelta (privacyLossDist rrTrue rrFalse) (Real.log 3) = 0 := by
    rw [pldDelta_rr_eq, sub_self, Real.exp_zero, Real.exp_add, Real.exp_log h3,
      ENNReal.ofReal_eq_zero.mpr (by norm_num : 1 - (3 : ℝ) * 3 ≤ 0)]
    simp
  refine ⟨h0, hlog2, hlog3, fun hdp => ?_⟩
  have hle := differentiallyPrivate_iff_pldDelta_le.mp hdp (x := true) (y := false) trivial
  change pldDelta (privacyLossDist rrTrue rrFalse) (Real.log 2) ≤ ENNReal.ofReal (1 / 5) at hle
  rw [hlog2, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hle
  linarith

/-- Exact 2-fold PLD convolution and genuinely adaptive 2-round composition witness: round 0 runs
randomized response on `x`, and round 1 adaptively flips `!x` when round 0 returns `false`.
Exact 2-fold PLD convolution certifies `(ln 3, 3 / 8)`-DP (with `3 / 8 < 1`). -/
private example :
    let adaptiveRR : List Bool → Bool → PMF Bool := fun history x =>
      match history with
      | false :: _ => randomizedResponseLaw rrThreeFourths (!x)
      | _ => randomizedResponseLaw rrThreeFourths x
    pldDelta (pldPow (privacyLossDist rrTrue rrFalse) 2) (Real.log 3) = ENNReal.ofReal (3 / 8) ∧
      ENNReal.ofReal (3 / 8) < 1 ∧
      DifferentiallyPrivate (fun _ _ => True) (adaptiveComposition adaptiveRR 2)
        (Real.log 3) (ENNReal.ofReal (3 / 8)) := by
  intro adaptiveRR
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hconv :
      pldDelta (pldPow (privacyLossDist rrTrue rrFalse) 2) (Real.log 3) =
        ENNReal.ofReal (3 / 8) := by
    have hpow2 : pldPow (privacyLossDist rrTrue rrFalse) 2 =
        pldConv (privacyLossDist rrTrue rrFalse) (privacyLossDist rrTrue rrFalse) := by
      rw [pldPow_succ, pldPow_succ, pldPow_zero, pldConv_pure_zero_left]
    rw [hpow2, pldDelta, pldConv, tsum_bind_mul]
    simp_rw [tsum_map_mul, privacyLossDist, tsum_map_mul, tsum_fintype, Fintype.sum_bool,
      privacyLoss_rr_true, privacyLoss_rr_false, ← WithTop.coe_add, pldWeight_coe,
      rrTrue_true, rrTrue_false]
    have hw_tt : ENNReal.ofReal (1 - Real.exp (Real.log 3 - (Real.log 3 + Real.log 3))) =
        ENNReal.ofReal (2 / 3) := by
      rw [show Real.log 3 - (Real.log 3 + Real.log 3) = -Real.log 3 by ring, Real.exp_neg,
        Real.exp_log h3]
      norm_num
    have hw_tf : ENNReal.ofReal (1 - Real.exp (Real.log 3 - (Real.log 3 + -Real.log 3))) = 0 := by
      rw [add_neg_cancel, sub_zero, Real.exp_log h3, ENNReal.ofReal_eq_zero]
      norm_num
    have hw_ft : ENNReal.ofReal (1 - Real.exp (Real.log 3 - (-Real.log 3 + Real.log 3))) = 0 := by
      rw [neg_add_cancel, sub_zero, Real.exp_log h3, ENNReal.ofReal_eq_zero]
      norm_num
    have hw_ff : ENNReal.ofReal (1 - Real.exp (Real.log 3 - (-Real.log 3 + -Real.log 3))) = 0 := by
      rw [show Real.log 3 - (-Real.log 3 + -Real.log 3) = Real.log 3 + Real.log 3 + Real.log 3 by
        ring, Real.exp_add, Real.exp_add, Real.exp_log h3, ENNReal.ofReal_eq_zero]
      norm_num
    rw [hw_tt, hw_tf, hw_ft, hw_ff]
    simp only [mul_zero, add_zero]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hdom : ∀ history : List Bool, history.length < 2 →
      IsDominatingPair (fun _ _ => True) (adaptiveRR history) rrTrue rrFalse := by
    intro history _
    cases history with
    | nil => exact isDominatingPair_rr
    | cons b _ =>
      cases b
      · exact isDominatingPair_rr.comp Bool.not fun _ _ _ => trivial
      · exact isDominatingPair_rr
  refine ⟨hconv, ?_,
    differentiallyPrivate_adaptiveComposition_of_dominating_homog hdom hconv.le⟩
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by norm_num)

private theorem pldDelta_rr_map_at_one (f : WithTop ℝ → WithTop ℝ)
    (hneg : f ((-Real.log 3 : ℝ) : WithTop ℝ) ≤ (1 : ℝ)) :
    pldDelta ((privacyLossDist rrTrue rrFalse).map f) 1 =
      ENNReal.ofReal (3 / 4) * pldWeight 1 (f (Real.log 3 : WithTop ℝ)) := by
  rw [pldDelta_map, privacyLossDist, tsum_map_mul, tsum_fintype, Fintype.sum_bool,
    privacyLoss_rr_true, privacyLoss_rr_false, rrTrue_true]
  have hw0 : pldWeight 1 (f ((-Real.log 3 : ℝ) : WithTop ℝ)) = 0 :=
    le_antisymm ((pldWeight_mono 1 hneg).trans_eq (pldWeight_coe_of_le le_rfl)) zero_le
  rw [hw0, mul_zero, add_zero]

/-- Strict optimistic/pessimistic uniform-grid separation (`Δ = 1`) and sound discretized
adaptive accounting: since `1 < ln 3 < 2`, `floorGrid 1 (ln 3) = 1` and `ceilGrid 1 (ln 3) = 2`,
strictly separating `0 = δ_floor(1) < δ(1) < δ_ceil(1)`, and `ceilGrid 1` certifies the 2-round
adaptive mechanism via `differentiallyPrivate_adaptiveComposition_of_pessimistic`. -/
private example :
    let μ := privacyLossDist rrTrue rrFalse
    pldDelta (μ.map (floorGrid 1)) 1 < pldDelta μ 1 ∧
      pldDelta μ 1 < pldDelta (μ.map (ceilGrid 1)) 1 ∧
      DifferentiallyPrivate (fun _ _ => True)
        (adaptiveComposition (fun _ => randomizedResponseLaw rrThreeFourths) 2) 1
        (pldDelta (pldPow (μ.map (ceilGrid 1)) 2) 1) := by
  intro μ
  have h1lt : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hlt2 : Real.log 3 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith
  have hfloor_pos : floorGrid 1 (Real.log 3 : WithTop ℝ) = (1 : ℝ) := by
    simp only [floorGrid, zero_lt_one, ↓reduceIte, div_one, mul_one]
    have hfl : ⌊Real.log 3⌋ = 1 := Int.floor_eq_iff.mpr ⟨by
        norm_num
        exact h1lt.le,
      by
        norm_num
        exact hlt2⟩
    simp [hfl]
  have hceil_pos : ceilGrid 1 (Real.log 3 : WithTop ℝ) = (2 : ℝ) := by
    simp only [ceilGrid, zero_lt_one, ↓reduceIte, div_one, mul_one]
    have hcl : ⌈Real.log 3⌉ = 2 := Int.ceil_eq_iff.mpr ⟨by
        norm_num
        exact h1lt,
      by
        norm_num
        exact hlt2.le⟩
    simp [hcl]
  have hμ_val :
      pldDelta μ 1 = ENNReal.ofReal (3 / 4 * (1 - Real.exp (1 - Real.log 3))) := by
    dsimp only [μ]
    have hneg : ENNReal.ofReal (1 - Real.exp (1 + Real.log 3)) = 0 :=
      ENNReal.ofReal_eq_zero.mpr
        (by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 1 + Real.log 3)])
    rw [pldDelta_rr_eq, hneg, mul_zero, add_zero, ← ENNReal.ofReal_mul (by norm_num)]
  have hfloor_val : pldDelta (μ.map (floorGrid 1)) 1 = 0 := by
    rw [pldDelta_rr_map_at_one (floorGrid 1)
      ((floorGrid_le 1 _).trans (WithTop.coe_le_coe.mpr (by linarith))),
      hfloor_pos, pldWeight_coe_of_le le_rfl, mul_zero]
  have hceil_val :
      pldDelta (μ.map (ceilGrid 1)) 1 = ENNReal.ofReal (3 / 4 * (1 - Real.exp (-1))) := by
    rw [pldDelta_rr_map_at_one (ceilGrid 1)
      ((ceilGrid_le_add zero_le_one _).trans (by
        rw [← WithTop.coe_add]
        exact WithTop.coe_le_coe.mpr (by linarith))),
      hceil_pos, pldWeight_coe, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hstrict1 : pldDelta (μ.map (floorGrid 1)) 1 < pldDelta μ 1 := by
    rw [hfloor_val, hμ_val, ENNReal.ofReal_pos]
    have : Real.exp (1 - Real.log 3) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith
  have hstrict2 : pldDelta μ 1 < pldDelta (μ.map (ceilGrid 1)) 1 := by
    rw [hμ_val, hceil_val]
    have hexp_lt : Real.exp (-1) < Real.exp (1 - Real.log 3) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hpos : 0 < 3 / 4 * (1 - Real.exp (-1)) := by
      have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      nlinarith
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by nlinarith)
  refine ⟨hstrict1, hstrict2,
    differentiallyPrivate_adaptiveComposition_of_pessimistic
      (P := fun _ => rrTrue) (Q := fun _ => rrFalse)
      (fun _ _ => isDominatingPair_rr) (fun _ => ceilGrid 1) (fun _ _ => le_ceilGrid 1) le_rfl⟩

/-- Disjoint-support infinite privacy loss (`⊤`) witness: `PMF.pure true` vs `PMF.pure false`
produces `privacyLossDist = PMF.pure ⊤`, `pldDelta = 1` for every `ε : ℝ`, `hockeyStick ⊤ = 1`,
and convolution preserves the unit atom at `⊤`. -/
private example (ε : ℝ) :
    privacyLossDist (PMF.pure true) (PMF.pure false) = PMF.pure ⊤ ∧
      pldDelta (privacyLossDist (PMF.pure true) (PMF.pure false)) ε = 1 ∧
      hockeyStick ⊤ (PMF.pure true) (PMF.pure false) = 1 ∧
      pldConv (privacyLossDist (PMF.pure true) (PMF.pure false))
        (privacyLossDist rrTrue rrFalse) ⊤ = 1 := by
  have hpld : privacyLossDist (PMF.pure true) (PMF.pure false) = PMF.pure ⊤ := by
    rw [privacyLossDist, PMF.pure_map]
    congr 1
    exact privacyLoss_of_q_eq_zero (by simp) (by simp)
  refine ⟨hpld, by rw [hpld, pldDelta_pure_top], ?_, ?_⟩
  · rw [← privacyLossDist_top_apply, hpld, PMF.pure_apply_self]
  · rw [pldConv_top_apply, hpld, PMF.pure_apply_self, tsub_self, zero_mul, tsub_zero]

end Witnesses

end Cslib.Privacy
