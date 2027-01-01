/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.GameTheory.Security.AdverseSelection
import CslibFrontier.GameTheory.Security.Interdependent
import CslibFrontier.GameTheory.Security.ProtocolAdoption
import CslibFrontier.GameTheory.Security.SystemReliability
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Positivity

set_option linter.privateModule false

/-!
# Checked instances and boundary witnesses for security economics games

Concrete, non-vacuous checks for `CslibFrontier.GameTheory.Security.SystemReliability`,
`CslibFrontier.GameTheory.Security.AdverseSelection`, and
`CslibFrontier.GameTheory.Security.Interdependent`:

1. **Smooth strictly concave reliability curve `P(z) = 1 - (z + 1)⁻¹`**:
   * Total-effort wrong-agent and strict underprovision witness (`val = ![9, 40]`,
     `unitCost = ![1, 5 / 2]`): unique pure Nash equilibrium `![0, 3]` vs. social optimum `![6, 0]`
     with disjoint contributor supports, plus Varian's Fact 8 liability rule restoring `![6, 0]`.
   * Weakest-link continuum `[0, 1]`, budget-balanced compensatory negligence due-care rule
     (`val = ![4, 32]`, `unitCost = ![1, 3]`, `zOpt = 2`, with off-equilibrium compensation,
     equal-split cost, budget-balance, and non-Nash checks at `![0, 2]` and `![0, 0]`), and the
     **`Fin 1` model-boundary witness** showing `![0]` is not a pure Nash equilibrium when
     `|ι| = 1` (`[Nontrivial ι]` in `isPureNash_weakestLinkGame_iff` is essential).
   * Fact 4 strict probability separation (`2 / 3 < 8 / 9`) and Fact 9 mutual strict-liability
     inadequacy (`val = ![32, 49]`, `unitCost = ![1, 8]`, `zOpt = 2`, `xOpt = 8`), paired with a
     non-identical balanced-ratio boundary witness (`val = ![18, 9]`, `unitCost = ![1, 2]`,
     `v_0 * c_0 = 18 = v_1 * c_1`) confirming sharpness of `v_1 * c_1 ≠ v_2 * c_2`.
   * Best-shot coexistence of the champion equilibrium `![0, 3]` and Varian's §3.3 **slacker
     equilibrium** `![2, 0]` (`val = ![9, 16]`, `unitCost = ![1, 1]`, where higher-ratio player `1`
     free-rides because `16 / 3 < 7`).
   * Tight `n` Price-of-Anarchy bound and `exists_totalEffortGame_socialCost_gt_mul` check
     retaining all validity conjuncts and exact profiles `0` and `Pi.single 0 1`.
   * Akerlof adverse-selection competitive equilibria (`IsAdverseSelectionEq`) vs. relaxed
     buyer-IR outcomes (`IsBuyerIROutcome`): positive pooling, lemons-only unraveling, and valid
     no-trade equilibria, paired with negative witnesses rejecting strictly positive-profit prices,
     spurious lemons-only exclusion when `v_L > c_H`, and low or negative no-trade prices.
2. **Kunreuther–Heal (2003) Table 2 (`p = 1/10, q = 4/5, L = 1000, c = 95`)**:
   * Coexistence of pure Nash equilibria `![true, true]` (cost `95`) and `![false, false]` (cost
     `172`), absence of asymmetric pure Nash equilibria, mixed Nash (`θ = 3 / 8`, cost `145`) vs.
     public-signal correlated equilibrium (cost `1145 / 8`, strict gain `15 / 8`), and Pigouvian tax
     `t = 4` making `![true, true]` the unique coarse correlated equilibrium.
3. **Heal–Kunreuther (2007) §5.2 3-airline 2-round tipping cascade (`c = ![75, 85, 90]`)**:
   * Seed `{2}` is **not** a 1-step critical coalition (`¬ IsCriticalCoalition {2}`), yet tips all
     three airlines in two waves (`TipsAll {2}`) to a self-enforcing pure Nash equilibrium.
4. **Source-defect counterexamples to unaligned-cost Heal–Kunreuther (2007) Theorem 3**:
   * `Fin 3` (`qExt = ![4/10, 3/10, 1/10]`, `c = ![89, 95, 59]`): `{1}` is a 1-step critical
     coalition while top-externality `{0}` is **not**, even though both `all false` and `all true`
     are pure Nash equilibria.
   * `Fin 4` (`qExt = ![4/10, 35/100, 14/100, 14/100]`, `c = ![70, 95, 85, 85]`): `{1}` tips all 4
     agents in 2 rounds (`TipsAll {1}`), whereas top-externality `{0}` stalls immediately
     (`¬ TipsAll {0}`).
   * Positive instantiation of `isCriticalCoalition_of_higher_contagion` under aligned reluctance.
-/


namespace CslibFrontierTests.GameTheory.SecurityEconomics

open Cslib.GameTheory Finset Function
open scoped NNReal

/-! ### 1. Smooth strictly concave reliability curve `P(z) = 1 - (z + 1)⁻¹` -/

/-- Smooth strictly concave reliability curve `P(z) = 1 - (z + 1)⁻¹` on `[0, ∞)`. -/
noncomputable def reliabilityCurve (z : ℝ) : ℝ := 1 - (z + 1)⁻¹

/-- Derivative `P'(z) = ((z + 1)^2)⁻¹` of `reliabilityCurve`. -/
noncomputable def reliabilityDeriv (z : ℝ) : ℝ := ((z + 1) ^ 2)⁻¹

theorem hasDerivAt_reliabilityCurve {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt reliabilityCurve (reliabilityDeriv t) t := by
  have h1 : HasDerivAt (fun z : ℝ => z + 1) 1 t := (hasDerivAt_id t).add_const 1
  have h2 := (hasDerivAt_const t (1 : ℝ)).sub (h1.inv (by linarith))
  exact h2.congr_deriv (by simp only [reliabilityDeriv]; ring)

theorem antitoneOn_reliabilityDeriv : AntitoneOn reliabilityDeriv (Set.Ici 0) := by
  intro x hx y _ hxy
  have hx0 : 0 ≤ x := hx
  have hpow : (x + 1) ^ 2 ≤ (y + 1) ^ 2 := by nlinarith
  exact inv_anti₀ (by positivity) hpow

theorem monotoneOn_reliabilityCurve : MonotoneOn reliabilityCurve (Set.Ici 0) := by
  intro x hx y _ hxy
  have hx0 : 0 ≤ x := hx
  simp only [reliabilityCurve]
  linarith [inv_anti₀ (by linarith : 0 < x + 1) (by linarith : x + 1 ≤ y + 1)]

theorem reliabilityCurve_le_one (z : ℝ≥0) : reliabilityCurve z ≤ 1 := by
  have hz : 0 ≤ (z : ℝ) := z.coe_nonneg
  have hpos : 0 ≤ ((z : ℝ) + 1)⁻¹ := inv_nonneg.mpr (by linarith)
  simp only [reliabilityCurve]
  linarith

theorem strictConcaveOn_reliabilityCurve : StrictConcaveOn ℝ (Set.Ici 0) reliabilityCurve := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hx1 : 0 < x + 1 := by linarith
  have hy1 : 0 < y + 1 := by linarith
  have hcomb1 : 0 < a * x + b * y + 1 := by positivity
  simp only [reliabilityCurve, smul_eq_mul]
  -- Equivalently `(a * x + b * y + 1)⁻¹ < a * (x + 1)⁻¹ + b * (y + 1)⁻¹`.
  have hdiff_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hpos_sq : 0 < a * b * (x - y) ^ 2 := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero hdiff_ne)
  have hnum : (x + 1) * (y + 1) <
      (a * (y + 1) + b * (x + 1)) * (a * x + b * y + 1) := by
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    linarith [show (a * (y + 1) + (1 - a) * (x + 1)) * (a * x + (1 - a) * y + 1) -
      (x + 1) * (y + 1) = a * (1 - a) * (x - y) ^ 2 by ring]
  have hdiv : (a * x + b * y + 1)⁻¹ < a * (x + 1)⁻¹ + b * (y + 1)⁻¹ := by
    have h1 : a * (x + 1)⁻¹ + b * (y + 1)⁻¹ =
        (a * (y + 1) + b * (x + 1)) / ((x + 1) * (y + 1)) := by
      field_simp [hx1.ne', hy1.ne']
    rw [← one_div, h1, div_lt_div_iff₀ hcomb1 (mul_pos hx1 hy1)]
    linarith
  linarith [show a * (1 - (x + 1)⁻¹) + b * (1 - (y + 1)⁻¹) =
    (a + b) - (a * (x + 1)⁻¹ + b * (y + 1)⁻¹) by ring]

/-! ### 2. Varian wrong-agent, strict underprovision, and liability witness -/

/-- Two-agent instance (`val = ![9, 40]`, `unitCost = ![1, 5/2]`) witnessing Varian's wrong-agent
and strict-underprovision phenomena. -/
noncomputable def wrongAgentSpec : SystemReliabilitySpec (Fin 2) where
  val := ![9, 40]
  unitCost := ![1, 5 / 2]
  prob := reliabilityCurve

theorem wrongAgentSpec_opt :
    ∀ i : Fin 2, IsStandaloneOpt wrongAgentSpec.prob (wrongAgentSpec.val i)
      (wrongAgentSpec.unitCost i) (![(2 : ℝ≥0), 3] i) := by
  intro i
  refine isStandaloneOpt_of_hasDerivAt (fun _ ht => hasDerivAt_reliabilityCurve ht)
    antitoneOn_reliabilityDeriv ?_ (Or.inr ?_)
  · fin_cases i <;> norm_num [wrongAgentSpec]
  · fin_cases i <;> norm_num [wrongAgentSpec, reliabilityDeriv]

theorem wrongAgentSpec_socialOpt :
    IsStandaloneOpt wrongAgentSpec.prob (∑ i, wrongAgentSpec.val i)
      (wrongAgentSpec.unitCost 0) 6 := by
  refine isStandaloneOpt_of_hasDerivAt (fun _ ht => hasDerivAt_reliabilityCurve ht)
    antitoneOn_reliabilityDeriv ?_ (Or.inr ?_)
  · norm_num [Fin.sum_univ_two, wrongAgentSpec]
  · norm_num [Fin.sum_univ_two, wrongAgentSpec, reliabilityDeriv]

/-- Unique pure Nash equilibrium `Pi.single 1 3`, social optimum `Pi.single 0 6`, strict
underprovision (`totalEffort < 6`), disjoint contributor supports (`x 0 = 0 ∧ y 1 = 0`), and
Pigouvian failure-fine internalization (`totalEffortLiabilityGame 0`). -/
theorem wrongAgentSpec_checked :
    wrongAgentSpec.totalEffortGame.IsPureNash (Pi.single 1 3) ∧
    (∀ x, wrongAgentSpec.totalEffortGame.IsPureNash x → x = Pi.single 1 3) ∧
    (∀ z, wrongAgentSpec.totalEffortGame.socialCost (Pi.single 0 6) ≤
      wrongAgentSpec.totalEffortGame.socialCost z) ∧
    (∀ x, wrongAgentSpec.totalEffortGame.IsPureNash x → totalEffort x < 6) ∧
    (∀ x y, wrongAgentSpec.totalEffortGame.IsPureNash x →
      (∀ z, wrongAgentSpec.totalEffortGame.socialCost y ≤
        wrongAgentSpec.totalEffortGame.socialCost z) →
      x 0 = 0 ∧ y 1 = 0) ∧
    (wrongAgentSpec.totalEffortLiabilityGame 0).IsPureNash (Pi.single 0 6) := by
  have hVal : ∀ i, 0 < wrongAgentSpec.val i := fun i => by
    fin_cases i <;> norm_num [wrongAgentSpec]
  have hCost : ∀ i, 0 < wrongAgentSpec.unitCost i := fun i => by
    fin_cases i <;> norm_num [wrongAgentSpec]
  have hMin : ∀ j, wrongAgentSpec.unitCost 0 ≤ wrongAgentSpec.unitCost j := fun j => by
    fin_cases j <;> norm_num [wrongAgentSpec]
  have hStrict : ∀ j : Fin 2, j ≠ 1 → (![(2 : ℝ≥0), 3] j) < (![(2 : ℝ≥0), 3] 1) := by
    intro j hj
    fin_cases j
    · norm_num
    · exact False.elim (hj rfl)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Matrix.cons_val_one, Matrix.cons_val_zero] using
      wrongAgentSpec.isPureNash_totalEffortGame_single strictConcaveOn_reliabilityCurve hVal
        wrongAgentSpec_opt (iStar := 1) (fun j => by fin_cases j <;> norm_num)
  · intro x hx
    simpa only [Matrix.cons_val_one, Matrix.cons_val_zero] using
      wrongAgentSpec.eq_single_of_isPureNash_totalEffortGame strictConcaveOn_reliabilityCurve hVal
        wrongAgentSpec_opt hStrict hx
  · exact wrongAgentSpec.socialCost_totalEffortGame_single_le hMin wrongAgentSpec_socialOpt
  · intro x hx
    exact wrongAgentSpec.totalEffort_lt_socialOpt_of_isPureNash strictConcaveOn_reliabilityCurve
      hVal hCost hMin wrongAgentSpec_opt wrongAgentSpec_socialOpt (by norm_num)
      (hasDerivAt_reliabilityCurve (by norm_num))
      (by norm_num [Fin.sum_univ_two, wrongAgentSpec, reliabilityDeriv]) hx
  · intro x y hx hy
    exact wrongAgentSpec.wrongAgent_support_disjoint strictConcaveOn_reliabilityCurve hVal hMin
      (by norm_num [wrongAgentSpec]) wrongAgentSpec_opt hStrict hx hy
  · exact wrongAgentSpec.isPureNash_totalEffortLiabilityGame_single
      strictConcaveOn_reliabilityCurve hVal hCost hMin wrongAgentSpec_opt wrongAgentSpec_socialOpt

/-! ### 3. Weakest-link continuum, negligence rule, `Fin 1` boundary, and best-shot slacker -/

/-- Two-agent weakest-link instance (`val = ![4, 32]`, `unitCost = ![1, 3]`) witnessing Varian's
Fact 2 equilibrium continuum `[0, 1]` and Fact 9 negligence rule at due-care standard `zOpt = 2`. -/
noncomputable def negligenceSpec : SystemReliabilitySpec (Fin 2) where
  val := ![4, 32]
  unitCost := ![1, 3]
  prob := reliabilityCurve

theorem negligenceSpec_checked :
    (∀ x, negligenceSpec.weakestLinkGame.IsPureNash x ↔ ∃ c ≤ (1 : ℝ≥0), x = fun _ => c) ∧
    ¬ negligenceSpec.weakestLinkGame.IsPureNash (fun _ => 2) ∧
    (negligenceSpec.weakestLinkNegligenceGame 2).IsPureNash (fun _ => 2) ∧
    ∀ x, negligenceSpec.weakestLinkGame.socialCost (fun _ => 2) ≤
      negligenceSpec.weakestLinkGame.socialCost x := by
  have hVal : ∀ i, 0 < negligenceSpec.val i := fun i => by
    fin_cases i <;> norm_num [negligenceSpec]
  have hCostPos : ∀ i, 0 < negligenceSpec.unitCost i := fun i => by
    fin_cases i <;> norm_num [negligenceSpec]
  have hCost : ∀ i, 0 ≤ negligenceSpec.unitCost i := fun i => (hCostPos i).le
  have hsqrt_ge : (2 : ℝ) ≤ Real.sqrt (32 / 3) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  let x1 : ℝ≥0 := ⟨Real.sqrt (32 / 3) - 1, by linarith⟩
  let xBar : Fin 2 → ℝ≥0 := ![1, x1]
  have hOpt : ∀ i : Fin 2, IsStandaloneOpt negligenceSpec.prob (negligenceSpec.val i)
      (negligenceSpec.unitCost i) (xBar i) := by
    intro i
    refine isStandaloneOpt_of_hasDerivAt (fun _ ht => hasDerivAt_reliabilityCurve ht)
      antitoneOn_reliabilityDeriv (hVal i).le (Or.inr ?_)
    fin_cases i
    · norm_num [negligenceSpec, xBar, reliabilityDeriv]
    · have hsq : ((x1 : ℝ) + 1) ^ 2 = 32 / 3 := by
        have hadd : (x1 : ℝ) + 1 = Real.sqrt (32 / 3) := sub_add_cancel (Real.sqrt (32 / 3)) 1
        rw [hadd, Real.sq_sqrt (by norm_num)]
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, negligenceSpec, xBar,
        reliabilityDeriv, hsq]
      norm_num
  have hInf : univ.inf' univ_nonempty xBar = 1 := by
    refine le_antisymm (inf'_le xBar (mem_univ 0)) (le_inf' univ_nonempty _ fun i _ => ?_)
    fin_cases i
    · exact le_rfl
    · exact NNReal.coe_le_coe.mp (show (1 : ℝ) ≤ Real.sqrt (32 / 3) - 1 by linarith)
  have hCont : ∀ x, negligenceSpec.weakestLinkGame.IsPureNash x ↔
      ∃ c ≤ (1 : ℝ≥0), x = fun _ => c := fun x => by
    simpa only [hInf] using negligenceSpec.isPureNash_weakestLinkGame_iff
      strictConcaveOn_reliabilityCurve hVal hCostPos hOpt x
  have hSoc : IsStandaloneOpt negligenceSpec.prob (∑ i, negligenceSpec.val i)
      (∑ i, negligenceSpec.unitCost i) 2 := by
    refine isStandaloneOpt_of_hasDerivAt (fun _ ht => hasDerivAt_reliabilityCurve ht)
      antitoneOn_reliabilityDeriv ?_ (Or.inr ?_)
    · norm_num [Fin.sum_univ_two, negligenceSpec]
    · norm_num [Fin.sum_univ_two, negligenceSpec, reliabilityDeriv]
  refine ⟨hCont, ?_, ?_, ?_⟩
  · intro hN
    obtain ⟨c, hc, hEq⟩ := (hCont _).mp hN
    have h2 : (2 : ℝ≥0) = c := congrFun hEq 0
    rw [← h2] at hc
    norm_num at hc
  · exact negligenceSpec.isPureNash_weakestLinkNegligenceGame_const
      (fun i => (hVal i).le) hCost (reliabilityCurve_le_one 2) hSoc
  · exact negligenceSpec.socialCost_weakestLinkGame_const_le hCost hSoc

/-- **Off-equilibrium compensatory negligence checks on `negligenceSpec`** (`zDue = 2`):
- At `![0, 2]`, negligent agent `0` pays `36` (own loss `4` plus compensating agent `1`'s `32`),
  while compliant agent `1` pays only effort `6` (`socialCost = 42`, matching `weakestLinkGame`).
- At `![0, 0]`, both negligent agents split the failure loss equally (`18` each, `socialCost = 36`),
  and `![0, 0]` is **not** a pure Nash equilibrium because agent `1` lowers cost `18 -> 6` by
  meeting due care `2`.
- Budget balance holds on every profile via `socialCost_weakestLinkNegligenceGame`. -/
theorem negligenceSpec_compensatory_offEq_checked :
    (negligenceSpec.weakestLinkNegligenceGame 2).cost 0 ![0, 2] = 36 ∧
    (negligenceSpec.weakestLinkNegligenceGame 2).cost 1 ![0, 2] = 6 ∧
    (negligenceSpec.weakestLinkNegligenceGame 2).cost 0 ![0, 0] = 18 ∧
    (negligenceSpec.weakestLinkNegligenceGame 2).cost 1 ![0, 0] = 18 ∧
    ¬ (negligenceSpec.weakestLinkNegligenceGame 2).IsPureNash ![0, 0] ∧
    (∀ x, (negligenceSpec.weakestLinkNegligenceGame 2).socialCost x =
      negligenceSpec.weakestLinkGame.socialCost x) := by
  have hneg02 : (univ.filter fun k : Fin 2 => (![(0 : ℝ≥0), 2] k) < 2) = {0} := by
    ext k
    fin_cases k <;> norm_num
  have hneg00 : (univ.filter fun k : Fin 2 => (![(0 : ℝ≥0), 0] k) < 2) = univ := by
    ext k
    fin_cases k <;> norm_num
  have hw02 : weakestLink ![(0 : ℝ≥0), 2] = 0 := by
    refine le_antisymm ?_ zero_le
    simpa only [weakestLink, Matrix.cons_val_zero] using inf'_le ![(0 : ℝ≥0), 2] (mem_univ 0)
  have hw00 : weakestLink ![(0 : ℝ≥0), 0] = 0 := by
    refine le_antisymm ?_ zero_le
    simpa only [weakestLink, Matrix.cons_val_zero] using inf'_le ![(0 : ℝ≥0), 0] (mem_univ 0)
  have hc0_02 : (negligenceSpec.weakestLinkNegligenceGame 2).cost 0 ![0, 2] = 36 := by
    simp only [SystemReliabilitySpec.weakestLinkNegligenceGame, hneg02, singleton_nonempty,
      card_singleton, Nat.cast_one, div_one, hw02]
    norm_num [Fin.sum_univ_two, negligenceSpec, reliabilityCurve]
  have hc1_02 : (negligenceSpec.weakestLinkNegligenceGame 2).cost 1 ![0, 2] = 6 := by
    simp only [SystemReliabilitySpec.weakestLinkNegligenceGame, hneg02, singleton_nonempty, hw02]
    norm_num [negligenceSpec]
  have hc0_00 : (negligenceSpec.weakestLinkNegligenceGame 2).cost 0 ![0, 0] = 18 := by
    simp only [SystemReliabilitySpec.weakestLinkNegligenceGame, hneg00, univ_nonempty, card_univ,
      Fintype.card_fin, Nat.cast_ofNat, hw00]
    norm_num [Fin.sum_univ_two, negligenceSpec, reliabilityCurve]
  have hc1_00 : (negligenceSpec.weakestLinkNegligenceGame 2).cost 1 ![0, 0] = 18 := by
    simp only [SystemReliabilitySpec.weakestLinkNegligenceGame, hneg00, univ_nonempty, card_univ,
      Fintype.card_fin, Nat.cast_ofNat, hw00]
    norm_num [Fin.sum_univ_two, negligenceSpec, reliabilityCurve]
  have hNotNash00 : ¬ (negligenceSpec.weakestLinkNegligenceGame 2).IsPureNash ![0, 0] := by
    intro hN
    have hdev := hN 1 2
    have hupd : update ![(0 : ℝ≥0), 0] 1 2 = ![0, 2] := by
      ext k
      fin_cases k <;> simp
    rw [hupd, hc1_00, hc1_02] at hdev
    norm_num at hdev
  exact ⟨hc0_02, hc1_02, hc0_00, hc1_00, hNotNash00,
    negligenceSpec.socialCost_weakestLinkNegligenceGame 2⟩

/-- **Model-boundary witness (`|ι| = 1`)**: when `ι = Fin 1`, `fun _ => 0` is **not** a pure Nash
equilibrium of `weakestLinkGame`, confirming that `[Nontrivial ι]` in
`isPureNash_weakestLinkGame_iff` cannot be dropped. -/
theorem fin1_weakestLink_zero_not_isPureNash :
    let R1 : SystemReliabilitySpec (Fin 1) :=
      { val := fun _ => 9, unitCost := fun _ => 1, prob := reliabilityCurve }
    ¬ R1.weakestLinkGame.IsPureNash (fun _ => 0) := by
  intro R1 hN
  have hdev := hN 0 2
  have hw0 : weakestLink (fun _ : Fin 1 => (0 : ℝ≥0)) = 0 := by
    simp only [weakestLink, inf'_const]
  have hw2 : weakestLink (update (fun _ : Fin 1 => (0 : ℝ≥0)) 0 2) = 2 := by
    refine le_antisymm ?_ (le_inf' univ_nonempty _ fun k _ => ?_)
    · simpa only [weakestLink, update_self] using
        inf'_le (update (fun _ : Fin 1 => (0 : ℝ≥0)) 0 2) (mem_univ 0)
    · rw [Subsingleton.elim k 0, update_self]
  dsimp only [SystemReliabilitySpec.weakestLinkGame, SystemReliabilitySpec.toCostGame] at hdev
  rw [hw0, hw2, update_self] at hdev
  norm_num [R1, reliabilityCurve] at hdev

/-- **Best-shot champion and slacker equilibria** ([Varian2004], §3.3): with `val = ![9, 16]` and
`unitCost = ![1, 1]` (`xBar = ![2, 3]`), both the champion profile `Pi.single 1 3` and the slacker
profile `Pi.single 0 2` (where higher-valuation player `1` free-rides because `16 / 3 < 7`) are
pure Nash equilibria, and both satisfy the `|ι| = 2` Price-of-Anarchy bound. -/
theorem bestShot_champion_and_slacker_checked :
    let R : SystemReliabilitySpec (Fin 2) :=
      { val := ![9, 16], unitCost := fun _ => 1, prob := reliabilityCurve }
    R.bestShotGame.IsPureNash (Pi.single 1 3) ∧
    R.bestShotGame.IsPureNash (Pi.single 0 2) ∧
    (∀ x', R.bestShotGame.socialCost (Pi.single 0 2) ≤ 2 * R.bestShotGame.socialCost x') := by
  intro R
  have hOpt : ∀ i : Fin 2, IsStandaloneOpt R.prob (R.val i) (R.unitCost i) (![(2 : ℝ≥0), 3] i) := by
    intro i
    refine isStandaloneOpt_of_hasDerivAt (fun _ ht => hasDerivAt_reliabilityCurve ht)
      antitoneOn_reliabilityDeriv ?_ (Or.inr ?_)
    · fin_cases i <;> norm_num [R]
    · fin_cases i <;> norm_num [R, reliabilityDeriv]
  have hChamp : R.bestShotGame.IsPureNash (Pi.single 1 3) := by
    simpa only [Matrix.cons_val_one, Matrix.cons_val_zero] using
      R.isPureNash_bestShotGame_champion monotoneOn_reliabilityCurve
        (fun i => by fin_cases i <;> norm_num [R]) (fun _ => by norm_num [R]) hOpt
        (iStar := 1) (fun i => by fin_cases i <;> norm_num)
  have hSlack : R.bestShotGame.IsPureNash (Pi.single 0 2) := by
    have hiff := R.isPureNash_bestShotGame_single_iff monotoneOn_reliabilityCurve
      (fun i => by fin_cases i <;> norm_num [R]) (fun _ => by norm_num [R]) hOpt (k := 0)
    simp only [Matrix.cons_val_zero] at hiff
    rw [hiff]
    intro i hi
    fin_cases i
    · exact False.elim (hi rfl)
    · norm_num [R, reliabilityCurve]
  refine ⟨hChamp, hSlack, fun x' => ?_⟩
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    R.socialCost_bestShotGame_le_card_mul (fun i => by fin_cases i <;> norm_num [R])
      monotoneOn_reliabilityCurve reliabilityCurve_le_one zero_lt_one (fun _ => rfl) hSlack x'

/-- Non-vacuous check of `exists_totalEffortGame_socialCost_gt_mul` at `n = 3, β = 5 / 2 < 3`,
retaining equal positive valuations, equal positive unit costs, concavity, monotonicity,
`[0, 1]`-valued reliability on `ℝ≥0`, uniqueness of the pure Nash equilibrium `0`, and strict
Price-of-Anarchy separation against `Pi.single 0 1`. -/
example : ∃ R : SystemReliabilitySpec (Fin 3),
    (∀ i, 0 < R.val i) ∧ (∀ i, R.val i = R.val 0) ∧
    (∀ i, R.unitCost i = R.unitCost 0) ∧ 0 < R.unitCost 0 ∧
    ConcaveOn ℝ (Set.Ici 0) R.prob ∧ MonotoneOn R.prob (Set.Ici 0) ∧
    (∀ z : ℝ≥0, 0 ≤ R.prob z ∧ R.prob z ≤ 1) ∧
    R.totalEffortGame.IsPureNash 0 ∧ (∀ y, R.totalEffortGame.IsPureNash y → y = 0) ∧
    (5 / 2 : ℝ) * R.totalEffortGame.socialCost (Pi.single 0 1) <
      R.totalEffortGame.socialCost 0 :=
  exists_totalEffortGame_socialCost_gt_mul (n := 3) (by decide) (β := 5 / 2) (by norm_num)

/-! ### 3b. Akerlof adverse-selection competitive equilibria vs. relaxed buyer-IR outcomes -/

/-- **Competitive vs. relaxed adverse-selection separation** on
`M := twoTypeLemonsMarket 1 1 100 200 10 20` (`v_L = 100 > 20 = c_H`, pooled average `150`):
1. Break-even pooling `(150, ![1, 1])` is a competitive equilibrium, and every competitive
   equilibrium price is nonnegative via `IsAdverseSelectionEq.price_nonneg`.
2. Four non-competitive outcomes - positive-profit pooling `(25, ![1, 1])`, spurious lemons-only
   exclusion `(15, ![1, 0])`, low no-trade `(5, ![0, 0])`, and negative no-trade `(-1, ![0, 0])` -
   satisfy `IsBuyerIROutcome` yet are rejected by `IsAdverseSelectionEq`.
3. In fact, no price supports lemons-only `![1, 0]` or no-trade `![0, 0]` competitively. -/
theorem lemonsMarket_competitive_separation_checked :
    let M := twoTypeLemonsMarket 1 1 100 200 10 20
    M.IsAdverseSelectionEq 150 ![1, 1] ∧
    (∀ p q, M.IsAdverseSelectionEq p q → 0 ≤ p) ∧
    (M.IsBuyerIROutcome 25 ![1, 1] ∧ ¬ M.IsAdverseSelectionEq 25 ![1, 1]) ∧
    (M.IsBuyerIROutcome 15 ![1, 0] ∧ ¬ M.IsAdverseSelectionEq 15 ![1, 0]) ∧
    (M.IsBuyerIROutcome 5 ![0, 0] ∧ ¬ M.IsAdverseSelectionEq 5 ![0, 0]) ∧
    (M.IsBuyerIROutcome (-1) ![0, 0] ∧ ¬ M.IsAdverseSelectionEq (-1) ![0, 0]) ∧
    (∀ p, ¬ M.IsAdverseSelectionEq p ![1, 0]) ∧
    (∀ p, ¬ M.IsAdverseSelectionEq p ![0, 0]) := by
  intro M
  have hPool : M.IsAdverseSelectionEq 150 ![1, 1] := by
    have hiff := twoType_pooling_eq_iff (w_L := 1) (w_H := 1) (v_L := 100) (v_H := 200)
      (c_L := 10) (c_H := 20) (by norm_num) (by norm_num) (by norm_num)
    norm_num at hiff
    exact hiff
  have hNonneg : ∀ p q, M.IsAdverseSelectionEq p q → 0 ≤ p := fun p q hEq =>
    hEq.price_nonneg ⟨0, by norm_num [M, twoTypeLemonsMarket]⟩ fun t _ => by
      fin_cases t <;> norm_num [M, twoTypeLemonsMarket]
  have hIR25 : M.IsBuyerIROutcome 25 ![1, 1] := by
    refine ⟨fun t => by fin_cases t <;> norm_num, fun t => by fin_cases t <;> norm_num [M,
      twoTypeLemonsMarket], fun t _ => by fin_cases t <;> norm_num [M, twoTypeLemonsMarket],
      fun t ht => by fin_cases t <;> norm_num [M, twoTypeLemonsMarket] at ht, fun _ => ?_⟩
    norm_num [LemonsMarket.avgBuyerVal, Fin.sum_univ_two, M, twoTypeLemonsMarket]
  have hNo25 : ¬ M.IsAdverseSelectionEq 25 ![1, 1] := fun hEq => by
    have hzp := hEq.buyerZeroProfit (by norm_num [Fin.sum_univ_two])
    norm_num [LemonsMarket.avgBuyerVal, Fin.sum_univ_two, M, twoTypeLemonsMarket] at hzp
  have hIR15 : M.IsBuyerIROutcome 15 ![1, 0] := by
    refine ⟨fun t => by fin_cases t <;> norm_num,
      fun t => by fin_cases t <;> norm_num [M, twoTypeLemonsMarket],
      fun t ht => ?_, fun t ht => ?_, fun _ => ?_⟩
    · fin_cases t
      · norm_num [M, twoTypeLemonsMarket]
      · norm_num [M, twoTypeLemonsMarket] at ht
    · fin_cases t
      · norm_num [M, twoTypeLemonsMarket] at ht
      · norm_num
    · norm_num [LemonsMarket.avgBuyerVal, Fin.sum_univ_two, M, twoTypeLemonsMarket]
  have hNoLemon : ∀ p, ¬ M.IsAdverseSelectionEq p ![1, 0] := fun p hEq => by
    have hzp := hEq.buyerZeroProfit (by norm_num [Fin.sum_univ_two])
    norm_num [LemonsMarket.avgBuyerVal, Fin.sum_univ_two, M, twoTypeLemonsMarket] at hzp
    have hfull := hEq.sellerFull 1 (by norm_num [M, twoTypeLemonsMarket, hzp])
    norm_num [M, twoTypeLemonsMarket] at hfull
  have hIR0 : ∀ p < (10 : ℝ), M.IsBuyerIROutcome p ![0, 0] := fun p hp =>
    ⟨fun t => by fin_cases t <;> norm_num, fun t => by fin_cases t <;> norm_num [M,
      twoTypeLemonsMarket], fun t ht => by fin_cases t <;> norm_num [M, twoTypeLemonsMarket] at ht
        <;> linarith,
      fun t _ => by fin_cases t <;> norm_num, fun hpos => by norm_num [Fin.sum_univ_two] at hpos⟩
  have hNoTrade : ∀ p, ¬ M.IsAdverseSelectionEq p ![0, 0] := fun p hEq => by
    obtain ⟨t, _, hvt⟩ := hEq.noTradeBuyerClear (by norm_num [Fin.sum_univ_two])
      ⟨0, by norm_num [M, twoTypeLemonsMarket]⟩
    have hp10 : p ≤ 10 := by
      by_contra hlt
      have hp_gt : M.sellerRes 0 < p := by
        simp only [M, twoTypeLemonsMarket, Matrix.cons_val_zero]
        linarith
      have hfull := hEq.sellerFull 0 hp_gt
      norm_num [M, twoTypeLemonsMarket] at hfull
    fin_cases t <;> norm_num [M, twoTypeLemonsMarket] at hvt <;> linarith
  exact ⟨hPool, hNonneg, ⟨hIR25, hNo25⟩, ⟨hIR15, hNoLemon 15⟩,
    ⟨hIR0 5 (by norm_num), hNoTrade 5⟩, ⟨hIR0 (-1) (by norm_num), hNoTrade (-1)⟩,
    hNoLemon, hNoTrade⟩

/-- **Competitive lemons-only unraveling and valid no-trade shutdown**:
- On `M_unrav := twoTypeLemonsMarket 1 1 100 200 80 160` (`v_avg = 150 < 160 = c_H`), lemons-only
  `(100, ![1, 0])` is a competitive equilibrium, pooling `(150, ![1, 1])` is not, and every
  competitive equilibrium excludes high quality (`q 1 = 0`) and prices positive trade at `100`.
- On `M_shut := twoTypeLemonsMarket 10 1 5 100 10 20` (`v_L = 5 < 10 = c_L`), `(7, ![0, 0])` is a
  legitimate competitive no-trade equilibrium (supported by lemon valuation `5 ≤ 7`), whereas
  `(2, ![0, 0])` is rejected because every supplied type is worth at least `5 > 2`. -/
theorem lemonsMarket_unraveling_and_shutdown_checked :
    let M_unrav := twoTypeLemonsMarket 1 1 100 200 80 160
    let M_shut := twoTypeLemonsMarket 10 1 5 100 10 20
    M_unrav.IsAdverseSelectionEq 100 ![1, 0] ∧
    ¬ M_unrav.IsAdverseSelectionEq 150 ![1, 1] ∧
    (∀ p q, M_unrav.IsAdverseSelectionEq p q → q 1 = 0 ∧ (0 < ∑ t, q t → p = 100)) ∧
    M_shut.IsAdverseSelectionEq 7 ![0, 0] ∧
    ¬ M_shut.IsAdverseSelectionEq 2 ![0, 0] := by
  intro M_unrav M_shut
  have hLemons : M_unrav.IsAdverseSelectionEq 100 ![1, 0] :=
    (twoType_lemonsOnly_eq (w_L := 1) (w_H := 1) (v_L := 100) (v_H := 200)
      (c_L := 80) (c_H := 160) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hNoPool : ¬ M_unrav.IsAdverseSelectionEq 150 ![1, 1] := by
    have hiff := twoType_pooling_eq_iff (w_L := 1) (w_H := 1) (v_L := 100) (v_H := 200)
      (c_L := 80) (c_H := 160) (by norm_num) (by norm_num) (by norm_num)
    norm_num at hiff
    exact hiff
  have hUnrav : ∀ p q, M_unrav.IsAdverseSelectionEq p q →
      q 1 = 0 ∧ (0 < ∑ t, q t → p = 100) := fun p q hEq => by
    obtain ⟨hq1, _, _⟩ := twoType_unraveling_of_pooledVal_lt (w_L := 1) (w_H := 1)
      (v_L := 100) (v_H := 200) (c_L := 80) (c_H := 160)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hEq.toIsBuyerIROutcome
    refine ⟨hq1, fun hpos => ?_⟩
    have hzp := hEq.buyerZeroProfit hpos
    have hq0_pos : 0 < q 0 := by
      simpa only [Fin.sum_univ_two, hq1, add_zero] using hpos
    simp only [LemonsMarket.avgBuyerVal, Fin.sum_univ_two, hq1, zero_mul, add_zero,
      M_unrav, twoTypeLemonsMarket, Matrix.cons_val_zero] at hzp
    rw [hzp, mul_div_cancel_left₀ (100 : ℝ) hq0_pos.ne']
  have hShut7 : M_shut.IsAdverseSelectionEq 7 ![0, 0] :=
    ⟨⟨fun t => by fin_cases t <;> norm_num,
      fun t => by fin_cases t <;> norm_num [M_shut, twoTypeLemonsMarket],
      fun t ht => by fin_cases t <;> norm_num [M_shut, twoTypeLemonsMarket] at ht,
      fun t _ => by fin_cases t <;> norm_num,
      fun hpos => by norm_num [Fin.sum_univ_two] at hpos⟩,
     fun hpos => by norm_num [Fin.sum_univ_two] at hpos,
     fun _ _ => ⟨0, by norm_num [M_shut, twoTypeLemonsMarket],
      by norm_num [M_shut, twoTypeLemonsMarket]⟩⟩
  have hNoShut2 : ¬ M_shut.IsAdverseSelectionEq 2 ![0, 0] := fun hEq => by
    obtain ⟨t, _, hvt⟩ := hEq.noTradeBuyerClear (by norm_num [Fin.sum_univ_two])
      ⟨0, by norm_num [M_shut, twoTypeLemonsMarket]⟩
    fin_cases t <;> norm_num [M_shut, twoTypeLemonsMarket] at hvt
  exact ⟨hLemons, hNoPool, hUnrav, hShut7, hNoShut2⟩

/-- **Payoff-maximization vs. `CostGame`-minimization bridge** (`payoff`, `socialPayoff`,
`isStandaloneOpt_iff_payoff_le`, `socialCost_eq_sum_val_sub_socialPayoff`): on `wrongAgentSpec`,
player standalone maximization of `v_i P(z) - c_i z`, unilateral maximization of `payoff`, and
social maximization of `socialPayoff` coincide with `IsStandaloneOpt`, `IsPureNash`, and
`socialCost` minimization. -/
theorem wrongAgentSpec_payoff_bridge_checked :
    (∀ (i : Fin 2) (z : ℝ≥0),
      wrongAgentSpec.val i * wrongAgentSpec.prob z - wrongAgentSpec.unitCost i * (z : ℝ) ≤
        wrongAgentSpec.val i * wrongAgentSpec.prob (![(2 : ℝ≥0), 3] i) -
          wrongAgentSpec.unitCost i * ((![(2 : ℝ≥0), 3] i : ℝ≥0) : ℝ)) ∧
    (∀ (i : Fin 2) (a : ℝ≥0),
      wrongAgentSpec.payoff totalEffort i (update (Pi.single 1 3) i a) ≤
        wrongAgentSpec.payoff totalEffort i (Pi.single 1 3)) ∧
    (∀ z : Fin 2 → ℝ≥0,
      wrongAgentSpec.socialPayoff totalEffort z ≤
        wrongAgentSpec.socialPayoff totalEffort (Pi.single 0 6)) := by
  obtain ⟨hNash, _, hSoc, _, _, _⟩ := wrongAgentSpec_checked
  refine ⟨fun i z => isStandaloneOpt_iff_payoff_le.mp (wrongAgentSpec_opt i) z,
    fun i a => ?_, fun z => ?_⟩
  · have h := hNash i a
    simp only [SystemReliabilitySpec.totalEffortGame,
      SystemReliabilitySpec.cost_eq_val_sub_payoff] at h
    linarith
  · have h := hSoc z
    simp only [SystemReliabilitySpec.totalEffortGame,
      SystemReliabilitySpec.socialCost_eq_sum_val_sub_socialPayoff] at h
    linarith

/-- **Varian's Fact 5 comparative-statics check** (`prob_totalEffort_le_of_subset_of_isPureNash` and
`prob_weakestLink_le_of_subset_of_isPureNash`) across `{0} ⊆ {0, 1}` on `wrongAgentSpec`: adding
agent `1` (`xBar = ![2, 3]`) raises equilibrium total-effort reliability while keeping weakest-link
focal equilibrium reliability bounded by `{0}`'s focal reliability. -/
theorem wrongAgentSpec_fact5_checked :
    let S : Finset (Fin 2) := {0}
    let T : Finset (Fin 2) := {0, 1}
    letI : Nonempty S := ⟨⟨0, mem_singleton_self 0⟩⟩
    letI : Nonempty T := ⟨⟨0, by decide⟩⟩
    (∀ (xS : S → ℝ≥0) (xT : T → ℝ≥0),
      (wrongAgentSpec.restrict S).totalEffortGame.IsPureNash xS →
      (wrongAgentSpec.restrict T).totalEffortGame.IsPureNash xT →
      wrongAgentSpec.prob (totalEffort xS) ≤ wrongAgentSpec.prob (totalEffort xT)) ∧
    (∀ xT : T → ℝ≥0,
      (wrongAgentSpec.restrict T).weakestLinkGame.IsPureNash xT →
      wrongAgentSpec.prob (weakestLink xT) ≤
        wrongAgentSpec.prob (weakestLink fun _ : S =>
          univ.inf' univ_nonempty (fun i : S => ![(2 : ℝ≥0), 3] i.val))) := by
  intro S T
  have : Nonempty S := ⟨⟨0, mem_singleton_self 0⟩⟩
  have : Nonempty T := ⟨⟨0, by decide⟩⟩
  have hST : S ⊆ T := by decide
  have hVal : ∀ i, 0 < wrongAgentSpec.val i := fun i => by
    fin_cases i <;> norm_num [wrongAgentSpec]
  have hCost : ∀ i, 0 ≤ wrongAgentSpec.unitCost i := fun i => by
    fin_cases i <;> norm_num [wrongAgentSpec]
  refine ⟨fun xS xT hxS hxT =>
    wrongAgentSpec.prob_totalEffort_le_of_subset_of_isPureNash hST strictConcaveOn_reliabilityCurve
      monotoneOn_reliabilityCurve hVal wrongAgentSpec_opt hxS hxT,
    fun xT hxT =>
      (wrongAgentSpec.prob_weakestLink_le_of_subset_of_isPureNash hST
        strictConcaveOn_reliabilityCurve monotoneOn_reliabilityCurve hVal hCost wrongAgentSpec_opt
        hxT).2⟩

/-- Asymmetric two-agent witness (`val = ![32, 49]`, `unitCost = ![1, 8]`,
`prob = reliabilityCurve`, `zOpt = 2`, `xOpt = 8`): verifies Fact 4 strict probability separation
(`2 / 3 < 8 / 9`), Fact 9 strict-liability inadequacy (social optimum `fun _ => 2` is not Nash and
every strict-liability pure Nash equilibrium strictly underprovides effort and has strictly higher
social cost, without requiring valuation positivity, standalone strict-liability optima, or
explicit FOCs), and Fact 9 negligence sufficiency at `zOpt = 2`. -/
theorem fact4_and_strictLiability_asymmetric_checked :
    let R : SystemReliabilitySpec (Fin 2) :=
      { val := ![32, 49], unitCost := ![1, 8], prob := reliabilityCurve }
    R.prob (2 : ℝ≥0) < R.prob (8 : ℝ≥0) ∧
    ¬ R.weakestLinkStrictLiabilityGame.IsPureNash (fun _ => 2) ∧
    (∀ x, R.weakestLinkStrictLiabilityGame.IsPureNash x →
      weakestLink x < 2 ∧
        R.weakestLinkGame.socialCost (fun _ => 2) < R.weakestLinkGame.socialCost x) ∧
    (R.weakestLinkNegligenceGame 2).IsPureNash (fun _ => 2) := by
  intro R
  have hVal : ∀ i, 0 < R.val i := Fin.forall_fin_two.mpr ⟨by norm_num [R], by norm_num [R]⟩
  have hVsum : 0 < ∑ i, R.val i := by norm_num [Fin.sum_univ_two, R]
  have hCost : ∀ i, 0 < R.unitCost i := Fin.forall_fin_two.mpr ⟨by norm_num [R], by norm_num [R]⟩
  have hWeak : IsStandaloneOpt R.prob (∑ i, R.val i) (∑ i, R.unitCost i) 2 :=
    isStandaloneOpt_of_hasDerivAt (fun _ ht => hasDerivAt_reliabilityCurve ht)
      antitoneOn_reliabilityDeriv (by norm_num [Fin.sum_univ_two, R])
      (Or.inr (by norm_num [Fin.sum_univ_two, R, reliabilityDeriv]))
  have hTot : IsStandaloneOpt R.prob (∑ i, R.val i) (R.unitCost 0) 8 :=
    isStandaloneOpt_of_hasDerivAt (fun _ ht => hasDerivAt_reliabilityCurve ht)
      antitoneOn_reliabilityDeriv (by norm_num [Fin.sum_univ_two, R])
      (Or.inr (by norm_num [Fin.sum_univ_two, R, reliabilityDeriv]))
  have hAsym : ∃ i j, R.weakestLinkStrictLiabilitySpec.val i / R.unitCost i ≠
      R.weakestLinkStrictLiabilitySpec.val j / R.unitCost j :=
    ⟨0, 1, (R.weakestLinkStrictLiabilitySpec_ratio_ne_iff_of_card_eq_two
      (Fintype.card_fin 2) (by decide) (fun k => (hCost k).ne')).mpr (by norm_num [R])⟩
  have hFOC_w : (∑ i, R.val i) * reliabilityDeriv (2 : ℝ≥0) = ∑ i, R.unitCost i := by
    norm_num [Fin.sum_univ_two, R, reliabilityDeriv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact R.prob_weakestLink_socialOpt_lt_prob_totalEffort_socialOpt
      hVsum hCost hWeak hTot (by norm_num)
      (hasDerivAt_reliabilityCurve (by norm_num)).differentiableAt
  · exact R.not_isPureNash_weakestLinkStrictLiabilityGame_socialOpt
      hCost hAsym (by norm_num) (hasDerivAt_reliabilityCurve (by norm_num)) hFOC_w
  · intro x hx
    exact R.weakestLink_lt_socialOpt_of_isPureNash_strictLiability
      strictConcaveOn_reliabilityCurve hCost hWeak hAsym (by norm_num)
      (hasDerivAt_reliabilityCurve (by norm_num)).differentiableAt hx
  · exact R.isPureNash_weakestLinkNegligenceGame_const
      (fun i => (hVal i).le) (fun i => (hCost i).le) (reliabilityCurve_le_one 2) hWeak

/-- Boundary witness confirming sharpness of Varian's asymmetry condition `v_1 * c_1 ≠ v_2 * c_2`:
for non-identical agents `val = ![18, 9]`, `unitCost = ![1, 2]` with `v_0 * c_0 = 18 = v_1 * c_1`,
mutual strict liability achieves the socially optimal profile `fun _ => 2` as its maximal pure
Nash equilibrium, and `cost_weakestLinkStrictLiabilityGame_of_card_eq_two` matches
eqs. (7)-(11). -/
theorem strictLiability_balanced_boundary_checked :
    let R : SystemReliabilitySpec (Fin 2) :=
      { val := ![18, 9], unitCost := ![1, 2], prob := reliabilityCurve }
    R.val 0 ≠ R.val 1 ∧ R.unitCost 0 ≠ R.unitCost 1 ∧
    R.weakestLinkStrictLiabilityGame.IsPureNash (fun _ => 2) ∧
    (∀ x, R.weakestLinkStrictLiabilityGame.IsPureNash x ↔ ∃ z ≤ (2 : ℝ≥0), x = fun _ => z) ∧
    (∀ x, R.weakestLinkStrictLiabilityGame.cost 0 x =
      R.val 0 - (R.val 0 * R.prob (weakestLink x) -
        (1 - R.prob (weakestLink x)) * R.val 1 +
        (1 - R.prob (weakestLink x)) * R.val 0 - R.unitCost 0 * (x 0 : ℝ))) := by
  intro R
  have hCost : ∀ i, 0 < R.unitCost i := Fin.forall_fin_two.mpr ⟨by norm_num [R], by norm_num [R]⟩
  have hSL0 : R.weakestLinkStrictLiabilitySpec.val 0 = 9 :=
    R.weakestLinkStrictLiabilitySpec_val_of_card_eq_two (Fintype.card_fin 2) (j := 1) (by decide)
  have hSL1 : R.weakestLinkStrictLiabilitySpec.val 1 = 18 :=
    R.weakestLinkStrictLiabilitySpec_val_of_card_eq_two (Fintype.card_fin 2) (j := 0) (by decide)
  have hSoc : IsStandaloneOpt R.prob (∑ i, R.val i) (∑ i, R.unitCost i) 2 :=
    isStandaloneOpt_of_hasDerivAt (fun _ ht => hasDerivAt_reliabilityCurve ht)
      antitoneOn_reliabilityDeriv (by norm_num [Fin.sum_univ_two, R])
      (Or.inr (by norm_num [Fin.sum_univ_two, R, reliabilityDeriv]))
  have hOpt : ∀ i, IsStandaloneOpt R.prob
      (R.weakestLinkStrictLiabilitySpec.val i) (R.unitCost i) 2 :=
    Fin.forall_fin_two.mpr
      ⟨isStandaloneOpt_of_hasDerivAt (fun _ ht => hasDerivAt_reliabilityCurve ht)
        antitoneOn_reliabilityDeriv (by norm_num [hSL0])
        (Or.inr (by norm_num [hSL0, R, reliabilityDeriv])),
       isStandaloneOpt_of_hasDerivAt (fun _ ht => hasDerivAt_reliabilityCurve ht)
        antitoneOn_reliabilityDeriv (by norm_num [hSL1])
        (Or.inr (by norm_num [hSL1, R, reliabilityDeriv]))⟩
  have hBal : ∀ i j, R.weakestLinkStrictLiabilitySpec.val i / R.unitCost i =
      R.weakestLinkStrictLiabilitySpec.val j / R.unitCost j :=
    Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨rfl, by norm_num [hSL0, hSL1, R]⟩,
       Fin.forall_fin_two.mpr ⟨by norm_num [hSL0, hSL1, R], rfl⟩⟩
  refine ⟨by norm_num [R], by norm_num [R],
    R.isPureNash_weakestLinkStrictLiabilityGame_of_ratio_eq hCost hBal hSoc,
    fun x => ?_,
    fun x => R.cost_weakestLinkStrictLiabilityGame_of_card_eq_two (Fintype.card_fin 2)
      (by decide) x⟩
  simpa only [inf'_const] using
    R.isPureNash_weakestLinkStrictLiabilityGame_iff
      strictConcaveOn_reliabilityCurve hCost hOpt x

/-! ### 4. Kunreuther–Heal (2003) Table 2: pure, mixed, correlated, and taxed equilibria -/

/-- Kunreuther–Heal (2003) Table 2 instance (`p = 1/10, q = 4/5, L = 1000, c = 95`). -/
noncomputable def khTable2 : InterdependentSecuritySpec (Fin 2) :=
  symmetricIDSSpec (Fin 2) (1 / 10) (4 / 5) 1000 95

theorem khTable2_checked :
    khTable2.toCostGame.IsPureNash (fun _ => true) ∧
    khTable2.toCostGame.IsPureNash (fun _ => false) ∧
    khTable2.toCostGame.cost 0 (fun _ => true) = 95 ∧
    khTable2.toCostGame.cost 0 (fun _ => false) = 172 ∧
    ¬ khTable2.toCostGame.IsPureNash ![true, false] ∧
    (∃ (mix : Fin 2 → Bool → ℝ) (σ : Convexity.StdSimplex ℝ (Fin 2 → Bool)),
      khTable2.toCostGame.IsMixedNash mix ∧
      khTable2.toCostGame.IsCorrelatedEquilibrium σ ∧
      ∀ i, khTable2.toCostGame.expectedCost mix i -
        σ.weights.sum (fun s w => w * khTable2.toCostGame.cost i s) = 15 / 8) ∧
    ∀ σ : Convexity.StdSimplex ℝ (Fin 2 → Bool),
      (symmetricIDSSpec (Fin 2) (1 / 10) (4 / 5) 1000 (95 - 4)).toCostGame
        |>.IsCoarseCorrelatedEquilibrium σ →
      σ = Convexity.StdSimplex.single (fun _ => true) := by
  have hTrue : khTable2.toCostGame.IsPureNash (fun _ => true) := by
    rw [khTable2.isPureNash_allTrue_iff]
    intro _; norm_num [khTable2, symmetricIDSSpec]
  have hFalse : khTable2.toCostGame.IsPureNash (fun _ => false) := by
    rw [khTable2.isPureNash_allFalse_iff]
    intro i
    have hcard : ((univ.erase i).filter (fun _ : Fin 2 => !false)).card = 1 := by
      rw [filter_true_of_mem (fun _ _ => by simp), card_erase_of_mem (mem_univ i), card_univ,
        Fintype.card_fin]
    rw [khTable2,
      (symmetricIDSSpec_criticalCost_eq_geom_sum (1 / 10) (4 / 5) 1000 95 i (fun _ => false)).2,
      hcard]
    norm_num [symmetricIDSSpec]
  have hcostT : khTable2.toCostGame.cost 0 (fun _ => true) = 95 := by
    simp only [khTable2, InterdependentSecuritySpec.toCostGame, ↓reduceIte,
      InterdependentSecuritySpec.contagionProb_allTrue, mul_zero, add_zero, symmetricIDSSpec]
  have hcostF : khTable2.toCostGame.cost 0 (fun _ => false) = 172 := by
    have h := (symmetricIDSSpec_cost_allFalse_eq_geom_sum 1 (1 / 10) (4 / 5) 1000 95 0).2
    simpa only [khTable2] using h.trans (by norm_num)
  have hNoAsym : ¬ khTable2.toCostGame.IsPureNash ![true, false] := by
    intro hN
    rcases eq_const_of_isPureNash_symmetricIDSSpec (p := 1 / 10) (q := 4 / 5) (L := 1000) (c := 95)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (s := ![true, false]) hN with hAllT | hAllF
    · have h1 := hAllT 1
      simp at h1
    · have h0 := hAllF 0
      simp at h0
  obtain ⟨_, _, hMix, ⟨σ, hCE, _, hGap⟩, _⟩ :=
    symmetricIDSSpec_isMixedNash_and_correlated_strict_improvement
      (p := 1 / 10) (q := 4 / 5) (L := 1000) (c := 95)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hTrue, hFalse, hcostT, hcostF, hNoAsym, ⟨_, σ, hMix, hCE, fun i => ?_⟩, ?_⟩
  · exact (hGap i).trans (by norm_num)
  · intro τ hτ
    exact isCoarseCorrelatedEquilibrium_symmetricIDSSpec_taxed_unique
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Fintype.card_fin]) hτ

/-! ### 5. Heal–Kunreuther (2007) §5.2 3-airline 2-round domino tipping cascade -/

/-- Three-airline Class 1 IDS instance (`investCost = ![75, 85, 90]`, `contagion = 1/5`) exhibiting
a 2-round domino tipping cascade seeded by `{2}`. -/
noncomputable def threeAirlineCascade : InterdependentSecuritySpec (Fin 3) where
  directProb := fun _ => 1
  loss := fun _ => 100
  investCost := ![75, 85, 90]
  contagion := fun _ _ => 1 / 5

/-- Seed `{2}` does **not** tip airline `1` in one round (`80 < 85`), yet tips airline `0`
(`80 ≥ 75`) in round 1 and then airline `1` (`100 ≥ 85`) in round 2, reaching universal investment
`TipsAll {2}` which persists as a self-enforcing pure Nash equilibrium. -/
theorem threeAirlineCascade_two_round_tipping :
    ¬ threeAirlineCascade.IsCriticalCoalition {2} ∧
    threeAirlineCascade.TipsAll {2} ∧
    threeAirlineCascade.toCostGame.IsPureNash (fun _ => true) ∧
    threeAirlineCascade.toCostGame.IsPureNash (fun _ => false) := by
  -- Helper computing `noContagionProb` from unprotected peer count `(4/5)^k`.
  have hnoCont : ∀ (i : Fin 3) (s : Fin 3 → Bool),
      threeAirlineCascade.noContagionProb i s =
        (4 / 5 : ℝ) ^ ((univ.erase i).filter (fun j => !s j)).card := fun i s => by
    simp only [InterdependentSecuritySpec.noContagionProb, threeAirlineCascade, prod_const]
    norm_num
  have hNot1Step : ¬ threeAirlineCascade.IsCriticalCoalition {2} := by
    intro hCrit
    have h1 := hCrit 1 (by decide)
    have hc1 : ((univ.erase (1 : Fin 3)).filter
        (fun j => !decide (j ∈ ({2} : Finset (Fin 3))))).card = 1 := by decide
    rw [InterdependentSecuritySpec.criticalCost, hnoCont, hc1] at h1
    norm_num [threeAirlineCascade] at h1
  -- Compute round 1 (`![true, false, true]`), round 2 (`all true`), and round 3 (`all true`).
  have hStep1 : threeAirlineCascade.cascadeStep {2} (fun i => decide (i ∈ ({2} : Finset (Fin 3)))) =
      ![true, false, true] := by
    ext i
    simp only [InterdependentSecuritySpec.cascadeStep, InterdependentSecuritySpec.criticalCost,
      hnoCont]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have hc : ((univ.erase (0 : Fin 3)).filter
          (fun j => !decide (j ∈ ({2} : Finset (Fin 3))))).card = 1 := by decide
      simp only [hc]
      norm_num [threeAirlineCascade]
    · have hc : ((univ.erase (1 : Fin 3)).filter
          (fun j => !decide (j ∈ ({2} : Finset (Fin 3))))).card = 1 := by decide
      simp only [hc]
      norm_num [threeAirlineCascade]
    · simp
  have hStep2 : threeAirlineCascade.cascadeStep {2} ![true, false, true] = fun _ => true := by
    ext i
    simp only [InterdependentSecuritySpec.cascadeStep, InterdependentSecuritySpec.criticalCost,
      hnoCont]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have hc : ((univ.erase (0 : Fin 3)).filter (fun j => !(![true, false, true] j))).card = 1 :=
        by decide
      simp only [hc]
      norm_num [threeAirlineCascade]
    · have hc : ((univ.erase (1 : Fin 3)).filter (fun j => !(![true, false, true] j))).card = 0 :=
        by decide
      simp only [hc]
      norm_num [threeAirlineCascade]
    · simp
  have hStep3 : threeAirlineCascade.cascadeStep {2} (fun _ => true) = fun _ => true := by
    ext i
    simp only [InterdependentSecuritySpec.cascadeStep,
      InterdependentSecuritySpec.criticalCost_allTrue]
    fin_cases i <;> norm_num [threeAirlineCascade]
  have hTips : threeAirlineCascade.TipsAll {2} := by
    simp only [InterdependentSecuritySpec.TipsAll, Fintype.card_fin, Function.iterate_succ_apply',
      Function.iterate_zero_apply, hStep1, hStep2, hStep3]
  have hTrue : threeAirlineCascade.toCostGame.IsPureNash (fun _ => true) :=
    threeAirlineCascade.isPureNash_allTrue_of_tipsAll (fun _ => by norm_num [threeAirlineCascade])
      (fun _ => by norm_num [threeAirlineCascade]) (fun _ _ => by norm_num [threeAirlineCascade])
      (fun _ _ => by norm_num [threeAirlineCascade]) hTips
      (fun m hm => by rw [mem_singleton.mp hm]; norm_num [threeAirlineCascade])
  have hFalse : threeAirlineCascade.toCostGame.IsPureNash (fun _ => false) := by
    rw [threeAirlineCascade.isPureNash_allFalse_iff]
    intro i
    rw [InterdependentSecuritySpec.criticalCost, hnoCont]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have hc : ((univ.erase (0 : Fin 3)).filter (fun _ : Fin 3 => !false)).card = 2 := by decide
      rw [hc]; norm_num [threeAirlineCascade]
    · have hc : ((univ.erase (1 : Fin 3)).filter (fun _ : Fin 3 => !false)).card = 2 := by decide
      rw [hc]; norm_num [threeAirlineCascade]
    · have hc : ((univ.erase (2 : Fin 3)).filter (fun _ : Fin 3 => !false)).card = 2 := by decide
      rw [hc]; norm_num [threeAirlineCascade]
  exact ⟨hNot1Step, hTips, hTrue, hFalse⟩

/-! ### 6. Counterexamples to unaligned-cost HK2007 Theorem 3 & aligned positive check -/

/-- **1-step counterexample (`Fin 3`)**: `qExt = ![4/10, 3/10, 1/10]`, `investCost = ![89, 95, 59]`.
Both `all false` and `all true` are pure Nash equilibria and `{1}` (`qExt 1 = 3/10`) is a 1-step
critical coalition, yet top-externality `{0}` (`qExt 0 = 4/10`) is **not** a 1-step critical
coalition because `criticalCost 1 (seed {0}) = 90 < 95 = investCost 1`. -/
noncomputable def hkThm3Counterexample3 : InterdependentSecuritySpec (Fin 3) where
  directProb := fun _ => 1
  loss := fun _ => 100
  investCost := ![89, 95, 59]
  contagion := fun j _ => (![(4 / 10 : ℝ), 3 / 10, 1 / 10] j)

theorem hkThm3Counterexample3_checked :
    hkThm3Counterexample3.toCostGame.IsPureNash (fun _ => true) ∧
    hkThm3Counterexample3.toCostGame.IsPureNash (fun _ => false) ∧
    hkThm3Counterexample3.IsCriticalCoalition {1} ∧
    ¬ hkThm3Counterexample3.IsCriticalCoalition {0} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hkThm3Counterexample3.isPureNash_allTrue_iff]
    intro i; fin_cases i <;> norm_num [hkThm3Counterexample3]
  · rw [hkThm3Counterexample3.isPureNash_allFalse_iff]
    intro i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have hs : (univ.erase (0 : Fin 3)).filter (fun _ : Fin 3 => !false) = {1, 2} := by decide
      rw [InterdependentSecuritySpec.criticalCost, InterdependentSecuritySpec.noContagionProb, hs,
        prod_pair (by decide)]
      norm_num [hkThm3Counterexample3]
    · have hs : (univ.erase (1 : Fin 3)).filter (fun _ : Fin 3 => !false) = {0, 2} := by decide
      rw [InterdependentSecuritySpec.criticalCost, InterdependentSecuritySpec.noContagionProb, hs,
        prod_pair (by decide)]
      norm_num [hkThm3Counterexample3]
    · have hs : (univ.erase (2 : Fin 3)).filter (fun _ : Fin 3 => !false) = {0, 1} := by decide
      rw [InterdependentSecuritySpec.criticalCost, InterdependentSecuritySpec.noContagionProb, hs,
        prod_pair (by decide)]
      norm_num [hkThm3Counterexample3]
  · intro j hj
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj ⊢
    · have hs : (univ.erase (0 : Fin 3)).filter
          (fun u => !decide (u ∈ ({1} : Finset (Fin 3)))) = {2} := by decide
      rw [InterdependentSecuritySpec.criticalCost, InterdependentSecuritySpec.noContagionProb, hs,
        prod_singleton]
      norm_num [hkThm3Counterexample3]
    · exact False.elim (hj (mem_singleton_self 1))
    · have hs : (univ.erase (2 : Fin 3)).filter
          (fun u => !decide (u ∈ ({1} : Finset (Fin 3)))) = {0} := by decide
      rw [InterdependentSecuritySpec.criticalCost, InterdependentSecuritySpec.noContagionProb, hs,
        prod_singleton]
      norm_num [hkThm3Counterexample3]
  · intro hCrit0
    have h1 := hCrit0 1 (by decide)
    have hs : (univ.erase (1 : Fin 3)).filter
        (fun u => !decide (u ∈ ({0} : Finset (Fin 3)))) = {2} := by decide
    rw [InterdependentSecuritySpec.criticalCost, InterdependentSecuritySpec.noContagionProb, hs,
      prod_singleton] at h1
    norm_num [hkThm3Counterexample3] at h1

/-- **Multi-step `TipsAll` counterexample (`Fin 4`)**: `qExt = ![4/10, 35/100, 14/100, 14/100]`,
`investCost = ![70, 95, 85, 85]`. Seed `{1}` (`qExt 1 = 35/100`) tips all 4 agents in 2 rounds,
whereas top-externality `{0}` (`qExt 0 = 4/10`) stalls at `{0}` (`¬ TipsAll {0}`). -/
noncomputable def hkThm3Counterexample4 : InterdependentSecuritySpec (Fin 4) where
  directProb := fun _ => 1
  loss := fun _ => 100
  investCost := ![70, 95, 85, 85]
  contagion := fun j _ => (![(4 / 10 : ℝ), 35 / 100, 14 / 100, 14 / 100] j)

theorem hkThm3Counterexample4_checked :
    hkThm3Counterexample4.TipsAll {1} ∧ ¬ hkThm3Counterexample4.TipsAll {0} := by
  -- First show `cascadeStep {0}` fixes `seed {0}`, so `{0}` never tips anyone!
  have hStuck0 : hkThm3Counterexample4.cascadeStep {0}
      (fun i => decide (i ∈ ({0} : Finset (Fin 4)))) =
      (fun i => decide (i ∈ ({0} : Finset (Fin 4)))) := by
    ext i
    simp only [InterdependentSecuritySpec.cascadeStep]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · simp
    · have hs : (univ.erase (1 : Fin 4)).filter
          (fun u => !decide (u ∈ ({0} : Finset (Fin 4)))) = {2, 3} := by decide
      simp only [InterdependentSecuritySpec.criticalCost,
        InterdependentSecuritySpec.noContagionProb, hs, prod_pair (by decide : (2 : Fin 4) ≠ 3)]
      norm_num [hkThm3Counterexample4]
    · have hs : (univ.erase (2 : Fin 4)).filter
          (fun u => !decide (u ∈ ({0} : Finset (Fin 4)))) = {1, 3} := by decide
      simp only [InterdependentSecuritySpec.criticalCost,
        InterdependentSecuritySpec.noContagionProb, hs, prod_pair (by decide : (1 : Fin 4) ≠ 3)]
      norm_num [hkThm3Counterexample4]
    · have hs : (univ.erase (3 : Fin 4)).filter
          (fun u => !decide (u ∈ ({0} : Finset (Fin 4)))) = {1, 2} := by decide
      simp only [InterdependentSecuritySpec.criticalCost,
        InterdependentSecuritySpec.noContagionProb, hs, prod_pair (by decide : (1 : Fin 4) ≠ 2)]
      norm_num [hkThm3Counterexample4]
  have hNotTips0 : ¬ hkThm3Counterexample4.TipsAll {0} := by
    intro hT
    simp only [InterdependentSecuritySpec.TipsAll, Fintype.card_fin, Function.iterate_succ_apply',
      Function.iterate_zero_apply, hStuck0] at hT
    have h1 := congrFun hT 1
    revert h1
    decide
  -- Show `{1}` reaches `{0, 1}` (`![true, true, false, false]`) in wave 1 and `all true` in wave 2.
  have hWave1 : hkThm3Counterexample4.cascadeStep {1}
      (fun i => decide (i ∈ ({1} : Finset (Fin 4)))) = ![true, true, false, false] := by
    ext i
    simp only [InterdependentSecuritySpec.cascadeStep]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have hs : (univ.erase (0 : Fin 4)).filter
          (fun u => !decide (u ∈ ({1} : Finset (Fin 4)))) = {2, 3} := by decide
      simp only [InterdependentSecuritySpec.criticalCost,
        InterdependentSecuritySpec.noContagionProb, hs, prod_pair (by decide : (2 : Fin 4) ≠ 3)]
      norm_num [hkThm3Counterexample4]
    · simp
    · have hs : (univ.erase (2 : Fin 4)).filter
          (fun u => !decide (u ∈ ({1} : Finset (Fin 4)))) = {0, 3} := by decide
      simp only [InterdependentSecuritySpec.criticalCost,
        InterdependentSecuritySpec.noContagionProb, hs, prod_pair (by decide : (0 : Fin 4) ≠ 3)]
      norm_num [hkThm3Counterexample4]
    · have hs : (univ.erase (3 : Fin 4)).filter
          (fun u => !decide (u ∈ ({1} : Finset (Fin 4)))) = {0, 2} := by decide
      simp only [InterdependentSecuritySpec.criticalCost,
        InterdependentSecuritySpec.noContagionProb, hs, prod_pair (by decide : (0 : Fin 4) ≠ 2)]
      norm_num [hkThm3Counterexample4]
  have hWave2 : hkThm3Counterexample4.cascadeStep {1} ![true, true, false, false] =
      fun _ => true := by
    ext i
    simp only [InterdependentSecuritySpec.cascadeStep]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have hs : (univ.erase (0 : Fin 4)).filter
          (fun u => !(![true, true, false, false] u)) = {2, 3} := by decide
      simp only [InterdependentSecuritySpec.criticalCost,
        InterdependentSecuritySpec.noContagionProb, hs, prod_pair (by decide : (2 : Fin 4) ≠ 3)]
      norm_num [hkThm3Counterexample4]
    · simp
    · have hs : (univ.erase (2 : Fin 4)).filter
          (fun u => !(![true, true, false, false] u)) = {3} := by decide
      simp only [InterdependentSecuritySpec.criticalCost,
        InterdependentSecuritySpec.noContagionProb, hs, prod_singleton]
      norm_num [hkThm3Counterexample4]
    · have hs : (univ.erase (3 : Fin 4)).filter
          (fun u => !(![true, true, false, false] u)) = {2} := by decide
      simp only [InterdependentSecuritySpec.criticalCost,
        InterdependentSecuritySpec.noContagionProb, hs, prod_singleton]
      norm_num [hkThm3Counterexample4]
  have hWave3 : hkThm3Counterexample4.cascadeStep {1} (fun _ => true) = fun _ => true := by
    ext i
    simp only [InterdependentSecuritySpec.cascadeStep,
      InterdependentSecuritySpec.criticalCost_allTrue]
    fin_cases i <;> norm_num [hkThm3Counterexample4]
  have hTips1 : hkThm3Counterexample4.TipsAll {1} := by
    simp only [InterdependentSecuritySpec.TipsAll, Fintype.card_fin, Function.iterate_succ_apply',
      Function.iterate_zero_apply, hWave1, hWave2, hWave3]
  exact ⟨hTips1, hNotTips0⟩

/-- **Positive check of `isCriticalCoalition_of_higher_contagion`**: when normalized reluctance is
aligned (`investCost = ![89, 88, 59]`, `qExt = ![4/10, 3/10, 1/10]`), `{1}` is a 1-step critical
coalition (`90 ≥ 89` and `60 ≥ 59` both tip) and `isCriticalCoalition_of_higher_contagion`
transfers criticality to top-externality `{0}`. -/
theorem hkThm3Aligned_positive_checked :
    let G : InterdependentSecuritySpec (Fin 3) := {
      directProb := fun _ => 1
      loss := fun _ => 100
      investCost := ![89, 88, 59]
      contagion := fun j _ => (![(4 / 10 : ℝ), 3 / 10, 1 / 10] j)
    }
    G.IsCriticalCoalition {1} ∧ G.IsCriticalCoalition {0} := by
  intro G
  have hCrit1 : G.IsCriticalCoalition {1} := by
    intro j hj
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj ⊢
    · have hs : (univ.erase (0 : Fin 3)).filter
          (fun u => !decide (u ∈ ({1} : Finset (Fin 3)))) = {2} := by decide
      rw [InterdependentSecuritySpec.criticalCost, InterdependentSecuritySpec.noContagionProb, hs,
        prod_singleton]
      norm_num [G]
    · exact False.elim (hj (mem_singleton_self 1))
    · have hs : (univ.erase (2 : Fin 3)).filter
          (fun u => !decide (u ∈ ({1} : Finset (Fin 3)))) = {0} := by decide
      rw [InterdependentSecuritySpec.criticalCost, InterdependentSecuritySpec.noContagionProb, hs,
        prod_singleton]
      norm_num [G]
  have hPair : ∀ j ∈ ({0} : Finset (Fin 3)) \ {1}, ∀ k ∈ ({1} : Finset (Fin 3)) \ {0},
      j = 0 ∧ k = 1 := fun j hj k hk =>
    ⟨mem_singleton.mp (mem_sdiff.mp hj).1, mem_singleton.mp (mem_sdiff.mp hk).1⟩
  have hCrit0 : G.IsCriticalCoalition {0} :=
    G.isCriticalCoalition_of_higher_contagion
      (qExt := ![(4 / 10 : ℝ), 3 / 10, 1 / 10])
      (fun _ => zero_lt_one) (fun _ => by norm_num) (fun _ _ _ => rfl)
      (fun j => by fin_cases j <;> norm_num) (by decide)
      (fun j hj k hk => by
        obtain ⟨rfl, rfl⟩ := hPair j hj k hk
        norm_num)
      (fun j hj k hk => by
        obtain ⟨rfl, rfl⟩ := hPair j hj k hk
        norm_num [G]) hCrit1
  exact ⟨hCrit1, hCrit0⟩

/-- Tie-breaking boundary witness (`Fin 1` with `directProb = loss = investCost = 1` and
`contagion = 0`): both `fun _ => false` and `fun _ => true` are pure Nash equilibria, yet
`bestResponse` maps `fun _ => false` to `fun _ => true`, so iterating `bestResponse` from `⊥` does
not return the least pure Nash equilibrium. Also verifies external `module` access to exposed
`contagionProb`, `contagionProb_nonneg`, `toCostGame.cost`, and `bestResponse`. -/
example :
    (let G : InterdependentSecuritySpec (Fin 1) :=
      { directProb := fun _ => 1
        loss := fun _ => 1
        investCost := fun _ => 1
        contagion := fun _ _ => 0 }
    G.toCostGame.IsPureNash (fun _ => false) ∧
      G.toCostGame.IsPureNash (fun _ => true) ∧
      G.bestResponse (fun _ => false) = (fun _ => true) ∧
      G.bestResponse^[Fintype.card (Fin 1)] (fun _ => false) = (fun _ => true)) ∧
    (let G2 : InterdependentSecuritySpec (Fin 2) :=
      { directProb := ![0, 1 / 2]
        loss := ![4, 4]
        investCost := ![1, 1]
        contagion := fun _ _ => 1 / 2 }
    G2.contagionProb 0 (fun _ => false) = 1 / 2 ∧
      0 ≤ G2.contagionProb 0 (fun _ => false) ∧
      G2.toCostGame.cost 0 (fun _ => false) = 2 ∧
      G2.bestResponse (fun _ => false) 0 = false) := by
  refine ⟨?_, ?_⟩
  · intro G
    have hfalse : G.toCostGame.IsPureNash (fun _ => false) := by
      rw [G.isPureNash_allFalse_iff]
      intro i
      simp [G, InterdependentSecuritySpec.criticalCost, InterdependentSecuritySpec.noContagionProb]
    have htrue : G.toCostGame.IsPureNash (fun _ => true) := by
      rw [G.isPureNash_allTrue_iff]
      intro i
      norm_num [G]
    have hbr : G.bestResponse (fun _ => false) = (fun _ => true) := by
      ext i
      simp [G, InterdependentSecuritySpec.bestResponse, InterdependentSecuritySpec.criticalCost,
        InterdependentSecuritySpec.noContagionProb]
    refine ⟨hfalse, htrue, hbr, ?_⟩
    simpa [Fintype.card_fin] using hbr
  · intro G2
    have hcont : G2.contagionProb 0 (fun _ => false) = 1 / 2 := by
      simp [G2, InterdependentSecuritySpec.contagionProb,
        InterdependentSecuritySpec.noContagionProb]
    have hnn : 0 ≤ G2.contagionProb 0 (fun _ => false) :=
      G2.contagionProb_nonneg (fun _ _ => by norm_num [G2]) (fun _ _ => by norm_num [G2]) _ _
    have hcost : G2.toCostGame.cost 0 (fun _ => false) = 2 := by
      simp [G2, InterdependentSecuritySpec.toCostGame, InterdependentSecuritySpec.contagionProb,
        InterdependentSecuritySpec.noContagionProb]
      norm_num
    have hbr0 : G2.bestResponse (fun _ => false) 0 = false := by
      simp [G2, InterdependentSecuritySpec.bestResponse, InterdependentSecuritySpec.criticalCost]
    exact ⟨hcont, hnn, hcost, hbr0⟩

end CslibFrontierTests.GameTheory.SecurityEconomics

/-!
# Checked instances and boundary witnesses for security protocol adoption games

Concrete non-vacuous checks for `CslibFrontier.GameTheory.Security.ProtocolAdoption`:

1. **5-agent symmetric DNSSEC-like bootstrapping trap (`v(k) = k`, `r = 0`, `c = 5/2`):**
   * Zero adoption and universal adoption are both strict pure Nash equilibria, universal adoption
     strictly Pareto-dominates zero adoption and is a Strong Nash equilibrium, zero adoption fails
     `IsStrongEquilibrium`, and no partial-adoption profile is a pure Nash equilibrium.
   * A club/organization `C = {0, 1, 2}` of size `3` reaches critical mass (`3 > 5/2`), has a
     strictly beneficial coalitional deviation from zero adoption, and tips the remaining two
     endpoints to universal adoption in one wave.
2. **SSH/IPsec intraorganizational-benefit bootstrapping (`Fin 5`):**
   * Giving a 2-endpoint organization `{0, 1}` intraorganizational benefit `intrinsic = 3` (while
     outsiders have `intrinsic = 0`, `adoptCost = 5/2`, `netBenefit k = k`) eliminates the
     zero-adoption trap, reaches universal adoption in 2 waves, and makes `fun _ => true` the
     **unique** pure Nash equilibrium.
3. **Heterogeneous boundary witness (`Fin 2`):**
   * When agents have asymmetric adoption costs (`adoptCost = ![1/2, 5/2]`, `netBenefit k = k`),
     the partial profile `![true, false]` is a strict pure Nash equilibrium, confirming that
     symmetry is essential for `eq_const_of_isPureNash_symmetricAdoptionSpec`.
-/


namespace CslibFrontierTests.GameTheory.ProtocolAdoption

open Cslib.GameTheory Finset

/-- Linear network externality `v(k) = (k : ℝ)`. -/
abbrev linearExt (k : ℕ) : ℝ := (k : ℝ)

theorem strictMono_linearExt : StrictMono linearExt := fun _ _ h => Nat.cast_lt.mpr h

/-- Five-agent symmetric protocol adoption instance (`r = 0`, `c = 5/2`, `v(k) = k`). -/
noncomputable abbrev dnssecTrap : ProtocolAdoptionSpec (Fin 5) :=
  symmetricAdoptionSpec (Fin 5) 0 (5 / 2) linearExt

theorem dnssecTrap_and_club_checked :
    dnssecTrap.toPayoffGame.IsStrictPureNash (fun _ => false) ∧
    dnssecTrap.toPayoffGame.IsStrictPureNash (fun _ => true) ∧
    dnssecTrap.toCostGame.IsStrongNash (fun _ => true) ∧
    ¬ dnssecTrap.toCostGame.IsStrongEquilibrium (fun _ => false) ∧
    ¬ dnssecTrap.toPayoffGame.IsPureNash ![true, true, false, false, false] ∧
    dnssecTrap.toCostGame.IsStrictlyBeneficialDeviation (fun _ => false) {0, 1, 2}
      (fun _ => true) ∧
    dnssecTrap.bestResponseLow (fun _ => strictMono_linearExt.monotone)
      (fun i => decide (i ∈ ({0, 1, 2} : Finset (Fin 5)))) = (fun _ => true) := by
  have hMono : ∀ i : Fin 5, Monotone (dnssecTrap.netBenefit i) :=
    fun _ => strictMono_linearExt.monotone
  obtain ⟨hFalse, hTrue, _, hStrong, hNotStrong⟩ :=
    dnssecTrap.bootstrappingTrap_and_strongNash hMono
      (fun _ => by norm_num [dnssecTrap, symmetricAdoptionSpec, linearExt])
      (fun _ => by norm_num [dnssecTrap, symmetricAdoptionSpec, linearExt])
  have hNoPartial : ¬ dnssecTrap.toPayoffGame.IsPureNash ![true, true, false, false, false] := by
    intro hN
    rcases eq_const_of_isPureNash_symmetricAdoptionSpec strictMono_linearExt hN with hT | hF
    · have h2 := hT 2; simp at h2
    · have h0 := hF 0; simp at h0
  have hCard : ({0, 1, 2} : Finset (Fin 5)).card = 3 := by decide
  obtain ⟨hDev, hWave, _⟩ :=
    dnssecTrap.club_bootstrapping_and_tipping hMono (C := {0, 1, 2}) (by decide)
      (fun _ _ => by rw [hCard]; norm_num [dnssecTrap, symmetricAdoptionSpec, linearExt])
      (fun _ _ => by rw [hCard]; norm_num [dnssecTrap, symmetricAdoptionSpec, linearExt])
  exact ⟨hFalse, hTrue, hStrong, hNotStrong, hNoPartial, hDev, hWave⟩

/-- Five-agent SSH/IPsec organizational-bootstrapping instance: endpoints `{0, 1}` receive
intraorganizational benefit `3` (`> 5/2`), outsiders receive `0`, and `v(k) = k`. -/
noncomputable abbrev sshOrgBootstrap : ProtocolAdoptionSpec (Fin 5) where
  adoptCost := fun _ => 5 / 2
  intrinsic := fun i => if i ∈ ({0, 1} : Finset (Fin 5)) then 3 else 0
  netBenefit := fun _ => linearExt

theorem sshOrgBootstrap_unique_equilibrium :
    (sshOrgBootstrap.bestResponseLow (fun _ => strictMono_linearExt.monotone))^[2]
      (fun _ => false) = (fun _ => true) ∧
    sshOrgBootstrap.toPayoffGame.IsStrictPureNash (fun _ => true) ∧
    (∀ s, sshOrgBootstrap.toPayoffGame.IsPureNash s → s = fun _ => true) := by
  have hCard : ({0, 1} : Finset (Fin 5)).card = 2 := by decide
  exact sshOrgBootstrap.intraorg_bootstrapping_unique_equilibrium
    (fun _ => strictMono_linearExt.monotone) (C := {0, 1})
    (fun i hi => by simp only [hi, ↓reduceIte, linearExt]; norm_num)
    (fun j hj => by simp only [hj, ↓reduceIte, hCard, linearExt]; norm_num)

/-- Boundary witness: heterogeneous costs (`adoptCost = ![1/2, 5/2]`) admit the non-extreme strict
pure Nash equilibrium `![true, false]`. -/
theorem heterogeneous_partial_pureNash :
    let G : ProtocolAdoptionSpec (Fin 2) := {
      adoptCost := ![1 / 2, 5 / 2]
      intrinsic := fun _ => 0
      netBenefit := fun _ => linearExt
    }
    G.toPayoffGame.IsStrictPureNash ![true, false] := by
  intro G
  rw [G.isStrictPureNash_toPayoffGame_iff]
  have hcnt : ProtocolAdoptionSpec.adopterCount ![true, false] = 1 := by decide
  intro i
  rw [hcnt]
  fin_cases i
  · exact ⟨fun _ => by norm_num [G, linearExt], fun h => by simp at h⟩
  · exact ⟨fun h => by simp at h, fun _ => by norm_num [G, linearExt]⟩

end CslibFrontierTests.GameTheory.ProtocolAdoption
