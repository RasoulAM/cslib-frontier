/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Market.EisenbergGale
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Positivity

/-!
# Money-good reduction and the Garg–Kapoor auction algorithm for linear Arrow–Debreu markets

This module formalizes Sections 5.11 and 5.12 of [Vazirani2007] (pp. 121–124):

1. **Money-good reduction from linear Fisher to linear Arrow–Debreu markets ([Vazirani2007],
   Section 5.11, p. 122):** `LinearFisherMarket.toMoneyExchangeMarket` embeds an `m`-buyer,
   `n`-good linear Fisher market into an `(m + 1)`-agent, `(n + 1)`-good `LinearExchangeMarket`
   by adjoining money (`none : Option G`) as an extra good and a seller (`none : Option I`) who
   endows all market goods and derives utility exclusively from money. This reduction is distinct
   from the same-`(I, G)` proportional-endowment embedding `FisherMarket.toExchangeMarket`
   ([CodenottiVaradarajan2007], Section 6.1.7). We prove exact equivalence of equilibria
   (`isEquilibrium_iff_toMoneyExchangeMarket`) and rescaling recovery from any competitive
   equilibrium of the reduced exchange market (`isEquilibrium_of_toMoneyExchangeMarket`).

2. **The Garg–Kapoor `(1 + ε)`-auction algorithm for linear Arrow–Debreu markets ([Vazirani2007],
   Section 5.12, pp. 122–124):** starting from unit prices `p_j = 1` and unsold goods, each
   round processes agents in a fixed order `agents : List I`. Each agent with positive surplus
   spends on a maximum bang-per-buck good `g` by first buying any unsold units at `p_g`, next
   repricing its own holdings from `p_g` to `(1 + ε) p_g`, and then outbidding other holders of `g`
   at `p_g` to acquire units at `(1 + ε) p_g`. When no units of `g` remain unsold or at `p_g`,
   `p_g` is raised to `(1 + ε) p_g`, ending the current iteration and updating agents' endowment
   incomes. When total surplus drops to at most `ε · a_min` at the end of a round, any remaining
   unsold goods are assigned to an arbitrary agent so the market clears exactly.

## Main definitions

* `Cslib.GameTheory.Market.LinearFisherMarket.toMoneyExchangeMarket`,
  `Cslib.GameTheory.Market.LinearFisherMarket.toMoneyAllocation`,
  `Cslib.GameTheory.Market.LinearFisherMarket.toMoneyPrice`: the `(m + 1)`-agent, `(n + 1)`-good
  Fisher-to-Arrow–Debreu money reduction ([Vazirani2007], Section 5.11, p. 122).
* `Cslib.GameTheory.Market.LinearExchangeMarket.optUtility`,
  `Cslib.GameTheory.Market.LinearExchangeMarket.IsApproxEquilibrium`: optimal bundle utility at
  positive prices and the `(1 - ε)^2`-approximate clearing equilibrium notion of [Vazirani2007],
  Section 5.12, p. 122.
* `Cslib.GameTheory.Market.LinearExchangeMarket.AuctionState`,
  `Cslib.GameTheory.Market.LinearExchangeMarket.AuctionInv`,
  `Cslib.GameTheory.Market.LinearExchangeMarket.AuctionIterResult`,
  `Cslib.GameTheory.Market.LinearExchangeMarket.auctionIteration`,
  `Cslib.GameTheory.Market.LinearExchangeMarket.AuctionStats`,
  `Cslib.GameTheory.Market.LinearExchangeMarket.auctionAlgorithm`: state, invariants, per-iteration
  runner, counters, and full deterministic execution of the Garg–Kapoor auction algorithm.

## Main results

* `Cslib.GameTheory.Market.LinearFisherMarket.isEquilibrium_iff_toMoneyExchangeMarket`,
  `Cslib.GameTheory.Market.LinearFisherMarket.isEquilibrium_of_toMoneyExchangeMarket`:
  exact equilibrium correspondence for the Section 5.11 money-good reduction.
* `Cslib.GameTheory.Market.LinearExchangeMarket.auctionIteration_spec`: **Lemma 5.23**
  ([Vazirani2007], p. 123): each iteration executes at most
  `⌊log_{1+ε}(n p_max / (ε a_min))⌋ + 1` rounds (`O((1 / ε) log(n p_max / (ε a_min)))`).
* `Cslib.GameTheory.Market.LinearExchangeMarket.AuctionInv.totalPriceSteps_le`: **Lemma 5.24**
  ([Vazirani2007], p. 123): total price-raising iterations are at most
  `n · ⌊log_{1+ε} p_max⌋` (`O((n / ε) log p_max)`).
* `Cslib.GameTheory.Market.LinearExchangeMarket.AuctionInv.isApproxEquilibrium_finalAllocation`:
  **Lemma 5.25** ([Vazirani2007], p. 124): at termination (`totalSurplus ≤ ε · a_min`), the
  clearing allocation provides every agent utility at least `(1 - ε)^2` times her optimal bundle
  utility at the terminating prices.
* `Cslib.GameTheory.Market.LinearExchangeMarket.auctionAlgorithm_spec`,
  `Cslib.GameTheory.Market.LinearExchangeMarket.auctionAlgorithm_turns_le_real`: combinatorial step
  towards Theorem 5.26 ([Vazirani2007], Section 5.12, p. 124), not its running-time claim:
  `auctionAlgorithm` is `noncomputable` (choosing maximum bang-per-buck goods via classical choice
  and leaving inner outbidding list scans uncharged) and certifies combinatorial iteration, round,
  and agent-turn counters only. For unit-supply linear Arrow–Debreu markets with positive
  endowments and utilities in `[v_min, v_max]`, it terminates with a `(1 - ε)^2`-approximate
  equilibrium, budget- and supply-feasible `(1 - ε)^2`-optimal pre-redistribution holdings, at
  least one good at price `1`, all prices bounded by `p_max = (1 + ε) v_max / v_min`, and
  combinatorial turn bounds matching
  `O((m n / ε^2) log(v_max / v_min) log(n v_max / (ε a_min v_min)))` (a machine-level Word-RAM or
  Turing-machine running-time theorem remains open under #7789).

## Source notes

Three minor slips in the printed text of [Vazirani2007], Sections 5.11–5.12 (pp. 122–124) are
addressed explicitly:
1. Page 122 prints `a_i = ∑_{j=1}^m e_{ij}` where the sum is over the `n` goods (`G`).
2. Page 122 introduces `u_min, u_max` for minimum and maximum utilities, whereas page 124 writes
   `v_min, v_max`; both denote the same bounds on `E.utility i g`.
3. Page 124 bounds `p_max ≤ v_max / v_min`; because a good's price may be raised by `1 + ε` from
   a pre-raise price `≤ v_max / v_min`, the exact post-raise bound is
   `p_max ≤ (1 + ε) · v_max / v_min`, which changes the logarithmic factor only by an additive `1`.

## References

* [Vazirani2007]
-/

public section

namespace Cslib.GameTheory.Market

open Finset

/-! ### Section 5.11: Money-good reduction from linear Fisher to linear Arrow–Debreu -/

namespace LinearFisherMarket

section MoneyReduction

variable {I G : Type*}

/-- **Money-good Fisher-to-Arrow–Debreu reduction** ([Vazirani2007], Section 5.11, p. 122):
adjoin money (`none : Option G`) as the `(n + 1)`-st good and a seller (`none : Option I`) as the
`(m + 1)`-st agent. Each buyer `some i` brings `M.budget i` units of money and values only goods
`some g` according to `M.utility i g`; the seller `none` brings all market goods `M.supply g` and
values only money (`none`) with marginal utility `1`. -/
def toMoneyExchangeMarket (M : LinearFisherMarket I G) :
    LinearExchangeMarket (Option I) (Option G) where
  endowment
    | some i, none => M.budget i
    | some _, some _ => 0
    | none, none => 0
    | none, some g => M.supply g
  utility
    | some _, none => 0
    | some i, some g => M.utility i g
    | none, none => 1
    | none, some _ => 0
  endowment_nonneg i g := by
    cases i <;> cases g
    exacts [le_rfl, M.supply_nonneg _, M.budget_nonneg _, le_rfl]
  utility_nonneg i g := by
    cases i <;> cases g
    exacts [zero_le_one, le_rfl, le_rfl, M.utility_nonneg _ _]

@[simp] theorem toMoneyExchangeMarket_endowment_some_none (M : LinearFisherMarket I G) (i : I) :
    M.toMoneyExchangeMarket.endowment (some i) none = M.budget i := by rfl

@[simp] theorem toMoneyExchangeMarket_endowment_some_some (M : LinearFisherMarket I G) (i : I)
    (g : G) :
    M.toMoneyExchangeMarket.endowment (some i) (some g) = 0 := by rfl

@[simp] theorem toMoneyExchangeMarket_endowment_none_none (M : LinearFisherMarket I G) :
    M.toMoneyExchangeMarket.endowment none none = 0 := by rfl

@[simp] theorem toMoneyExchangeMarket_endowment_none_some (M : LinearFisherMarket I G) (g : G) :
    M.toMoneyExchangeMarket.endowment none (some g) = M.supply g := by rfl

@[simp] theorem toMoneyExchangeMarket_utility_some_none (M : LinearFisherMarket I G) (i : I) :
    M.toMoneyExchangeMarket.utility (some i) none = 0 := by rfl

@[simp] theorem toMoneyExchangeMarket_utility_some_some (M : LinearFisherMarket I G) (i : I)
    (g : G) :
    M.toMoneyExchangeMarket.utility (some i) (some g) = M.utility i g := by rfl

@[simp] theorem toMoneyExchangeMarket_utility_none_none (M : LinearFisherMarket I G) :
    M.toMoneyExchangeMarket.utility none none = 1 := by rfl

@[simp] theorem toMoneyExchangeMarket_utility_none_some (M : LinearFisherMarket I G) (g : G) :
    M.toMoneyExchangeMarket.utility none (some g) = 0 := by rfl

/-- Extend a Fisher allocation `x : I → G → ℝ` to the money-good exchange market by giving each
buyer `some i` bundle `x i` (and zero money) and giving the seller `none` the entire money supply
`M.toFisherMarket.totalBudget` (and zero goods). -/
def toMoneyAllocation [Fintype I] [Fintype G] (M : LinearFisherMarket I G) (x : I → G → ℝ) :
    Option I → Option G → ℝ
  | some i, some g => x i g
  | some _, none => 0
  | none, none => M.toFisherMarket.totalBudget
  | none, some _ => 0

/-- Extend Fisher prices `p : G → ℝ` to the money-good exchange market with money numéraire price
`1`. -/
def toMoneyPrice (p : G → ℝ) : Option G → ℝ
  | none => 1
  | some g => p g

@[simp] theorem toMoneyPrice_none (p : G → ℝ) : toMoneyPrice p none = 1 := by rfl

@[simp] theorem toMoneyPrice_some (p : G → ℝ) (g : G) : toMoneyPrice p (some g) = p g := by rfl

variable [Fintype I] [Fintype G]

theorem toMoneyExchangeMarket_totalSupply_none (M : LinearFisherMarket I G) :
    M.toMoneyExchangeMarket.toExchangeMarket.totalSupply none = M.toFisherMarket.totalBudget := by
  rw [ExchangeMarket.totalSupply_eq_sum, FisherMarket.totalBudget_eq_sum, Fintype.sum_option]
  simp [toMoneyExchangeMarket]

theorem toMoneyExchangeMarket_totalSupply_some (M : LinearFisherMarket I G) (g : G) :
    M.toMoneyExchangeMarket.toExchangeMarket.totalSupply (some g) = M.supply g := by
  rw [ExchangeMarket.totalSupply_eq_sum, Fintype.sum_option]
  simp [toMoneyExchangeMarket]

omit [Fintype I] in
theorem toMoneyExchangeMarket_income_some (M : LinearFisherMarket I G) (p : Option G → ℝ) (i : I) :
    M.toMoneyExchangeMarket.toExchangeMarket.income p (some i) = p none * M.budget i := by
  rw [ExchangeMarket.income_eq, expenditure_eq_sum, Fintype.sum_option]
  simp [toMoneyExchangeMarket]

omit [Fintype I] in
theorem toMoneyExchangeMarket_income_none (M : LinearFisherMarket I G) (p : Option G → ℝ) :
    M.toMoneyExchangeMarket.toExchangeMarket.income p none =
      expenditure (fun g => p (some g)) M.supply := by
  rw [ExchangeMarket.income_eq, expenditure_eq_sum, expenditure_eq_sum, Fintype.sum_option]
  simp [toMoneyExchangeMarket]

omit [Fintype I] [Fintype G] in
private theorem toMoneyExchangeMarket_nonsatiated {M : LinearFisherMarket I G}
    (hns : ∀ i, ∃ g, 0 < M.utility i g) :
    ∀ i : Option I, ∃ g : Option G, 0 < M.toMoneyExchangeMarket.utility i g :=
  Option.rec ⟨none, by simp⟩ fun i => let ⟨g, hg⟩ := hns i; ⟨some g, hg⟩

/-- **Equilibrium recovery from the Section 5.11 money-good reduction** ([Vazirani2007],
Section 5.11, p. 122): in a non-degenerate linear Fisher market `M`, any competitive equilibrium
`(x', p')` of `M.toMoneyExchangeMarket` with positive money price `0 < p' none` projects directly
to an exact Fisher equilibrium `(fun i g => x' (some i) (some g), fun g => p' (some g) / p' none)`
of `M`. -/
theorem isEquilibrium_of_toMoneyExchangeMarket {M : LinearFisherMarket I G}
    (hnd : M.IsNonDegenerate) {x' : Option I → Option G → ℝ} {p' : Option G → ℝ}
    (heq : M.toMoneyExchangeMarket.IsCompetitiveEquilibrium x' p')
    (hp_money : 0 < p' none) :
    M.IsEquilibrium (fun i g => x' (some i) (some g)) (fun g => p' (some g) / p' none) := by
  have hp_some_pos : ∀ g : G, 0 < p' (some g) := fun g => by
    obtain ⟨i, hig⟩ := hnd.good_desired g
    have hdem := (ExchangeMarket.mem_demandSet M.toMoneyExchangeMarket.toExchangeMarket).1
      (heq.2.1 (some i))
    rw [LinearExchangeMarket.toExchangeMarket_utility] at hdem
    exact price_pos_of_mem_demandSet_linearUtility heq.1 hdem (by simpa using hig)
  have hp'_pos : ∀ g : Option G, 0 < p' g := Option.rec hp_money hp_some_pos
  obtain ⟨hx_nn, hclear, hbud, hbpb⟩ :=
    (LinearExchangeMarket.isCompetitiveEquilibrium_iff_bangPerBuck _ hp'_pos
      (toMoneyExchangeMarket_nonsatiated hnd.buyer_nonsatiated)).1 heq
  have hx_none_goods : ∀ g : G, x' none (some g) = 0 := fun g => by
    by_contra hne
    have hle := hbpb none (some g) (lt_of_le_of_ne (hx_nn none (some g)) (Ne.symm hne)) none
    simp only [toMoneyExchangeMarket_utility_none_none, toMoneyExchangeMarket_utility_none_some,
      zero_div] at hle
    exact not_lt_of_ge hle (div_pos one_pos hp_money)
  have hx_some_money : ∀ i : I, x' (some i) none = 0 := fun i => by
    by_contra hne
    obtain ⟨g, hig⟩ := hnd.buyer_nonsatiated i
    have hle := hbpb (some i) none (lt_of_le_of_ne (hx_nn (some i) none) (Ne.symm hne)) (some g)
    simp only [toMoneyExchangeMarket_utility_some_none, toMoneyExchangeMarket_utility_some_some,
      zero_div] at hle
    exact not_lt_of_ge hle (div_pos hig (hp_some_pos g))
  rw [M.isEquilibrium_iff_bangPerBuck hnd.buyer_nonsatiated hnd.good_desired]
  refine ⟨fun g => div_pos (hp_some_pos g) hp_money, fun i g => hx_nn (some i) (some g),
    fun g => ?_, fun i => ?_, fun i g hpos g' => ?_⟩
  · simpa [M.toMoneyExchangeMarket_totalSupply_some, Fintype.sum_option, hx_none_goods g] using
      hclear (some g)
  · have hbi := hbud (some i)
    rw [M.toMoneyExchangeMarket_income_some, expenditure_eq_sum, Fintype.sum_option,
      hx_some_money i, mul_zero, zero_add] at hbi
    rw [expenditure_eq_sum]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [hbi, mul_div_cancel_left₀ _ hp_money.ne']
  · have hle := hbpb (some i) (some g) hpos (some g')
    simp only [toMoneyExchangeMarket_utility_some_some] at hle
    simp only [LinearFisherMarket.bangPerBuck_eq, div_div_eq_mul_div, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right hle hp_money.le

/-- **Equilibrium correspondence for the Section 5.11 money-good reduction** ([Vazirani2007],
Section 5.11, p. 122): in a non-degenerate linear Fisher market `M`, `(x, p)` is a Fisher
equilibrium if and only if `(M.toMoneyAllocation x, toMoneyPrice p)` is a competitive equilibrium
of `M.toMoneyExchangeMarket`. -/
theorem isEquilibrium_iff_toMoneyExchangeMarket {M : LinearFisherMarket I G}
    (hnd : M.IsNonDegenerate) {x : I → G → ℝ} {p : G → ℝ} :
    M.IsEquilibrium x p ↔
      M.toMoneyExchangeMarket.IsCompetitiveEquilibrium
        (M.toMoneyAllocation x) (toMoneyPrice p) := by
  refine ⟨fun heq => ?_, fun heq => by
    simpa [toMoneyAllocation, toMoneyPrice] using
      isEquilibrium_of_toMoneyExchangeMarket hnd heq zero_lt_one⟩
  obtain ⟨hp_pos, hx_nn, hclear, hbud, hbpb⟩ :=
    (M.isEquilibrium_iff_bangPerBuck hnd.buyer_nonsatiated hnd.good_desired).1 heq
  have hp'_pos : ∀ g : Option G, 0 < toMoneyPrice p g := Option.rec zero_lt_one hp_pos
  have hval : expenditure p M.supply = M.toFisherMarket.totalBudget := by
    simpa only [LinearFisherMarket.toFisherMarket_supply] using
      heq.expenditure_supply_eq_totalBudget fun i => by
        rw [LinearFisherMarket.toFisherMarket_utility]
        exact (isLocallyNonsatiated_linearUtility_iff (M.utility i)).2 (hnd.buyer_nonsatiated i)
  rw [LinearExchangeMarket.isCompetitiveEquilibrium_iff_bangPerBuck _ hp'_pos
    (toMoneyExchangeMarket_nonsatiated hnd.buyer_nonsatiated)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (_ | i) (_ | g)
    exacts [M.toFisherMarket.totalBudget_nonneg, le_rfl, le_rfl, hx_nn i g]
  · rintro (_ | g)
    · simp [M.toMoneyExchangeMarket_totalSupply_none, Fintype.sum_option, toMoneyAllocation]
    · simpa [M.toMoneyExchangeMarket_totalSupply_some, Fintype.sum_option, toMoneyAllocation] using
        hclear g
  · rintro (_ | i)
    · rw [M.toMoneyExchangeMarket_income_none, expenditure_eq_sum, Fintype.sum_option]
      simp [toMoneyAllocation, toMoneyPrice, hval]
    · rw [M.toMoneyExchangeMarket_income_some, expenditure_eq_sum, Fintype.sum_option]
      have hb := hbud i; rw [expenditure_eq_sum] at hb
      simpa [toMoneyAllocation, toMoneyPrice] using hb
  · rintro (_ | i) (_ | g) hpos
    · rintro (_ | g') <;> simp [toMoneyExchangeMarket, toMoneyPrice]
    · simp [toMoneyAllocation] at hpos
    · simp [toMoneyAllocation] at hpos
    · rintro (_ | g')
      · simp only [toMoneyExchangeMarket_utility_some_none, toMoneyPrice_none, zero_div,
          toMoneyExchangeMarket_utility_some_some, toMoneyPrice_some]
        exact div_nonneg (M.utility_nonneg i g) (hp_pos g).le
      · simpa only [toMoneyExchangeMarket_utility_some_some, toMoneyPrice_some,
          ← LinearFisherMarket.bangPerBuck_eq] using hbpb i g hpos g'

end MoneyReduction

end LinearFisherMarket

/-! ### Section 5.12: Garg–Kapoor `(1 + ε)`-auction algorithm for linear Arrow–Debreu markets -/

namespace LinearExchangeMarket

section ApproxEquilibrium

variable {I G : Type*} [Fintype G]

/-- Maximum bang-per-buck `max_g (E.utility i g / p g)` of trader `i` at prices `p` (`0` when `G`
is empty). -/
noncomputable def maxBangPerBuck (E : LinearExchangeMarket I G) (p : G → ℝ) (i : I) : ℝ :=
  if hG : (Finset.univ : Finset G).Nonempty then
    Finset.univ.sup' hG fun g => E.utility i g / p g
  else 0

theorem div_price_le_maxBangPerBuck (E : LinearExchangeMarket I G) (p : G → ℝ) (i : I) (g : G) :
    E.utility i g / p g ≤ E.maxBangPerBuck p i := by
  have hG : (Finset.univ : Finset G).Nonempty := ⟨g, Finset.mem_univ g⟩
  simpa only [maxBangPerBuck, hG, ↓reduceDIte] using
    Finset.le_sup' (fun g' => E.utility i g' / p g') (Finset.mem_univ g)

theorem maxBangPerBuck_nonneg (E : LinearExchangeMarket I G) {p : G → ℝ} (hp : ∀ g, 0 < p g)
    (i : I) : 0 ≤ E.maxBangPerBuck p i := by
  by_cases hG : (Finset.univ : Finset G).Nonempty
  · obtain ⟨g, _⟩ := hG
    exact (div_nonneg (E.utility_nonneg i g) (hp g).le).trans (E.div_price_le_maxBangPerBuck p i g)
  · simp [maxBangPerBuck, hG]

theorem exists_eq_maxBangPerBuck [Nonempty G] (E : LinearExchangeMarket I G) (p : G → ℝ) (i : I) :
    ∃ g : G, E.utility i g / p g = E.maxBangPerBuck p i := by
  have hG : (Finset.univ : Finset G).Nonempty := Finset.univ_nonempty
  obtain ⟨g, _, hg⟩ := Finset.exists_mem_eq_sup' hG (fun g' => E.utility i g' / p g')
  exact ⟨g, by simpa only [maxBangPerBuck, hG, ↓reduceDIte] using hg.symm⟩

theorem maxBangPerBuck_le [Nonempty G] (E : LinearExchangeMarket I G) (p : G → ℝ) (i : I) {c : ℝ}
    (hc : ∀ g, E.utility i g / p g ≤ c) : E.maxBangPerBuck p i ≤ c := by
  have hG : (Finset.univ : Finset G).Nonempty := Finset.univ_nonempty
  simpa only [maxBangPerBuck, hG, ↓reduceDIte] using
    Finset.sup'_le hG (fun g => E.utility i g / p g) fun g _ => hc g

/-- Optimal bundle utility `income p i * max_g (u_{i g} / p_g)` achievable by trader `i` within her
budget at prices `p`. -/
noncomputable def optUtility (E : LinearExchangeMarket I G) (p : G → ℝ) (i : I) : ℝ :=
  E.toExchangeMarket.income p i * E.maxBangPerBuck p i

theorem optUtility_eq (E : LinearExchangeMarket I G) (p : G → ℝ) (i : I) :
    E.optUtility p i = E.toExchangeMarket.income p i * E.maxBangPerBuck p i := by rfl

theorem linearUtility_le_optUtility (E : LinearExchangeMarket I G) {p : G → ℝ} (hp : ∀ g, 0 < p g)
    {i : I} {b : G → ℝ}
    (hb : IsBudgetFeasible p (E.toExchangeMarket.income p i) b) :
    linearUtility (E.utility i) b ≤ E.optUtility p i := by
  have h1 : linearUtility (E.utility i) b ≤ expenditure p b * E.maxBangPerBuck p i := by
    rw [linearUtility_eq_sum, expenditure_eq_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun g _ => ?_
    have hle := (div_le_iff₀ (hp g)).1 (E.div_price_le_maxBangPerBuck p i g)
    nlinarith [hb.1 g]
  exact h1.trans (mul_le_mul_of_nonneg_right hb.2 (E.maxBangPerBuck_nonneg hp i))

theorem exists_isBudgetFeasible_eq_optUtility [Nonempty G]
    (E : LinearExchangeMarket I G) {p : G → ℝ} (hp : ∀ g, 0 < p g) (i : I) :
    ∃ b : G → ℝ, IsBudgetFeasible p (E.toExchangeMarket.income p i) b ∧
      linearUtility (E.utility i) b = E.optUtility p i := by
  classical
  obtain ⟨g₀, hg₀⟩ := E.exists_eq_maxBangPerBuck p i
  have hinc := E.toExchangeMarket.income_nonneg (fun g => (hp g).le) i
  refine ⟨fun g => if g = g₀ then E.toExchangeMarket.income p i / p g₀ else 0,
    ⟨fun g => by dsimp only; split_ifs; exacts [div_nonneg hinc (hp g₀).le, le_rfl],
      by simp [expenditure_eq_sum, mul_div_cancel₀ _ (hp g₀).ne']⟩, ?_⟩
  simp only [linearUtility_eq_sum, optUtility, ← hg₀, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

/-- **Approximate market equilibrium** of [Vazirani2007], Section 5.12, p. 122: strictly positive
prices `p` and a nonnegative market-clearing allocation `x` (`∑ i, x i g = totalSupply g`) such
that every agent obtains utility at least `(1 - ε)^2` times the utility of her optimal bundle at
prices `p`. -/
@[expose] def IsApproxEquilibrium [Fintype I] (E : LinearExchangeMarket I G) (ε : ℝ)
    (x : I → G → ℝ) (p : G → ℝ) : Prop :=
  (∀ g, 0 < p g) ∧
    (∀ i g, 0 ≤ x i g) ∧
    (∀ g, ∑ i : I, x i g = E.toExchangeMarket.totalSupply g) ∧
    (∀ i, (1 - ε) ^ 2 * E.optUtility p i ≤ linearUtility (E.utility i) (x i))

end ApproxEquilibrium

/-! ### Auction state, invariants, and single-agent operations -/

/-- State of the Garg–Kapoor `(1 + ε)`-auction algorithm ([Vazirani2007], Section 5.12, pp.
122–123): current base prices `price`, quantities `low` held at `price g`, quantities `high` held
at `(1 + ε) * price g`, and per-good price-raise counts `priceSteps`. -/
structure AuctionState (I G : Type*) where
  /-- Current base price `p_g` of good `g`. -/
  price : G → ℝ
  /-- Quantity of good `g` held by agent `i` at base price `p_g`. -/
  low : I → G → ℝ
  /-- Quantity of good `g` held by agent `i` at elevated price `(1 + ε) p_g`. -/
  high : I → G → ℝ
  /-- Number of `(1 + ε)` price raises executed on good `g` so far. -/
  priceSteps : G → ℕ

namespace AuctionState

variable {I G : Type*} [Fintype I] [Fintype G]

/-- Initial auction state: unit prices `1`, zero allocations, zero price raises
([Vazirani2007], Section 5.12, p. 122). -/
def init : AuctionState I G where
  price _ := 1
  low _ _ := 0
  high _ _ := 0
  priceSteps _ := 0

/-- Unsold fraction `1 - ∑ i, (low i g + high i g)` of unit-supply good `g`. -/
def unsold (s : AuctionState I G) (g : G) : ℝ :=
  1 - ∑ i : I, (s.low i g + s.high i g)

/-- Money spent by agent `i` on current holdings at their respective purchase tiers `p_g` and
`(1 + ε) p_g`. -/
def spent (ε : ℝ) (s : AuctionState I G) (i : I) : ℝ :=
  ∑ g : G, (s.low i g * s.price g + s.high i g * ((1 + ε) * s.price g))

/-- Surplus (unspent) money of agent `i` relative to endowment value at current prices. -/
def surplus (E : LinearExchangeMarket I G) (ε : ℝ) (s : AuctionState I G) (i : I) : ℝ :=
  E.toExchangeMarket.income s.price i - s.spent ε i

/-- Total surplus (unspent) money across all agents. -/
def totalSurplus (E : LinearExchangeMarket I G) (ε : ℝ) (s : AuctionState I G) : ℝ :=
  ∑ i : I, s.surplus E ε i

/-- Total number of price-raising iterations executed across all goods. -/
def totalPriceSteps (s : AuctionState I G) : ℕ :=
  ∑ g : G, s.priceSteps g

/-- Clearing allocation obtained at termination by giving any remaining unsold goods to an
arbitrary designated agent `i₀` ([Vazirani2007], Section 5.12, p. 123). -/
def finalAllocation [DecidableEq I] (s : AuctionState I G) (i₀ : I) (i : I) (g : G) : ℝ :=
  s.low i g + s.high i g + if i = i₀ then s.unsold g else 0

/-- Exact conservation identity relating total agent surplus to unsold goods and `(1 + ε)`-tier
holdings in a unit-supply exchange market. -/
theorem totalSurplus_eq (E : LinearExchangeMarket I G)
    (hunit : ∀ g, E.toExchangeMarket.totalSupply g = 1) (ε : ℝ) (s : AuctionState I G) :
    s.totalSurplus E ε =
      (∑ g : G, s.unsold g * s.price g) - ε * ∑ g : G, (∑ i : I, s.high i g) * s.price g := by
  have hinc : ∑ i : I, E.toExchangeMarket.income s.price i = ∑ g : G, s.price g := by
    simp [E.toExchangeMarket.sum_income, expenditure_eq_sum, hunit]
  simp only [totalSurplus, surplus, Finset.sum_sub_distrib, hinc]
  sum_ring [AuctionState.spent, unsold]

end AuctionState

/-- Core invariant maintained at every step of the Garg–Kapoor auction algorithm ([Vazirani2007],
Section 5.12, pp. 122–124). -/
structure AuctionInv {I G : Type*} [Fintype I] [Fintype G]
    (E : LinearExchangeMarket I G) (ε : ℝ) (s : AuctionState I G) : Prop where
  /-- Every price equals `(1 + ε) ^ priceSteps g`. -/
  price_eq_pow : ∀ g, s.price g = (1 + ε) ^ s.priceSteps g
  /-- Base-tier holdings are nonnegative. -/
  low_nonneg : ∀ i g, 0 ≤ s.low i g
  /-- Elevated-tier holdings are nonnegative. -/
  high_nonneg : ∀ i g, 0 ≤ s.high i g
  /-- Unsold quantities are nonnegative (`∑ i, (low i g + high i g) ≤ 1`). -/
  unsold_nonneg : ∀ g, 0 ≤ s.unsold g
  /-- Every good whose price has risen above `1` is completely sold. -/
  unsold_eq_zero_of_one_lt : ∀ g, 1 < s.price g → s.unsold g = 0
  /-- Every agent's surplus money is nonnegative. -/
  surplus_nonneg : ∀ i, 0 ≤ s.surplus E ε i
  /-- At least one good stays at unit price `1` whenever `G` is nonempty. -/
  exists_price_eq_one : Nonempty G → ∃ g, s.price g = 1
  /-- Every base-tier holding is within a `(1 + ε)` factor of optimal bang-per-buck. -/
  low_bpb : ∀ i g, 0 < s.low i g →
    ∀ g', E.utility i g' / s.price g' ≤ (1 + ε) * (E.utility i g / s.price g)
  /-- Every elevated-tier holding achieves exact optimal bang-per-buck at current base prices. -/
  high_bpb : ∀ i g, 0 < s.high i g →
    ∀ g', E.utility i g' / s.price g' ≤ E.utility i g / s.price g

namespace AuctionInv

variable {I G : Type*} [Fintype I] [Fintype G] {E : LinearExchangeMarket I G} {ε : ℝ}
  {s : AuctionState I G}

theorem one_le_price (hinv : AuctionInv E ε s) (hε : 0 < ε) (g : G) : 1 ≤ s.price g := by
  rw [hinv.price_eq_pow g]
  exact one_le_pow₀ (by linarith)

theorem price_pos (hinv : AuctionInv E ε s) (hε : 0 < ε) (g : G) : 0 < s.price g :=
  lt_of_lt_of_le zero_lt_one (hinv.one_le_price hε g)

theorem totalSurplus_nonneg (hinv : AuctionInv E ε s) : 0 ≤ s.totalSurplus E ε :=
  Finset.sum_nonneg fun i _ => hinv.surplus_nonneg i

theorem totalSurplus_le_sum_price (hinv : AuctionInv E ε s)
    (hunit : ∀ g, E.toExchangeMarket.totalSupply g = 1) (hε : 0 < ε) :
    s.totalSurplus E ε ≤ ∑ g : G, s.price g := by
  rw [s.totalSurplus_eq E hunit ε]
  have h1 : ∑ g : G, s.unsold g * s.price g ≤ ∑ g : G, s.price g := by
    refine Finset.sum_le_sum fun g _ => ?_
    have hun_le : s.unsold g ≤ 1 := by
      rw [AuctionState.unsold]
      have hnn : 0 ≤ ∑ i : I, (s.low i g + s.high i g) :=
        Finset.sum_nonneg fun i _ => add_nonneg (hinv.low_nonneg i g) (hinv.high_nonneg i g)
      linarith
    nlinarith [hinv.price_pos hε g]
  have h2 : 0 ≤ ε * ∑ g : G, (∑ i : I, s.high i g) * s.price g :=
    mul_nonneg hε.le (Finset.sum_nonneg fun g _ =>
      mul_nonneg (Finset.sum_nonneg fun i _ => hinv.high_nonneg i g) (hinv.price_pos hε g).le)
  linarith

theorem totalSurplus_le_card_mul_pmax (hinv : AuctionInv E ε s)
    (hunit : ∀ g, E.toExchangeMarket.totalSupply g = 1) (hε : 0 < ε) {pmax : ℝ}
    (hpmax : ∀ g, s.price g ≤ pmax) :
    s.totalSurplus E ε ≤ (Fintype.card G : ℝ) * pmax := by
  calc s.totalSurplus E ε
      ≤ ∑ g : G, s.price g := hinv.totalSurplus_le_sum_price hunit hε
    _ ≤ ∑ _g : G, pmax := Finset.sum_le_sum fun g _ => hpmax g
    _ = (Fintype.card G : ℝ) * pmax := by simp

/-- **Lemma 5.24** ([Vazirani2007], Section 5.12, p. 123): if every good's price is bounded above
by `pmax`, then the total number of `(1 + ε)` price raises across all goods is at most
`n · ⌊log pmax / log (1 + ε)⌋`. -/
theorem totalPriceSteps_le (hinv : AuctionInv E ε s) (hε : 0 < ε) {pmax : ℝ}
    (hpmax : ∀ g, s.price g ≤ pmax) :
    s.totalPriceSteps ≤ Fintype.card G * Nat.floor (Real.log pmax / Real.log (1 + ε)) := by
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hstep : ∀ g : G, s.priceSteps g ≤ Nat.floor (Real.log pmax / Real.log (1 + ε)) := by
    intro g
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hlog_pos]
    have hpow : (1 + ε) ^ s.priceSteps g ≤ pmax := hinv.price_eq_pow g ▸ hpmax g
    have hpow_pos : 0 < (1 + ε) ^ s.priceSteps g := pow_pos (by linarith) _
    calc (s.priceSteps g : ℝ) * Real.log (1 + ε)
        = Real.log ((1 + ε) ^ s.priceSteps g) := (Real.log_pow (1 + ε) (s.priceSteps g)).symm
      _ ≤ Real.log pmax := Real.log_le_log hpow_pos hpow
  calc s.totalPriceSteps
      = ∑ g : G, s.priceSteps g := rfl
    _ ≤ ∑ _g : G, Nat.floor (Real.log pmax / Real.log (1 + ε)) :=
          Finset.sum_le_sum fun g _ => hstep g
    _ = Fintype.card G * Nat.floor (Real.log pmax / Real.log (1 + ε)) := by simp

/-- Elementary lower bound `ε / 2 ≤ log (1 + ε)` for `0 < ε ≤ 1`. -/
private theorem half_le_log_one_add {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ε / 2 ≤ Real.log (1 + ε) := by
  have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 + ε by linarith)
  have h2 : ε / 2 ≤ 1 - (1 + ε)⁻¹ := by
    have hpos : 0 < 1 + ε := by linarith
    rw [show (1 : ℝ) - (1 + ε)⁻¹ = ε / (1 + ε) by field_simp; ring, div_le_div_iff₀ two_pos hpos]
    nlinarith
  exact h2.trans h1

/-- Real upper bound `⌊x / log (1 + ε)⌋ ≤ (2 / ε) * max 0 x` for `0 < ε ≤ 1`. -/
private theorem floor_div_log_one_add_le {ε x : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (Nat.floor (x / Real.log (1 + ε)) : ℝ) ≤ (2 / ε) * max 0 x := by
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  calc (Nat.floor (x / Real.log (1 + ε)) : ℝ)
      ≤ max 0 x / Real.log (1 + ε) := by
        rcases le_or_gt 0 x with hx | hx
        · rw [max_eq_right hx]
          exact Nat.floor_le (div_nonneg hx hlog_pos.le)
        · rw [Nat.floor_eq_zero.2 (lt_of_lt_of_le (div_neg_of_neg_of_pos hx hlog_pos) zero_le_one),
            Nat.cast_zero]
          exact div_nonneg (le_max_left _ _) hlog_pos.le
    _ ≤ max 0 x / (ε / 2) :=
        div_le_div_of_nonneg_left (le_max_left _ _) (by positivity) (half_le_log_one_add hε hε1)
    _ = (2 / ε) * max 0 x := by ring

omit [Fintype I] in
/-- Trader income is monotone in prices since initial endowments are nonnegative. -/
private theorem income_mono (E : LinearExchangeMarket I G) {p₁ p₂ : G → ℝ}
    (hle : ∀ g, p₁ g ≤ p₂ g) (i : I) :
    E.toExchangeMarket.income p₁ i ≤ E.toExchangeMarket.income p₂ i := by
  rw [ExchangeMarket.income_eq, ExchangeMarket.income_eq, expenditure_eq_sum, expenditure_eq_sum]
  simp only [LinearExchangeMarket.toExchangeMarket_endowment]
  exact Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_right (hle g) (E.endowment_nonneg i g)

/-- Elementary `(2 n / ε) log pmax` real bound from Lemma 5.24 when `0 < ε ≤ 1`. -/
theorem totalPriceSteps_le_real (hinv : AuctionInv E ε s) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {pmax : ℝ} (hpmax1 : 1 ≤ pmax) (hpmax : ∀ g, s.price g ≤ pmax) :
    (s.totalPriceSteps : ℝ) ≤ (2 * (Fintype.card G : ℝ) / ε) * Real.log pmax := by
  have hfl := floor_div_log_one_add_le (x := Real.log pmax) hε hε1
  rw [max_eq_right (Real.log_nonneg hpmax1)] at hfl
  have hstep := hinv.totalPriceSteps_le hε hpmax
  have heq : (2 * (Fintype.card G : ℝ) / ε) * Real.log pmax =
      (Fintype.card G : ℝ) * ((2 / ε) * Real.log pmax) := by ring
  rw [heq]
  cast_nlinarith [hstep, hfl]

/-- Pre-redistribution holdings `low + high` deliver utility at least
`(spent i / (1 + ε)) * maxBangPerBuck`. -/
theorem linearUtility_holdings_ge (hinv : AuctionInv E ε s) (hε : 0 < ε) (i : I) :
    (s.spent ε i / (1 + ε)) * E.maxBangPerBuck s.price i ≤
      linearUtility (E.utility i) (fun g => s.low i g + s.high i g) := by
  have h1ε : 0 < 1 + ε := by linarith
  rw [AuctionState.spent, Finset.sum_div, Finset.sum_mul, linearUtility_eq_sum]
  refine Finset.sum_le_sum fun g _ => ?_
  have : Nonempty G := ⟨g⟩
  have hpg : 0 < s.price g := hinv.price_pos hε g
  have hlow : s.low i g * s.price g / (1 + ε) * E.maxBangPerBuck s.price i ≤
      E.utility i g * s.low i g := by
    rcases (hinv.low_nonneg i g).eq_or_lt with h0 | hpos
    · simp [← h0]
    · calc s.low i g * s.price g / (1 + ε) * E.maxBangPerBuck s.price i
          ≤ s.low i g * s.price g / (1 + ε) * ((1 + ε) * (E.utility i g / s.price g)) := by
              gcongr; exact E.maxBangPerBuck_le s.price i (hinv.low_bpb i g hpos)
        _ = E.utility i g * s.low i g := by field_simp [h1ε.ne', hpg.ne']
  have hhigh : s.high i g * ((1 + ε) * s.price g) / (1 + ε) * E.maxBangPerBuck s.price i ≤
      E.utility i g * s.high i g := by
    rcases (hinv.high_nonneg i g).eq_or_lt with h0 | hpos
    · simp [← h0]
    · calc s.high i g * ((1 + ε) * s.price g) / (1 + ε) * E.maxBangPerBuck s.price i
          ≤ s.high i g * ((1 + ε) * s.price g) / (1 + ε) * (E.utility i g / s.price g) := by
              gcongr; exact E.maxBangPerBuck_le s.price i (hinv.high_bpb i g hpos)
        _ = E.utility i g * s.high i g := by field_simp [h1ε.ne', hpg.ne']
  linarith [show (s.low i g * s.price g + s.high i g * ((1 + ε) * s.price g)) / (1 + ε) *
      E.maxBangPerBuck s.price i =
      s.low i g * s.price g / (1 + ε) * E.maxBangPerBuck s.price i +
      s.high i g * ((1 + ε) * s.price g) / (1 + ε) * E.maxBangPerBuck s.price i by ring,
    mul_add (E.utility i g) (s.low i g) (s.high i g)]

/-- Pre-redistribution holdings `low + high` already deliver at least `(1 - ε)^2` of optimal
utility for agent `i` once `totalSurplus ≤ ε * ∑ g, E.endowment i g`. -/
private theorem optUtility_le_linearUtility_holdings (hinv : AuctionInv E ε s)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (i : I)
    (hstop : s.totalSurplus E ε ≤ ε * ∑ g : G, E.endowment i g) :
    (1 - ε) ^ 2 * E.optUtility s.price i ≤
      linearUtility (E.utility i) (fun g => s.low i g + s.high i g) := by
  have h1ε : 0 < 1 + ε := by linarith
  have hinc_ge : ∑ g : G, E.endowment i g ≤ E.toExchangeMarket.income s.price i := by
    simpa [ExchangeMarket.income_eq, expenditure_eq_sum] using
      income_mono E (hinv.one_le_price hε) i
  have hsur_le : s.surplus E ε i ≤ ε * E.toExchangeMarket.income s.price i :=
    (Finset.single_le_sum (fun j _ => hinv.surplus_nonneg j) (Finset.mem_univ i)).trans
      (hstop.trans (mul_le_mul_of_nonneg_left hinc_ge hε.le))
  have hsp_ge : (1 - ε) * E.toExchangeMarket.income s.price i ≤ s.spent ε i := by
    have : s.surplus E ε i = E.toExchangeMarket.income s.price i - s.spent ε i := rfl
    linarith
  have hratio : (1 - ε) ^ 2 ≤ (1 - ε) / (1 + ε) := by
    rw [le_div_iff₀ h1ε]
    nlinarith [mul_nonneg (sub_nonneg.2 hε1) (sq_nonneg ε)]
  have hα_nn := E.maxBangPerBuck_nonneg (hinv.price_pos hε) i
  have hinc_nn := E.toExchangeMarket.income_nonneg (fun g => (hinv.price_pos hε g).le) i
  have h1 : (1 - ε) ^ 2 * E.optUtility s.price i ≤
      (s.spent ε i / (1 + ε)) * E.maxBangPerBuck s.price i := by
    calc (1 - ε) ^ 2 * E.optUtility s.price i
        ≤ ((1 - ε) / (1 + ε)) * E.optUtility s.price i := by
            gcongr
            exact mul_nonneg hinc_nn hα_nn
      _ = ((1 - ε) * E.toExchangeMarket.income s.price i / (1 + ε)) *
            E.maxBangPerBuck s.price i := by
            rw [optUtility]
            ring
      _ ≤ (s.spent ε i / (1 + ε)) * E.maxBangPerBuck s.price i := by gcongr
  exact h1.trans (hinv.linearUtility_holdings_ge hε i)

/-- **Lemma 5.25** ([Vazirani2007], Section 5.12, p. 124): once `totalSurplus ≤ ε * amin` (where
every agent's total endowment satisfies `amin ≤ ∑ g, E.endowment i g`), assigning any remaining
unsold goods to `i₀` produces an exact market-clearing `(1 - ε)^2`-approximate equilibrium
(`E.IsApproxEquilibrium ε (s.finalAllocation i₀) s.price`). -/
theorem isApproxEquilibrium_finalAllocation [DecidableEq I] (hinv : AuctionInv E ε s)
    (hunit : ∀ g, E.toExchangeMarket.totalSupply g = 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1) {amin : ℝ}
    (hamin : ∀ i, amin ≤ ∑ g : G, E.endowment i g)
    (hstop : s.totalSurplus E ε ≤ ε * amin) (i₀ : I) :
    E.IsApproxEquilibrium ε (s.finalAllocation i₀) s.price := by
  refine ⟨hinv.price_pos hε, fun i g => ?_, fun g => ?_, fun i => ?_⟩
  · exact add_nonneg (add_nonneg (hinv.low_nonneg i g) (hinv.high_nonneg i g))
      (by split_ifs; exacts [hinv.unsold_nonneg g, le_rfl])
  · rw [hunit g]
    simp only [AuctionState.finalAllocation, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, AuctionState.unsold]
    ring
  · have h2 : linearUtility (E.utility i) (fun g => s.low i g + s.high i g) ≤
        linearUtility (E.utility i) (s.finalAllocation i₀ i) := by
      rw [linearUtility_eq_sum, linearUtility_eq_sum]
      exact Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
        (by simp only [AuctionState.finalAllocation]; split_ifs <;> linarith [hinv.unsold_nonneg g])
        (E.utility_nonneg i g)
    exact (hinv.optUtility_le_linearUtility_holdings hε hε1 i
      (hstop.trans (mul_le_mul_of_nonneg_left (hamin i) hε.le))).trans h2

/-- Pre-redistribution holdings `low + high` are budget-feasible at current prices `s.price`. -/
theorem isBudgetFeasible_holdings (hinv : AuctionInv E ε s) (hε : 0 < ε) (i : I) :
    IsBudgetFeasible s.price (E.toExchangeMarket.income s.price i)
      (fun g => s.low i g + s.high i g) := by
  refine ⟨fun g => add_nonneg (hinv.low_nonneg i g) (hinv.high_nonneg i g), ?_⟩
  have hle : expenditure s.price (fun g => s.low i g + s.high i g) ≤ s.spent ε i := by
    rw [expenditure_eq_sum, AuctionState.spent]
    exact Finset.sum_le_sum fun g _ => by
      nlinarith [mul_nonneg (mul_nonneg hε.le (hinv.high_nonneg i g)) (hinv.price_pos hε g).le]
  linarith [hinv.surplus_nonneg i, show s.surplus E ε i =
    E.toExchangeMarket.income s.price i - s.spent ε i from rfl]

/-- Whenever every good with price `> 1` is fully sold and some good `g` has `∑ i, high i g = 1`
(hence `unsold g = 0`), there exists another good `g₀ ≠ g` with `s.price g₀ = 1` (so not all
goods can rise above `1`). -/
theorem exists_ne_price_eq_one_of_sum_high_eq_one (hinv : AuctionInv E ε s)
    (hunit : ∀ g, E.toExchangeMarket.totalSupply g = 1) (hε : 0 < ε) {g : G}
    (hun0 : s.unsold g = 0) (hhigh : ∑ i : I, s.high i g = 1) :
    ∃ g₀ : G, g₀ ≠ g ∧ s.price g₀ = 1 := by
  have htot := hinv.totalSurplus_nonneg
  rw [s.totalSurplus_eq E hunit ε] at htot
  have hterm : 0 < (∑ i : I, s.high i g) * s.price g := by
    rw [hhigh, one_mul]; exact hinv.price_pos hε g
  have hpos_high : 0 < ε * ∑ g' : G, (∑ i : I, s.high i g') * s.price g' :=
    mul_pos hε (lt_of_lt_of_le hterm (Finset.single_le_sum (fun g' _ => mul_nonneg
      (Finset.sum_nonneg fun i _ => hinv.high_nonneg i g') (hinv.price_pos hε g').le)
      (Finset.mem_univ g)))
  obtain ⟨g₀, _, hg₀_pos⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
    (g := fun g' => s.unsold g' * s.price g') (by rw [Finset.sum_const_zero]; linarith)
  have hun_pos : 0 < s.unsold g₀ := pos_of_mul_pos_left hg₀_pos (hinv.price_pos hε g₀).le
  refine ⟨g₀, fun h => by linarith [h ▸ hun0], le_antisymm (le_of_not_gt fun hlt => ?_)
    (hinv.one_le_price hε g₀)⟩
  linarith [hinv.unsold_eq_zero_of_one_lt g₀ hlt]

/-- Initial auction state satisfies `AuctionInv`. -/
theorem init_inv (E : LinearExchangeMarket I G) : AuctionInv E ε AuctionState.init where
  price_eq_pow _ := by simp [AuctionState.init]
  low_nonneg _ _ := le_rfl
  high_nonneg _ _ := le_rfl
  unsold_nonneg _ := by simp [AuctionState.unsold, AuctionState.init]
  unsold_eq_zero_of_one_lt _ h := by simp [AuctionState.init] at h
  surplus_nonneg i := by
    simp only [AuctionState.surplus, AuctionState.spent, AuctionState.init, zero_mul, add_zero,
      Finset.sum_const_zero, sub_zero]
    exact E.toExchangeMarket.income_nonneg (fun _ => zero_le_one) i
  exists_price_eq_one hG := by
    obtain ⟨g⟩ := hG
    exact ⟨g, rfl⟩
  low_bpb _ _ h := by simp [AuctionState.init] at h
  high_bpb _ _ h := by simp [AuctionState.init] at h

end AuctionInv

/-! ### Elementary transitions: buy unsold, upgrade own holding, outbid, raise price -/

section Transitions

variable {I G : Type*} [Fintype I] [Fintype G]

/-- Deterministic choice of an optimal bang-per-buck good for agent `i` at prices `p`. -/
private noncomputable def bestGood [Nonempty G] (E : LinearExchangeMarket I G) (p : G → ℝ)
    (i : I) : G :=
  Classical.choose (E.exists_eq_maxBangPerBuck p i)

omit [Fintype I] in
private theorem bestGood_bpb [Nonempty G] (E : LinearExchangeMarket I G) (p : G → ℝ)
    (i : I) (g' : G) :
    E.utility i g' / p g' ≤ E.utility i (bestGood E p i) / p (bestGood E p i) := by
  have h : E.utility i (bestGood E p i) / p (bestGood E p i) = E.maxBangPerBuck p i :=
    Classical.choose_spec (E.exists_eq_maxBangPerBuck p i)
  rw [h]
  exact E.div_price_le_maxBangPerBuck p i g'

variable [DecidableEq I] [DecidableEq G]

/-- Pointwise update of `low` and `high` holdings of a single good `g`, keeping prices and
price-step counts fixed. -/
private def updateAlloc (s : AuctionState I G) (g : G) (dLow dHigh : I → ℝ) :
    AuctionState I G :=
  { s with
    low := fun i' g' => s.low i' g' + if g' = g then dLow i' else 0
    high := fun i' g' => s.high i' g' + if g' = g then dHigh i' else 0 }

omit [Fintype G] [DecidableEq I] in
private theorem updateAlloc_unsold (s : AuctionState I G) (g : G) (dLow dHigh : I → ℝ) (g' : G) :
    (updateAlloc s g dLow dHigh).unsold g' =
      s.unsold g' - if g' = g then ∑ i' : I, (dLow i' + dHigh i') else 0 := by
  by_cases hg : g' = g
  · subst hg
    sum_ring [updateAlloc, AuctionState.unsold, ↓reduceIte]
  · simp [updateAlloc, AuctionState.unsold, hg]

omit [Fintype I] [DecidableEq I] in
private theorem updateAlloc_surplus (E : LinearExchangeMarket I G) (ε : ℝ)
    (s : AuctionState I G) (g : G) (dLow dHigh : I → ℝ) (j : I) :
    (updateAlloc s g dLow dHigh).surplus E ε j =
      s.surplus E ε j - (dLow j + (1 + ε) * dHigh j) * s.price g := by
  have hsp : (updateAlloc s g dLow dHigh).spent ε j =
      s.spent ε j + (dLow j + (1 + ε) * dHigh j) * s.price g := by
    simp only [updateAlloc, AuctionState.spent]
    have hterm : ∀ g' : G,
        (s.low j g' + if g' = g then dLow j else 0) * s.price g' +
          (s.high j g' + if g' = g then dHigh j else 0) * ((1 + ε) * s.price g') =
        (s.low j g' * s.price g' + s.high j g' * ((1 + ε) * s.price g')) +
          if g' = g then (dLow j + (1 + ε) * dHigh j) * s.price g else 0 := fun g' => by
      by_cases hg : g' = g
      · subst hg; simp only [↓reduceIte]; ring
      · simp [hg]
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [AuctionState.surplus, AuctionState.surplus, hsp]
  dsimp only [updateAlloc]
  ring

omit [DecidableEq I] in
private theorem updateAlloc_totalSurplus (E : LinearExchangeMarket I G) (ε : ℝ)
    (s : AuctionState I G) (g : G) (dLow dHigh : I → ℝ) :
    (updateAlloc s g dLow dHigh).totalSurplus E ε =
      s.totalSurplus E ε - (∑ j : I, (dLow j + (1 + ε) * dHigh j)) * s.price g := by
  simp only [AuctionState.totalSurplus, updateAlloc_surplus, Finset.sum_sub_distrib, Finset.sum_mul]

omit [DecidableEq I] in
private theorem updateAlloc_inv {E : LinearExchangeMarket I G} {ε : ℝ} {s : AuctionState I G}
    (hinv : AuctionInv E ε s) {g : G} {dLow dHigh : I → ℝ}
    (hlow_nn : ∀ j, 0 ≤ s.low j g + dLow j)
    (hhigh_nn : ∀ j, 0 ≤ s.high j g + dHigh j)
    (hun_nn : 0 ≤ ∑ j : I, (dLow j + dHigh j))
    (hun_le : ∑ j : I, (dLow j + dHigh j) ≤ s.unsold g)
    (hsur_nn : ∀ j, (dLow j + (1 + ε) * dHigh j) * s.price g ≤ s.surplus E ε j)
    (hlow_bpb : ∀ j, 0 < dLow j →
      ∀ g', E.utility j g' / s.price g' ≤ (1 + ε) * (E.utility j g / s.price g))
    (hhigh_bpb : ∀ j, 0 < dHigh j →
      ∀ g', E.utility j g' / s.price g' ≤ E.utility j g / s.price g) :
    AuctionInv E ε (updateAlloc s g dLow dHigh) := by
  have hbpb {P : I → G → Prop} {f : I → G → ℝ} {df : I → ℝ}
      (hf_nn : ∀ j g', 0 ≤ f j g') (hf_P : ∀ j g', 0 < f j g' → P j g')
      (hdf_P : ∀ j, 0 < df j → P j g) :
      ∀ j g', 0 < f j g' + (if g' = g then df j else 0) → P j g' := fun j g' hpos => by
    split_ifs at hpos with hg
    · subst hg
      rcases (hf_nn j g').eq_or_lt with h0 | hlt
      · exact hdf_P j (by linarith)
      · exact hf_P j g' hlt
    · exact hf_P j g' (by linarith)
  exact
    { price_eq_pow := hinv.price_eq_pow
      low_nonneg := fun j g' => by
        simp only [updateAlloc]; split_ifs with hg
        · exact hg ▸ hlow_nn j
        · simp [hinv.low_nonneg j g']
      high_nonneg := fun j g' => by
        simp only [updateAlloc]; split_ifs with hg
        · exact hg ▸ hhigh_nn j
        · simp [hinv.high_nonneg j g']
      unsold_nonneg := fun g' => by
        rw [updateAlloc_unsold]; split_ifs with hg
        · linarith [hg ▸ hun_le]
        · linarith [hinv.unsold_nonneg g']
      unsold_eq_zero_of_one_lt := fun g' hlt => by
        rw [updateAlloc_unsold]
        have h0 := hinv.unsold_eq_zero_of_one_lt g' hlt
        split_ifs with hg
        · subst hg; linarith
        · linarith
      surplus_nonneg := fun j => by rw [updateAlloc_surplus]; linarith [hsur_nn j]
      exists_price_eq_one := hinv.exists_price_eq_one
      low_bpb := hbpb hinv.low_nonneg hinv.low_bpb hlow_bpb
      high_bpb := hbpb hinv.high_nonneg hinv.high_bpb hhigh_bpb }

/-- Bounds and exhaustion dichotomy for a capacity-limited purchase `min cap (sur / cost)`. -/
private theorem min_div_bounds {cap sur cost : ℝ} (hcap : 0 ≤ cap) (hsur : 0 ≤ sur)
    (hcost : 0 < cost) :
    let q := min cap (sur / cost)
    0 ≤ q ∧ q ≤ cap ∧ q * cost ≤ sur ∧ (sur - q * cost = 0 ∨ cap - q = 0) := by
  refine ⟨le_min hcap (div_nonneg hsur hcost.le), min_le_left _ _,
    (le_div_iff₀ hcost).1 (min_le_right _ _), ?_⟩
  rcases min_choice cap (sur / cost) with h | h
  · exact Or.inr (by rw [h, sub_self])
  · exact Or.inl (by rw [h, div_mul_cancel₀ _ hcost.ne', sub_self])

/-- Stage 1 of agent `i`'s turn on optimal good `g`: buy as much of `s.unsold g` as possible at
base price `s.price g`. -/
private noncomputable def buyUnsold (E : LinearExchangeMarket I G) (ε : ℝ)
    (i : I) (g : G) (s : AuctionState I G) : AuctionState I G :=
  let q := min (s.unsold g) (s.surplus E ε i / s.price g)
  updateAlloc s g (fun j => if j = i then q else 0) (fun _ => 0)

private theorem buyUnsold_spec {E : LinearExchangeMarket I G} {ε : ℝ} {i : I} {g : G}
    {s : AuctionState I G} (hinv : AuctionInv E ε s) (hε : 0 < ε)
    (hopt : ∀ g', E.utility i g' / s.price g' ≤ E.utility i g / s.price g) :
    let s' := buyUnsold E ε i g s
    AuctionInv E ε s' ∧
    s'.price = s.price ∧
    s'.priceSteps = s.priceSteps ∧
    s'.surplus E ε i ≤ s.surplus E ε i ∧
    (∀ j, j ≠ i → s'.surplus E ε j = s.surplus E ε j) ∧
    (s.totalSurplus E ε - s'.totalSurplus E ε = s.surplus E ε i - s'.surplus E ε i) ∧
    (s'.surplus E ε i = 0 ∨ s'.unsold g = 0) := by
  intro s'
  have hpg : 0 < s.price g := hinv.price_pos hε g
  set q := min (s.unsold g) (s.surplus E ε i / s.price g)
  obtain ⟨hq_nn, hq_un, hq_sur, hq_done⟩ :=
    min_div_bounds (hinv.unsold_nonneg g) (hinv.surplus_nonneg i) hpg
  have hinv' : AuctionInv E ε s' := updateAlloc_inv hinv
    (fun j => by split_ifs <;> linarith [hinv.low_nonneg j g])
    (fun j => by simpa using hinv.high_nonneg j g)
    (by simp [hq_nn]) (by simp [hq_un])
    (fun j => by
      split_ifs with hj
      · subst hj; simpa using hq_sur
      · simpa using hinv.surplus_nonneg j)
    (fun j hj g' => by
      split_ifs at hj with h
      · subst h; nlinarith [hopt g', div_nonneg (E.utility_nonneg j g) hpg.le]
      · linarith)
    (fun _ h => by linarith)
  refine ⟨hinv', rfl, rfl, ?_, fun j hj => ?_, ?_, ?_⟩
  · simp only [s', buyUnsold, updateAlloc_surplus, ↓reduceIte, mul_zero, add_zero]; nlinarith
  · simp [s', buyUnsold, updateAlloc_surplus, hj]
  · simp [s', buyUnsold, updateAlloc_totalSurplus, updateAlloc_surplus]
  · simpa [s', buyUnsold, updateAlloc_surplus, updateAlloc_unsold] using hq_done

/-- Stage 2 of agent `i`'s turn on optimal good `g`: upgrade agent `i`'s own `low i g` holdings
from base price `p_g` to `(1 + ε) p_g` at net cost `ε · p_g` per unit. -/
private noncomputable def upgradeOwn (E : LinearExchangeMarket I G) (ε : ℝ)
    (i : I) (g : G) (s : AuctionState I G) : AuctionState I G :=
  let q := min (s.low i g) (s.surplus E ε i / (ε * s.price g))
  updateAlloc s g (fun j => if j = i then -q else 0) (fun j => if j = i then q else 0)

private theorem upgradeOwn_spec {E : LinearExchangeMarket I G} {ε : ℝ} {i : I} {g : G}
    {s : AuctionState I G} (hinv : AuctionInv E ε s) (hε : 0 < ε)
    (hopt : ∀ g', E.utility i g' / s.price g' ≤ E.utility i g / s.price g) :
    let s' := upgradeOwn E ε i g s
    AuctionInv E ε s' ∧
    s'.price = s.price ∧
    s'.priceSteps = s.priceSteps ∧
    (∀ g', s'.unsold g' = s.unsold g') ∧
    s'.surplus E ε i ≤ s.surplus E ε i ∧
    (∀ j, j ≠ i → s'.surplus E ε j = s.surplus E ε j) ∧
    (s.totalSurplus E ε - s'.totalSurplus E ε = s.surplus E ε i - s'.surplus E ε i) ∧
    (s'.surplus E ε i = 0 ∨ s'.low i g = 0) := by
  intro s'
  have hpg : 0 < s.price g := hinv.price_pos hε g
  set q := min (s.low i g) (s.surplus E ε i / (ε * s.price g))
  obtain ⟨hq_nn, hq_low, hq_sur, hq_done⟩ :=
    min_div_bounds (hinv.low_nonneg i g) (hinv.surplus_nonneg i) (mul_pos hε hpg)
  have hs'_def : s' =
      updateAlloc s g (fun j => if j = i then -q else 0) (fun j => if j = i then q else 0) := rfl
  have hsum0 : ∑ j : I, ((if j = i then -q else 0) + if j = i then q else 0) = 0 := by
    simp [Finset.sum_add_distrib]
  have hinv' : AuctionInv E ε s' := updateAlloc_inv hinv
    (fun j => by split_ifs with hj <;> [subst hj; skip] <;> linarith [hinv.low_nonneg j g])
    (fun j => by split_ifs <;> linarith [hinv.high_nonneg j g])
    (by linarith) (by linarith [hinv.unsold_nonneg g])
    (fun j => by
      split_ifs with hj
      · subst hj; linarith [show (-q + (1 + ε) * q) * s.price g = q * (ε * s.price g) by ring]
      · simpa using hinv.surplus_nonneg j)
    (fun j hj => by split_ifs at hj <;> linarith)
    (fun j hj g' => by
      split_ifs at hj with h
      · exact h ▸ hopt g'
      · linarith)
  refine ⟨hinv', rfl, rfl, fun g' => by rw [hs'_def, updateAlloc_unsold]; simp [hsum0],
    ?_, fun j hj => by simp [s', upgradeOwn, updateAlloc_surplus, hj], ?_, ?_⟩
  · rw [hs'_def, updateAlloc_surplus]; simp only [↓reduceIte]
    nlinarith [mul_nonneg hq_nn (mul_nonneg hε.le hpg.le)]
  · rw [hs'_def, updateAlloc_totalSurplus, updateAlloc_surplus]
    simp only [↓reduceIte, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      Finset.mem_univ]
    ring
  · rw [hs'_def, updateAlloc_surplus]
    simpa [updateAlloc, sub_eq_add_neg,
      show (-q + (1 + ε) * q) * s.price g = q * (ε * s.price g) by ring] using hq_done

/-- Elementary outbid transfer: agent `i` buys back good `g` from agent `k ≠ i` at base price
`p_g` and acquires it at elevated price `(1 + ε) p_g`. -/
private noncomputable def outbidOne (E : LinearExchangeMarket I G) (ε : ℝ)
    (i : I) (g : G) (s : AuctionState I G) (k : I) : AuctionState I G :=
  if k = i then s
  else
    let q := min (s.low k g) (s.surplus E ε i / ((1 + ε) * s.price g))
    updateAlloc s g (fun j => if j = k then -q else 0) (fun j => if j = i then q else 0)

private theorem outbidOne_spec {E : LinearExchangeMarket I G} {ε : ℝ} {i k : I} {g : G}
    {s : AuctionState I G} (hinv : AuctionInv E ε s) (hε : 0 < ε)
    (hopt : ∀ g', E.utility i g' / s.price g' ≤ E.utility i g / s.price g) :
    let s' := outbidOne E ε i g s k
    AuctionInv E ε s' ∧
    s'.price = s.price ∧
    s'.priceSteps = s.priceSteps ∧
    (∀ g', s'.unsold g' = s.unsold g') ∧
    (∀ j, s'.low j g ≤ s.low j g) ∧
    s'.surplus E ε i ≤ s.surplus E ε i ∧
    (∀ j, j ≠ i → s.surplus E ε j ≤ s'.surplus E ε j) ∧
    (s.totalSurplus E ε - s'.totalSurplus E ε =
      (ε / (1 + ε)) * (s.surplus E ε i - s'.surplus E ε i)) ∧
    (k ≠ i → s'.surplus E ε i = 0 ∨ s'.low k g = 0) := by
  intro s'
  by_cases hki : k = i
  · have hs' : s' = s := by simp [s', outbidOne, hki]
    rw [hs']
    exact ⟨hinv, rfl, rfl, fun _ => rfl, fun _ => le_rfl, le_rfl, fun _ _ => le_rfl,
      by ring, fun h => absurd hki h⟩
  · have hpg : 0 < s.price g := hinv.price_pos hε g
    have h1ε : 0 < 1 + ε := by linarith
    set q := min (s.low k g) (s.surplus E ε i / ((1 + ε) * s.price g))
    obtain ⟨hq_nn, hq_low, hq_sur, hq_done⟩ :=
      min_div_bounds (hinv.low_nonneg k g) (hinv.surplus_nonneg i) (mul_pos h1ε hpg)
    have hs'_def : s' =
        updateAlloc s g (fun j => if j = k then -q else 0) (fun j => if j = i then q else 0) := by
      simp [s', outbidOne, hki, q]
    have hsum0 : ∑ j : I, ((if j = k then -q else 0) + if j = i then q else 0) = 0 := by
      simp [Finset.sum_add_distrib]
    have hik : i ≠ k := Ne.symm hki
    have hinv' : AuctionInv E ε s' := by
      rw [hs'_def]
      exact updateAlloc_inv hinv
        (fun j => by split_ifs with hj <;> [subst hj; skip] <;> linarith [hinv.low_nonneg j g])
        (fun j => by split_ifs <;> linarith [hinv.high_nonneg j g])
        (by linarith) (by linarith [hinv.unsold_nonneg g])
        (fun j => by
          by_cases hji : j = i
          · subst hji
            simp only [hik, ↓reduceIte, zero_add]
            linarith [show (1 + ε) * q * s.price g = q * ((1 + ε) * s.price g) by ring]
          · by_cases hjk : j = k
            · subst hjk; simp only [↓reduceIte, hji, mul_zero, add_zero]
              nlinarith [hinv.surplus_nonneg j]
            · simp [hji, hjk, hinv.surplus_nonneg j])
        (fun j hj => by split_ifs at hj <;> linarith)
        (fun j hj g' => by
          split_ifs at hj with h
          · exact h ▸ hopt g'
          · linarith)
    refine ⟨hinv', by rw [hs'_def]; rfl, by rw [hs'_def]; rfl,
      fun g' => by rw [hs'_def, updateAlloc_unsold]; simp [hsum0],
      fun j => by rw [hs'_def]; simp only [updateAlloc, ↓reduceIte]; split_ifs <;> linarith,
      ?_, fun j hj => ?_, ?_, fun _ => ?_⟩
    · rw [hs'_def, updateAlloc_surplus]; simp only [hik, ↓reduceIte, zero_add]
      nlinarith [mul_nonneg hq_nn (mul_nonneg h1ε.le hpg.le)]
    · rw [hs'_def, updateAlloc_surplus]; simp only [hj, ↓reduceIte, mul_zero, add_zero]
      split_ifs <;> nlinarith
    · rw [hs'_def, updateAlloc_totalSurplus, updateAlloc_surplus]
      simp only [hik, ↓reduceIte, zero_add, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq', Finset.mem_univ]
      field_simp [h1ε.ne']
      ring
    · rw [hs'_def, updateAlloc_surplus]
      simpa [updateAlloc, hik, sub_eq_add_neg,
        show (1 + ε) * q * s.price g = q * ((1 + ε) * s.price g) by ring] using hq_done

/-- Outbid across a list `ks` of agents in sequence. -/
private noncomputable def outbidList (E : LinearExchangeMarket I G) (ε : ℝ)
    (i : I) (g : G) (s : AuctionState I G) (ks : List I) : AuctionState I G :=
  ks.foldl (outbidOne E ε i g) s

private theorem outbidList_spec {E : LinearExchangeMarket I G} {ε : ℝ} {i : I} {g : G}
    {s : AuctionState I G} (hinv : AuctionInv E ε s) (hε : 0 < ε)
    (hopt : ∀ g', E.utility i g' / s.price g' ≤ E.utility i g / s.price g) (ks : List I) :
    let s' := outbidList E ε i g s ks
    AuctionInv E ε s' ∧
    s'.price = s.price ∧
    s'.priceSteps = s.priceSteps ∧
    (∀ g', s'.unsold g' = s.unsold g') ∧
    (∀ j, s'.low j g ≤ s.low j g) ∧
    s'.surplus E ε i ≤ s.surplus E ε i ∧
    (∀ j, j ≠ i → s.surplus E ε j ≤ s'.surplus E ε j) ∧
    (s.totalSurplus E ε - s'.totalSurplus E ε =
      (ε / (1 + ε)) * (s.surplus E ε i - s'.surplus E ε i)) ∧
    (s'.surplus E ε i = 0 ∨ ∀ k ∈ ks, k ≠ i → s'.low k g = 0) := by
  induction ks generalizing s with
  | nil =>
    exact ⟨hinv, rfl, rfl, fun _ => rfl, fun _ => le_rfl, le_rfl, fun _ _ => le_rfl,
      by simp [outbidList], Or.inr fun _ hk => by simp at hk⟩
  | cons k ks ih =>
    rw [show outbidList E ε i g s (k :: ks) =
      outbidList E ε i g (outbidOne E ε i g s k) ks from rfl]
    obtain ⟨hinv1, hpr1, hst1, hun1, hlow1, hsi1, hsj1, htot1, hdone1⟩ :=
      outbidOne_spec (k := k) hinv hε hopt
    obtain ⟨hinv2, hpr2, hst2, hun2, hlow2, hsi2, hsj2, htot2, hdone2⟩ :=
      ih hinv1 (by simpa [hpr1] using hopt)
    refine ⟨hinv2, hpr2.trans hpr1, hst2.trans hst1, fun g' => (hun2 g').trans (hun1 g'),
      fun j => (hlow2 j).trans (hlow1 j), hsi2.trans hsi1,
      fun j hj => (hsj1 j hj).trans (hsj2 j hj), by linarith, ?_⟩
    rcases hdone2 with hzero | hall
    · exact Or.inl hzero
    · by_cases hki : k = i
      · exact Or.inr fun k' hk' hk'i =>
          (List.mem_cons.1 hk').elim (fun h => absurd (h.trans hki) hk'i) (fun h => hall k' h hk'i)
      · rcases hdone1 hki with hzero1 | hlowk0
        · exact Or.inl (le_antisymm (hsi2.trans hzero1.le) (hinv2.surplus_nonneg i))
        · exact Or.inr fun k' hk' hk'i => (List.mem_cons.1 hk').elim
            (by rintro rfl; exact le_antisymm ((hlow2 k').trans hlowk0.le) (hinv2.low_nonneg k' g))
            (fun h => hall k' h hk'i)

/-- Raise the price of good `g` by factor `(1 + ε)` once all units of `g` are held at the
`(1 + ε)` tier, shifting `high · g` down to `low · g` and incrementing `priceSteps g`. -/
private noncomputable def raisePrice (ε : ℝ) (g : G) (s : AuctionState I G) : AuctionState I G where
  price g' := if g' = g then (1 + ε) * s.price g else s.price g'
  low i g' := if g' = g then s.high i g else s.low i g'
  high i g' := if g' = g then 0 else s.high i g'
  priceSteps g' := if g' = g then s.priceSteps g + 1 else s.priceSteps g'

private theorem sum_high_eq_one_of_unsold_zero {I G : Type*} [Fintype I]
    {s : AuctionState I G} {g : G} (hun0 : s.unsold g = 0) (hlow0 : ∀ k, s.low k g = 0) :
    ∑ k : I, s.high k g = 1 := by
  have h1 : ∑ k : I, (s.low k g + s.high k g) = ∑ k : I, s.high k g :=
    Finset.sum_congr rfl fun k _ => by rw [hlow0 k, zero_add]
  rw [AuctionState.unsold] at hun0
  linarith

omit [DecidableEq I] in
private theorem raisePrice_spec {E : LinearExchangeMarket I G} {ε : ℝ} {g : G}
    {s : AuctionState I G} (hinv : AuctionInv E ε s)
    (hunit : ∀ g, E.toExchangeMarket.totalSupply g = 1) (hε : 0 < ε)
    (hun0 : s.unsold g = 0) (hlow0 : ∀ k, s.low k g = 0) :
    let s' := raisePrice ε g s
    AuctionInv E ε s' ∧
    s'.totalPriceSteps = s.totalPriceSteps + 1 ∧
    (∀ g', s.price g' ≤ s'.price g') ∧
    s'.price g = (1 + ε) * s.price g ∧
    (∀ g', g' ≠ g → s'.price g' = s.price g') := by
  intro s'
  have h1ε : 0 < 1 + ε := by linarith
  have hpg : 0 < s.price g := hinv.price_pos hε g
  obtain ⟨g₀, hg₀_ne, hg₀_one⟩ := hinv.exists_ne_price_eq_one_of_sum_high_eq_one hunit hε hun0
    (sum_high_eq_one_of_unsold_zero hun0 hlow0)
  have hpr_le : ∀ g', s.price g' ≤ s'.price g' := fun g' => by
    simp only [s', raisePrice]; split_ifs with h
    · subst h; nlinarith
    · exact le_rfl
  have hun : ∀ g', s'.unsold g' = s.unsold g' := fun g' => by
    by_cases hg : g' = g
    · subst hg; simp [s', raisePrice, AuctionState.unsold, hlow0]
    · simp [s', raisePrice, AuctionState.unsold, hg]
  have hsp : ∀ i, s'.spent ε i = s.spent ε i := fun i =>
    Finset.sum_congr rfl fun g' _ => by
      by_cases hg : g' = g
      · subst hg; simp [s', raisePrice, hlow0 i]
      · simp [s', raisePrice, hg]
  have hdiv_le (i : I) (g'' : G) :
      E.utility i g'' / s'.price g'' ≤ E.utility i g'' / s.price g'' :=
    div_le_div_of_nonneg_left (E.utility_nonneg i g'') (hinv.price_pos hε g'') (hpr_le g'')
  have hinv' : AuctionInv E ε s' :=
    { price_eq_pow := fun g' => by
        simp only [s', raisePrice]; split_ifs with h
        · subst h; rw [hinv.price_eq_pow g', pow_succ']
        · exact hinv.price_eq_pow g'
      low_nonneg := fun i g' => by
        dsimp only [s', raisePrice]; split_ifs; exacts [hinv.high_nonneg i g, hinv.low_nonneg i g']
      high_nonneg := fun i g' => by
        dsimp only [s', raisePrice]; split_ifs; exacts [le_rfl, hinv.high_nonneg i g']
      unsold_nonneg := fun g' => hun g' ▸ hinv.unsold_nonneg g'
      unsold_eq_zero_of_one_lt := fun g' hlt => by
        rw [hun g']; by_cases hg : g' = g
        · exact hg ▸ hun0
        · simp only [s', raisePrice, hg, ↓reduceIte] at hlt
          exact hinv.unsold_eq_zero_of_one_lt g' hlt
      surplus_nonneg := fun i => by
        have h := hinv.surplus_nonneg i
        simp only [AuctionState.surplus, hsp i] at h ⊢
        linarith [AuctionInv.income_mono E hpr_le i]
      exists_price_eq_one := fun _ => ⟨g₀, by simp [s', raisePrice, hg₀_ne, hg₀_one]⟩
      low_bpb := fun i g' hpos g'' => by
        by_cases hg : g' = g
        · subst hg; simp only [s', raisePrice, ↓reduceIte] at hpos ⊢
          rw [← mul_div_assoc, mul_div_mul_left _ _ h1ε.ne']
          exact (hdiv_le i g'').trans (hinv.high_bpb i g' hpos g'')
        · simp only [s', raisePrice, hg, ↓reduceIte] at hpos ⊢
          exact (hdiv_le i g'').trans (hinv.low_bpb i g' hpos g'')
      high_bpb := fun i g' hpos g'' => by
        by_cases hg : g' = g
        · subst hg; simp [s', raisePrice] at hpos
        · simp only [s', raisePrice, hg, ↓reduceIte] at hpos ⊢
          exact (hdiv_le i g'').trans (hinv.high_bpb i g' hpos g'') }
  have hsteps : s'.totalPriceSteps = s.totalPriceSteps + 1 := by
    have hsplit : (fun g' => if g' = g then s.priceSteps g + 1 else s.priceSteps g') =
        fun g' => s.priceSteps g' + if g' = g then 1 else 0 :=
      funext fun g' => by split_ifs with h <;> simp [h]
    simp [AuctionState.totalPriceSteps, s', raisePrice, hsplit, Finset.sum_add_distrib]
  exact ⟨hinv', hsteps, hpr_le, by simp [s', raisePrice], fun g' hg => by simp [s', raisePrice, hg]⟩

/-- One agent's turn in the Garg–Kapoor auction algorithm ([Vazirani2007], Section 5.12,
pp. 122–123): if agent `i` has positive surplus, she picks an optimal bang-per-buck good `g`,
buys unsold units, upgrades her own base-tier holdings, outbids other holders of `g` at `p_g`,
and raises `p_g` to `(1 + ε) p_g` if no units remain unsold or at `p_g`. Returns the updated state
and a boolean indicating whether a price raise occurred. -/
private noncomputable def agentTurn [Nonempty G] (E : LinearExchangeMarket I G) (ε : ℝ)
    (agents : List I) (s : AuctionState I G) (i : I) : AuctionState I G × Bool :=
  if s.surplus E ε i ≤ 0 then (s, false)
  else
    let g := bestGood E s.price i
    let s₁ := buyUnsold E ε i g s
    let s₂ := upgradeOwn E ε i g s₁
    let s₃ := outbidList E ε i g s₂ agents
    if s₃.unsold g = 0 ∧ ∀ k : I, s₃.low k g = 0 then
      (raisePrice ε g s₃, true)
    else
      (s₃, false)

private theorem agentTurn_spec [Nonempty G] {E : LinearExchangeMarket I G} {ε : ℝ}
    {agents : List I} (hmem : ∀ k : I, k ∈ agents)
    (hunit : ∀ g, E.toExchangeMarket.totalSupply g = 1)
    {s : AuctionState I G} (hinv : AuctionInv E ε s) (hε : 0 < ε)
    {vmin vmax : ℝ} (hvmin : 0 < vmin)
    (hu_bounds : ∀ i g, vmin ≤ E.utility i g ∧ E.utility i g ≤ vmax)
    (hpmax : ∀ g, s.price g ≤ (1 + ε) * (vmax / vmin)) (i : I) :
    let res := agentTurn E ε agents s i
    AuctionInv E ε res.1 ∧
    (∀ g, res.1.price g ≤ (1 + ε) * (vmax / vmin)) ∧
    (res.2 = true → res.1.totalPriceSteps = s.totalPriceSteps + 1) ∧
    (res.2 = false →
      res.1.totalPriceSteps = s.totalPriceSteps ∧
      res.1.price = s.price ∧
      (∀ j, j ≠ i → s.surplus E ε j ≤ res.1.surplus E ε j) ∧
      (ε / (1 + ε)) * s.surplus E ε i ≤ s.totalSurplus E ε - res.1.totalSurplus E ε) := by
  intro res
  have h1ε : 0 < 1 + ε := by linarith
  by_cases hsur0 : s.surplus E ε i ≤ 0
  · rw [show res = (s, false) by simp [res, agentTurn, hsur0]]
    have hsi0 : s.surplus E ε i = 0 := le_antisymm hsur0 (hinv.surplus_nonneg i)
    exact ⟨hinv, hpmax, by simp, fun _ => ⟨rfl, rfl, fun _ _ => le_rfl, by simp [hsi0]⟩⟩
  · set g := bestGood E s.price i
    have hopt : ∀ g', E.utility i g' / s.price g' ≤ E.utility i g / s.price g :=
      bestGood_bpb E s.price i
    set s₁ := buyUnsold E ε i g s
    obtain ⟨hinv1, hpr1, hst1, hsi1, hsj1, htot1, hdone1⟩ := buyUnsold_spec hinv hε hopt
    set s₂ := upgradeOwn E ε i g s₁
    obtain ⟨hinv2, hpr2, hst2, hun2, hsi2, hsj2, htot2, hdone2⟩ :=
      upgradeOwn_spec hinv1 hε (by simpa [hpr1] using hopt)
    set s₃ := outbidList E ε i g s₂ agents
    obtain ⟨hinv3, hpr3, hst3, hun3, hlow3, hsi3, hsj3, htot3, hdone3⟩ :=
      outbidList_spec hinv2 hε (by simpa [hpr2, hpr1] using hopt) agents
    have hpr30 : s₃.price = s.price := hpr3.trans (hpr2.trans hpr1)
    have hst30 : s₃.totalPriceSteps = s.totalPriceSteps := by
      rw [AuctionState.totalPriceSteps, AuctionState.totalPriceSteps, hst3.trans (hst2.trans hst1)]
    by_cases hraise : s₃.unsold g = 0 ∧ ∀ k : I, s₃.low k g = 0
    · rw [show res = (raisePrice ε g s₃, true) by
        simp [res, agentTurn, hsur0, g, s₁, s₂, s₃, hraise]]
      obtain ⟨hinv4, hst4, _, hpg4, hpg4_ne⟩ := raisePrice_spec hinv3 hunit hε hraise.1 hraise.2
      obtain ⟨g₀, _, hg₀⟩ := hinv3.exists_ne_price_eq_one_of_sum_high_eq_one hunit hε hraise.1
        (sum_high_eq_one_of_unsold_zero hraise.1 hraise.2)
      have hp_pre : s.price g ≤ vmax / vmin := by
        rw [le_div_iff₀ hvmin, mul_comm, ← le_div_iff₀ (hinv.price_pos hε g)]
        calc vmin ≤ E.utility i g₀ / s.price g₀ := by
              rw [show s.price g₀ = 1 from hpr30 ▸ hg₀, div_one]; exact (hu_bounds i g₀).1
          _ ≤ E.utility i g / s.price g := hopt g₀
          _ ≤ vmax / s.price g :=
              div_le_div_of_nonneg_right (hu_bounds i g).2 (hinv.price_pos hε g).le
      refine ⟨hinv4, fun g' => ?_, fun _ => by rw [hst4, hst30], by simp⟩
      by_cases hg' : g' = g
      · subst hg'; rw [hpg4, hpr30]; exact mul_le_mul_of_nonneg_left hp_pre h1ε.le
      · rw [hpg4_ne g' hg', hpr30]; exact hpmax g'
    · rw [show res = (s₃, false) by simp [res, agentTurn, hsur0, g, s₁, s₂, s₃, hraise]]
      have hs3_i_zero : s₃.surplus E ε i = 0 := by
        by_contra hne
        have hpos3 : 0 < s₃.surplus E ε i :=
          lt_of_le_of_ne (hinv3.surplus_nonneg i) (Ne.symm hne)
        have hpos2 : 0 < s₂.surplus E ε i := lt_of_lt_of_le hpos3 hsi3
        have hpos1 : 0 < s₁.surplus E ε i := lt_of_lt_of_le hpos2 hsi2
        refine hraise ⟨(hun3 g).trans ((hun2 g).trans (hdone1.resolve_left hpos1.ne')), fun k => ?_⟩
        by_cases hki : k = i
        · exact hki ▸ le_antisymm ((hlow3 i).trans (hdone2.resolve_left hpos2.ne').le)
            (hinv3.low_nonneg i g)
        · exact hdone3.resolve_left hpos3.ne' k (hmem k) hki
      have hfrac : ε / (1 + ε) ≤ 1 := (div_le_one h1ε).2 (by linarith)
      refine ⟨hinv3, fun g' => hpr30 ▸ hpmax g', by simp,
        fun _ => ⟨hst30, hpr30, fun j hj => by rw [← hsj1 j hj, ← hsj2 j hj]; exact hsj3 j hj, ?_⟩⟩
      nlinarith [htot1, htot2, htot3, hsi1, hsi2, hs3_i_zero, hfrac]

end Transitions

/-! ### Rounds, iterations, and combinatorial step towards Theorem 5.26 (Lemmas 5.23-5.25) -/

section Algorithm

variable {I G : Type*} [Fintype I] [Fintype G]

/-- Minimum total endowment `a_min = min_i ∑_g e_{i g}` across all agents. -/
noncomputable def minEndowment [Nonempty I] (E : LinearExchangeMarket I G) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => ∑ g : G, E.endowment i g

theorem minEndowment_le [Nonempty I] (E : LinearExchangeMarket I G) (i : I) :
    E.minEndowment ≤ ∑ g : G, E.endowment i g :=
  Finset.inf'_le (fun i => ∑ g : G, E.endowment i g) (Finset.mem_univ i)

theorem minEndowment_pos [Nonempty I] {E : LinearExchangeMarket I G}
    (hpos : ∀ i, 0 < ∑ g : G, E.endowment i g) : 0 < E.minEndowment :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ => hpos i

/-- Minimum utility `u_min = min_{i, g} u_{i g}` across all agent–good pairs. -/
noncomputable def minUtility [Nonempty I] [Nonempty G] (E : LinearExchangeMarket I G) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun p : I × G => E.utility p.1 p.2

/-- Maximum utility `u_max = max_{i, g} u_{i g}` across all agent–good pairs. -/
noncomputable def maxUtility [Nonempty I] [Nonempty G] (E : LinearExchangeMarket I G) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : I × G => E.utility p.1 p.2

theorem minUtility_le [Nonempty I] [Nonempty G] (E : LinearExchangeMarket I G) (i : I) (g : G) :
    E.minUtility ≤ E.utility i g :=
  Finset.inf'_le (fun p : I × G => E.utility p.1 p.2) (Finset.mem_univ (i, g))

theorem le_maxUtility [Nonempty I] [Nonempty G] (E : LinearExchangeMarket I G) (i : I) (g : G) :
    E.utility i g ≤ E.maxUtility :=
  Finset.le_sup' (fun p : I × G => E.utility p.1 p.2) (Finset.mem_univ (i, g))

theorem le_minUtility [Nonempty I] [Nonempty G] (E : LinearExchangeMarket I G) {c : ℝ}
    (hc : ∀ i g, c ≤ E.utility i g) : c ≤ E.minUtility := by
  exact Finset.le_inf' Finset.univ_nonempty (fun p : I × G => E.utility p.1 p.2)
    fun p _ => hc p.1 p.2

theorem maxUtility_le [Nonempty I] [Nonempty G] (E : LinearExchangeMarket I G) {c : ℝ}
    (hc : ∀ i g, E.utility i g ≤ c) : E.maxUtility ≤ c := by
  exact Finset.sup'_le Finset.univ_nonempty (fun p : I × G => E.utility p.1 p.2)
    fun p _ => hc p.1 p.2

theorem minUtility_pos [Nonempty I] [Nonempty G] {E : LinearExchangeMarket I G}
    (hpos : ∀ i g, 0 < E.utility i g) : 0 < E.minUtility :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun p _ => hpos p.1 p.2

theorem minUtility_le_maxUtility [Nonempty I] [Nonempty G] (E : LinearExchangeMarket I G) :
    E.minUtility ≤ E.maxUtility := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨g⟩ := ‹Nonempty G›
  exact (E.minUtility_le i g).trans (E.le_maxUtility i g)

/-- Round fuel bound for a single iteration (`⌊log_{1+ε}(n · pmax / (ε · amin))⌋ + 1`;
[Vazirani2007], Lemma 5.23, p. 123). -/
noncomputable def auctionRoundBound (n : ℕ) (pmax ε amin : ℝ) : ℕ :=
  Nat.floor (Real.log ((n : ℝ) * pmax / (ε * amin)) / Real.log (1 + ε)) + 1

/-- Iteration fuel bound (`n · ⌊log_{1+ε} pmax⌋ + 1`; [Vazirani2007], Lemma 5.24, p. 123). -/
noncomputable def auctionIterBound (n : ℕ) (pmax ε : ℝ) : ℕ :=
  n * Nat.floor (Real.log pmax / Real.log (1 + ε)) + 1

/-- Result of a single iteration of the Garg–Kapoor auction algorithm: updated state, whether a
price raise occurred, number of rounds executed, and number of agent turns executed. -/
structure AuctionIterResult (I G : Type*) where
  /-- Auction state at the end of the iteration. -/
  state : AuctionState I G
  /-- Whether a good's price was raised by `(1 + ε)` during this iteration. -/
  raised : Bool
  /-- Number of rounds executed during this iteration. -/
  rounds : ℕ
  /-- Number of single-agent turns executed during this iteration. -/
  turns : ℕ

/-- Execution statistics recorded by the Garg–Kapoor auction algorithm. -/
structure AuctionStats where
  /-- Number of iterations executed (each non-final one raises a good's price by `1 + ε`). -/
  iterations : ℕ
  /-- Total number of rounds executed across all iterations. -/
  rounds : ℕ
  /-- Total number of single-agent turns executed across all rounds. -/
  agentTurns : ℕ

variable [DecidableEq I] [DecidableEq G]

/-- Result of a single round: updated state, price-raise flag, and agent turns used. -/
private structure RoundResult (I G : Type*) where
  state : AuctionState I G
  raised : Bool
  turns : ℕ

/-- Execute one round over a list of agents `ks`, stopping immediately if a price raise occurs. -/
private noncomputable def runRoundAux [Nonempty G] (E : LinearExchangeMarket I G) (ε : ℝ)
    (agents : List I) (s : AuctionState I G) : List I → RoundResult I G
  | [] => ⟨s, false, 0⟩
  | i :: rest =>
      let res := agentTurn E ε agents s i
      if res.2 then ⟨res.1, true, 1⟩
      else
        let r := runRoundAux E ε agents res.1 rest
        ⟨r.state, r.raised, r.turns + 1⟩

private theorem runRoundAux_spec [Nonempty G] {E : LinearExchangeMarket I G} {ε : ℝ}
    {agents : List I} (hmem : ∀ k : I, k ∈ agents)
    (hunit : ∀ g, E.toExchangeMarket.totalSupply g = 1)
    {vmin vmax : ℝ} (hvmin : 0 < vmin)
    (hu_bounds : ∀ i g, vmin ≤ E.utility i g ∧ E.utility i g ≤ vmax)
    (hε : 0 < ε) :
    ∀ (ks : List I) (_hnodup : ks.Nodup) (s : AuctionState I G)
      (_hinv : AuctionInv E ε s)
      (_hpmax : ∀ g, s.price g ≤ (1 + ε) * (vmax / vmin)),
      let r := runRoundAux E ε agents s ks
      AuctionInv E ε r.state ∧
      (∀ g, r.state.price g ≤ (1 + ε) * (vmax / vmin)) ∧
      r.turns ≤ ks.length ∧
      (r.raised = true → r.state.totalPriceSteps = s.totalPriceSteps + 1) ∧
      (r.raised = false →
        r.state.totalPriceSteps = s.totalPriceSteps ∧
        r.state.price = s.price ∧
        (∀ j, j ∉ ks → s.surplus E ε j ≤ r.state.surplus E ε j) ∧
        (ε / (1 + ε)) * (ks.map (s.surplus E ε)).sum ≤
          s.totalSurplus E ε - r.state.totalSurplus E ε) := by
  intro ks
  induction ks with
  | nil =>
    intro _ s hinv hpmax
    exact ⟨hinv, hpmax, le_rfl, by simp [runRoundAux],
      fun _ => ⟨rfl, rfl, fun _ _ => le_rfl, by simp [runRoundAux]⟩⟩
  | cons i rest ih =>
    intro hnodup s hinv hpmax
    obtain ⟨hi_not_mem, hrest_nodup⟩ := List.nodup_cons.1 hnodup
    obtain ⟨hinv1, hpmax1, hraise1, hno1⟩ :=
      agentTurn_spec hmem hunit hinv hε hvmin hu_bounds hpmax i
    dsimp only [runRoundAux]
    cases hflag : (agentTurn E ε agents s i).2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hst1, hpr1, hsj1, hdrop1⟩ := hno1 hflag
      obtain ⟨hinv2, hpmax2, hturns2, hraise2, hno2⟩ :=
        ih hrest_nodup (agentTurn E ε agents s i).1 hinv1 hpmax1
      refine ⟨hinv2, hpmax2, by simp; omega, fun hr => by rw [hraise2 hr, hst1], fun hnr => ?_⟩
      obtain ⟨hst2, hpr2, hsj2, hdrop2⟩ := hno2 hnr
      refine ⟨hst2.trans hst1, hpr2.trans hpr1, fun j hj =>
        (hsj1 j fun h => hj (h ▸ List.mem_cons_self ..)).trans
          (hsj2 j fun h => hj (List.mem_cons_of_mem _ h)), ?_⟩
      have hsum_le : (rest.map (s.surplus E ε)).sum ≤
          (rest.map ((agentTurn E ε agents s i).1.surplus E ε)).sum := by
        rw [← List.sum_toFinset _ hrest_nodup, ← List.sum_toFinset _ hrest_nodup]
        exact Finset.sum_le_sum fun j hj =>
          hsj1 j fun h => hi_not_mem (h ▸ List.mem_toFinset.1 hj)
      have hmul : (ε / (1 + ε)) * (rest.map (s.surplus E ε)).sum ≤
          (ε / (1 + ε)) * (rest.map ((agentTurn E ε agents s i).1.surplus E ε)).sum :=
        mul_le_mul_of_nonneg_left hsum_le (div_nonneg hε.le (by linarith))
      simp only [List.map_cons, List.sum_cons, mul_add]
      linarith
    · simp only [↓reduceIte]
      exact ⟨hinv1, hpmax1, by simp, fun _ => hraise1 hflag, by simp⟩

/-- **Single completed round surplus contraction** (core step of Lemma 5.23, [Vazirani2007],
p. 123): if a round over all agents completes without a price raise, total surplus drops by at
least a factor of `1 + ε`. -/
private theorem runRound_spec [Nonempty G] {E : LinearExchangeMarket I G} {ε : ℝ}
    {agents : List I} (hnodup : agents.Nodup) (hmem : ∀ k : I, k ∈ agents)
    (hunit : ∀ g, E.toExchangeMarket.totalSupply g = 1)
    {vmin vmax : ℝ} (hvmin : 0 < vmin)
    (hu_bounds : ∀ i g, vmin ≤ E.utility i g ∧ E.utility i g ≤ vmax)
    (hε : 0 < ε) {s : AuctionState I G} (hinv : AuctionInv E ε s)
    (hpmax : ∀ g, s.price g ≤ (1 + ε) * (vmax / vmin)) :
    let r := runRoundAux E ε agents s agents
    AuctionInv E ε r.state ∧
    (∀ g, r.state.price g ≤ (1 + ε) * (vmax / vmin)) ∧
    r.turns ≤ Fintype.card I ∧
    (r.raised = true → r.state.totalPriceSteps = s.totalPriceSteps + 1) ∧
    (r.raised = false →
      r.state.totalPriceSteps = s.totalPriceSteps ∧
      r.state.price = s.price ∧
      r.state.totalSurplus E ε ≤ s.totalSurplus E ε / (1 + ε)) := by
  intro r
  obtain ⟨hinv', hpmax', hturns, hraise, hno⟩ :=
    runRoundAux_spec hmem hunit hvmin hu_bounds hε agents hnodup s hinv hpmax
  have htoFinset : agents.toFinset = Finset.univ := by ext k; simp [hmem k]
  have hlen : agents.length = Fintype.card I := by
    rw [← List.toFinset_card_of_nodup hnodup, htoFinset, Finset.card_univ]
  have hsum_eq : (agents.map (s.surplus E ε)).sum = s.totalSurplus E ε := by
    rw [AuctionState.totalSurplus, ← htoFinset, List.sum_toFinset _ hnodup]
  refine ⟨hinv', hpmax', hlen ▸ hturns, hraise, fun hnr => ?_⟩
  obtain ⟨hst, hpr, _, hdrop⟩ := hno hnr
  rw [hsum_eq] at hdrop
  have h1ε : 0 < 1 + ε := by linarith
  have hmul := mul_le_mul_of_nonneg_left hdrop h1ε.le
  rw [← mul_assoc, mul_div_cancel₀ _ h1ε.ne'] at hmul
  exact ⟨hst, hpr, (le_div_iff₀ h1ε).2 (by linarith)⟩

/-- Execute a single iteration of the Garg–Kapoor auction algorithm, running up to `fuel` rounds
until either `totalSurplus ≤ threshold` or a good's price is raised by `(1 + ε)`. -/
noncomputable def auctionIteration [Nonempty G] (E : LinearExchangeMarket I G) (ε : ℝ)
    (agents : List I) (threshold : ℝ) : ℕ → AuctionState I G → AuctionIterResult I G
  | 0, s => ⟨s, false, 0, 0⟩
  | fuel + 1, s =>
      if s.totalSurplus E ε ≤ threshold then ⟨s, false, 0, 0⟩
      else
        let r := runRoundAux E ε agents s agents
        if r.raised then ⟨r.state, true, 1, r.turns⟩
        else
          let rest := auctionIteration E ε agents threshold fuel r.state
          ⟨rest.state, rest.raised, rest.rounds + 1, rest.turns + r.turns⟩

private theorem auctionIteration_aux_spec [Nonempty G] {E : LinearExchangeMarket I G} {ε : ℝ}
    {agents : List I} (hnodup : agents.Nodup) (hmem : ∀ k : I, k ∈ agents)
    (hunit : ∀ g, E.toExchangeMarket.totalSupply g = 1)
    {vmin vmax : ℝ} (hvmin : 0 < vmin)
    (hu_bounds : ∀ i g, vmin ≤ E.utility i g ∧ E.utility i g ≤ vmax)
    (hε : 0 < ε) (threshold : ℝ) :
    ∀ (fuel : ℕ) (s : AuctionState I G)
      (_hinv : AuctionInv E ε s)
      (_hpmax : ∀ g, s.price g ≤ (1 + ε) * (vmax / vmin)),
      let res := auctionIteration E ε agents threshold fuel s
      AuctionInv E ε res.state ∧
      (∀ g, res.state.price g ≤ (1 + ε) * (vmax / vmin)) ∧
      res.rounds ≤ fuel ∧
      res.turns ≤ Fintype.card I * res.rounds ∧
      (res.raised = true → res.state.totalPriceSteps = s.totalPriceSteps + 1) ∧
      (res.raised = false →
        res.state.totalPriceSteps = s.totalPriceSteps ∧
        (res.state.totalSurplus E ε ≤ threshold ∨
          (res.rounds = fuel ∧
            res.state.totalSurplus E ε ≤ s.totalSurplus E ε / (1 + ε) ^ fuel))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s hinv hpmax
    exact ⟨hinv, hpmax, le_rfl, by simp [auctionIteration], by simp [auctionIteration],
      fun _ => ⟨rfl, Or.inr ⟨rfl, by simp [auctionIteration]⟩⟩⟩
  | succ fuel ih =>
    intro s hinv hpmax
    by_cases hstop : s.totalSurplus E ε ≤ threshold
    · rw [show auctionIteration E ε agents threshold (fuel + 1) s = ⟨s, false, 0, 0⟩ by
        simp [auctionIteration, hstop]]
      exact ⟨hinv, hpmax, Nat.zero_le _, by simp, by simp, fun _ => ⟨rfl, Or.inl hstop⟩⟩
    · obtain ⟨hinv1, hpmax1, hturns1, hraise1, hno1⟩ :=
        runRound_spec hnodup hmem hunit hvmin hu_bounds hε hinv hpmax
      set r := runRoundAux E ε agents s agents
      cases hr1 : r.raised
      · rw [show auctionIteration E ε agents threshold (fuel + 1) s =
            let rest := auctionIteration E ε agents threshold fuel r.state
            ⟨rest.state, rest.raised, rest.rounds + 1, rest.turns + r.turns⟩ by
          simp [auctionIteration, hstop, r, hr1]]
        obtain ⟨hst1, _, hsur1⟩ := hno1 hr1
        obtain ⟨hinv2, hpmax2, hrounds2, hturns2, hraise2, hno2⟩ := ih r.state hinv1 hpmax1
        refine ⟨hinv2, hpmax2, Nat.succ_le_succ hrounds2, by dsimp only; nlinarith,
          fun hr => by rw [hraise2 hr, hst1], fun hnr => ?_⟩
        obtain ⟨hst2, hdone2⟩ := hno2 hnr
        refine ⟨hst2.trans hst1, hdone2.imp_right fun ⟨hreq, hpow2⟩ => ⟨by dsimp only; omega, ?_⟩⟩
        have h1ε : 0 < 1 + ε := by linarith
        calc (auctionIteration E ε agents threshold fuel r.state).state.totalSurplus E ε
            ≤ r.state.totalSurplus E ε / (1 + ε) ^ fuel := hpow2
          _ ≤ (s.totalSurplus E ε / (1 + ε)) / (1 + ε) ^ fuel := by gcongr
          _ = s.totalSurplus E ε / (1 + ε) ^ (fuel + 1) := by rw [div_div, pow_succ']
      · rw [show auctionIteration E ε agents threshold (fuel + 1) s =
            ⟨r.state, true, 1, r.turns⟩ by simp [auctionIteration, hstop, r, hr1]]
        exact ⟨hinv1, hpmax1, Nat.succ_le_succ (Nat.zero_le _), by simpa using hturns1,
          fun _ => hraise1 hr1, by simp⟩

/-- **Lemma 5.23** ([Vazirani2007], Section 5.12, p. 123): starting from any valid auction state
with prices bounded by `pmax = (1 + ε) * (vmax / vmin)`, running an iteration with fuel
`auctionRoundBound (Fintype.card G) pmax ε amin` terminates in at most
`⌊log_{1+ε}(n · pmax / (ε · amin))⌋ + 1` rounds, either raising some good's price by `1 + ε` or
reaching total surplus `≤ ε · amin`. -/
theorem auctionIteration_spec [Nonempty G] {E : LinearExchangeMarket I G} {ε : ℝ}
    {agents : List I} (hnodup : agents.Nodup) (hmem : ∀ k : I, k ∈ agents)
    (hunit : ∀ g, E.toExchangeMarket.totalSupply g = 1)
    {vmin vmax amin : ℝ} (hvmin : 0 < vmin) (hamin : 0 < amin)
    (hu_bounds : ∀ i g, vmin ≤ E.utility i g ∧ E.utility i g ≤ vmax)
    (hε : 0 < ε) {s : AuctionState I G} (hinv : AuctionInv E ε s)
    (hpmax : ∀ g, s.price g ≤ (1 + ε) * (vmax / vmin)) :
    let pmax := (1 + ε) * (vmax / vmin)
    let fuel := auctionRoundBound (Fintype.card G) pmax ε amin
    let res := auctionIteration E ε agents (ε * amin) fuel s
    AuctionInv E ε res.state ∧
    (∀ g, res.state.price g ≤ pmax) ∧
    res.rounds ≤ fuel ∧
    res.turns ≤ Fintype.card I * res.rounds ∧
    (res.raised = true → res.state.totalPriceSteps = s.totalPriceSteps + 1) ∧
    (res.raised = false →
      res.state.totalPriceSteps = s.totalPriceSteps ∧
      res.state.totalSurplus E ε ≤ ε * amin) := by
  intro pmax fuel res
  obtain ⟨hinv', hpmax', hrounds, hturns, hraise, hno⟩ :=
    auctionIteration_aux_spec hnodup hmem hunit hvmin hu_bounds hε (ε * amin) fuel s hinv hpmax
  refine ⟨hinv', hpmax', hrounds, hturns, hraise, fun hnr => ?_⟩
  obtain ⟨hst, hdone⟩ := hno hnr
  refine ⟨hst, hdone.elim id fun ⟨_, hpow⟩ => ?_⟩
  have h1ε : 0 < 1 + ε := by linarith
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hεa : 0 < ε * amin := mul_pos hε hamin
  have harg_pos : 0 < (Fintype.card G : ℝ) * pmax / (ε * amin) := by
    obtain ⟨g⟩ := ‹Nonempty G›
    have := lt_of_lt_of_le (hinv.price_pos hε g) (hpmax g)
    have := Fintype.card_pos (α := G)
    positivity
  have hgt : Real.log ((Fintype.card G : ℝ) * pmax / (ε * amin)) < Real.log ((1 + ε) ^ fuel) := by
    rw [Real.log_pow, ← div_lt_iff₀ hlog_pos]
    simpa [fuel, auctionRoundBound] using
      Nat.lt_floor_add_one (Real.log ((Fintype.card G : ℝ) * pmax / (ε * amin)) / Real.log (1 + ε))
  have hratio_le : (Fintype.card G : ℝ) * pmax ≤ (1 + ε) ^ fuel * (ε * amin) :=
    (div_le_iff₀ hεa).1 ((Real.log_lt_log_iff harg_pos (pow_pos h1ε fuel)).1 hgt).le
  calc res.state.totalSurplus E ε
      ≤ s.totalSurplus E ε / (1 + ε) ^ fuel := hpow
    _ ≤ ((Fintype.card G : ℝ) * pmax) / (1 + ε) ^ fuel := by
        gcongr; exact hinv.totalSurplus_le_card_mul_pmax hunit hε hpmax
    _ ≤ ε * amin := (div_le_iff₀ (pow_pos h1ε fuel)).2 (by linarith)

/-- Outer loop of the Garg–Kapoor auction algorithm running up to `iterFuel` iterations. -/
private noncomputable def runAuctionAux [Nonempty G] (E : LinearExchangeMarket I G) (ε : ℝ)
    (agents : List I) (threshold : ℝ) (roundFuel : ℕ) :
    ℕ → AuctionState I G → AuctionState I G × AuctionStats
  | 0, s => (s, ⟨0, 0, 0⟩)
  | iterFuel + 1, s =>
      if s.totalSurplus E ε ≤ threshold then (s, ⟨0, 0, 0⟩)
      else
        let ir := auctionIteration E ε agents threshold roundFuel s
        if ir.raised then
          let (sf, st) := runAuctionAux E ε agents threshold roundFuel iterFuel ir.state
          (sf, ⟨st.iterations + 1, st.rounds + ir.rounds, st.agentTurns + ir.turns⟩)
        else
          (ir.state, ⟨1, ir.rounds, ir.turns⟩)

private theorem runAuctionAux_spec [Nonempty G] {E : LinearExchangeMarket I G} {ε : ℝ}
    {agents : List I} (hnodup : agents.Nodup) (hmem : ∀ k : I, k ∈ agents)
    (hunit : ∀ g, E.toExchangeMarket.totalSupply g = 1)
    {vmin vmax amin : ℝ} (hvmin : 0 < vmin) (hamin : 0 < amin)
    (hu_bounds : ∀ i g, vmin ≤ E.utility i g ∧ E.utility i g ≤ vmax)
    (hε : 0 < ε) :
    let pmax := (1 + ε) * (vmax / vmin)
    let roundFuel := auctionRoundBound (Fintype.card G) pmax ε amin
    ∀ (iterFuel : ℕ) (s : AuctionState I G)
      (_hinv : AuctionInv E ε s)
      (_hpmax : ∀ g, s.price g ≤ pmax),
      let res := runAuctionAux E ε agents (ε * amin) roundFuel iterFuel s
      AuctionInv E ε res.1 ∧
      (∀ g, res.1.price g ≤ pmax) ∧
      res.2.iterations ≤ iterFuel ∧
      res.2.rounds ≤ res.2.iterations * roundFuel ∧
      res.2.agentTurns ≤ Fintype.card I * res.2.rounds ∧
      (res.1.totalSurplus E ε ≤ ε * amin ∨
        res.1.totalPriceSteps = s.totalPriceSteps + iterFuel) := by
  intro pmax roundFuel iterFuel
  induction iterFuel with
  | zero =>
    intro s hinv hpmax
    exact ⟨hinv, hpmax, le_rfl, by simp [runAuctionAux], by simp [runAuctionAux],
      Or.inr (by simp [runAuctionAux])⟩
  | succ iterFuel ih =>
    intro s hinv hpmax
    by_cases hstop : s.totalSurplus E ε ≤ ε * amin
    · rw [show runAuctionAux E ε agents (ε * amin) roundFuel (iterFuel + 1) s = (s, ⟨0, 0, 0⟩) by
        simp [runAuctionAux, hstop]]
      exact ⟨hinv, hpmax, Nat.zero_le _, by simp, by simp, Or.inl hstop⟩
    · obtain ⟨hinv1, hpmax1, hrounds1, hturns1, hraise1, hno1⟩ :=
        auctionIteration_spec hnodup hmem hunit hvmin hamin hu_bounds hε hinv hpmax
      set ir := auctionIteration E ε agents (ε * amin) roundFuel s
      cases hr1 : ir.raised
      · rw [show runAuctionAux E ε agents (ε * amin) roundFuel (iterFuel + 1) s =
            (ir.state, ⟨1, ir.rounds, ir.turns⟩) by simp [runAuctionAux, hstop, ir, hr1]]
        exact ⟨hinv1, hpmax1, Nat.succ_le_succ (Nat.zero_le _), by simpa using hrounds1,
          hturns1, Or.inl (hno1 hr1).2⟩
      · rw [show runAuctionAux E ε agents (ε * amin) roundFuel (iterFuel + 1) s =
            let p := runAuctionAux E ε agents (ε * amin) roundFuel iterFuel ir.state
            (p.1, ⟨p.2.iterations + 1, p.2.rounds + ir.rounds, p.2.agentTurns + ir.turns⟩) by
          simp [runAuctionAux, hstop, ir, hr1]]
        have hst1 := hraise1 hr1
        obtain ⟨hinv2, hpmax2, hiters2, hrounds2, hturns2, hdone2⟩ := ih ir.state hinv1 hpmax1
        exact ⟨hinv2, hpmax2, Nat.succ_le_succ hiters2, by dsimp only; nlinarith,
          by dsimp only; nlinarith, hdone2.imp_right fun hsteps2 => by dsimp only; omega⟩

/-- Full output of the Garg–Kapoor auction algorithm ([Vazirani2007], Section 5.12, pp. 122–124). -/
structure AuctionOutput (I G : Type*) where
  /-- Terminating market-clearing allocation (with unsold remainder assigned to `i₀`). -/
  allocation : I → G → ℝ
  /-- Terminating positive price vector. -/
  price : G → ℝ
  /-- Exact pre-redistribution budget-feasible holdings `low + high`. -/
  preAllocation : I → G → ℝ
  /-- Combinatorial execution counters (iterations, rounds, and agent turns). -/
  stats : AuctionStats

/-- **The Garg–Kapoor `(1 + ε)`-auction algorithm** ([Vazirani2007], Section 5.12, pp. 122–124)
for linear Arrow–Debreu exchange markets, parameterized by accuracy `ε`, fixed round order
`agents`, and an arbitrary recipient `i₀` for terminating unsold remainder. -/
noncomputable def auctionAlgorithm [Nonempty I] [Nonempty G]
    (E : LinearExchangeMarket I G) (ε : ℝ) (agents : List I) (i₀ : I) : AuctionOutput I G :=
  let pmax := (1 + ε) * (E.maxUtility / E.minUtility)
  let roundFuel := auctionRoundBound (Fintype.card G) pmax ε E.minEndowment
  let iterFuel := auctionIterBound (Fintype.card G) pmax ε
  let (sf, st) := runAuctionAux E ε agents (ε * E.minEndowment) roundFuel iterFuel AuctionState.init
  { allocation := sf.finalAllocation i₀
    price := sf.price
    preAllocation := fun i g => sf.low i g + sf.high i g
    stats := st }

/-- Combinatorial step towards Theorem 5.26 of [Vazirani2007] (Section 5.12, p. 124), not its
running-time claim: `auctionAlgorithm` is `noncomputable` (choosing maximum bang-per-buck goods via
classical choice and leaving inner outbidding list scans uncharged) and certifies combinatorial
iteration, round, and agent-turn counters only; a machine-level Word-RAM or Turing-machine
running-time theorem remains open under #7789.

On any unit-supply linear Arrow–Debreu exchange market with positive agent endowments
(`0 < ∑_g e_{i g}`) and positive utilities (`0 < u_{i g}`), for every `0 < ε ≤ 1`,
`auctionAlgorithm E ε agents i₀` outputs a `(1 - ε)^2`-approximate market equilibrium `(x, p)` such
that:

1. `E.IsApproxEquilibrium ε x p` (exact market clearing and `(1 - ε)^2`-optimal utility for every
   agent; Lemma 5.25);
2. pre-redistribution holdings `preAllocation` are budget-feasible, supply-feasible
   (`∑ i, preAllocation i g ≤ 1`), already deliver at least `(1 - ε)^2` of optimal utility for
   every agent, satisfy `preAllocation i g ≤ allocation i g` everywhere, and agree with
   `allocation i` for every `i ≠ i₀`;
3. every price lies in `[1, p_max]` with `p_max = (1 + ε) * (u_max / u_min)`, and at least one
   good has price `1` at termination;
4. combinatorial iterations are bounded by `n · ⌊log_{1+ε} p_max⌋ + 1` (Lemma 5.24), rounds are
   bounded by `iterations · (⌊log_{1+ε}(n · p_max / (ε · a_min))⌋ + 1)` (Lemma 5.23), and agent
   turns are bounded by `m · rounds`. -/
theorem auctionAlgorithm_spec [Nonempty I] [Nonempty G] {E : LinearExchangeMarket I G}
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {agents : List I} (hnodup : agents.Nodup) (hmem : ∀ k : I, k ∈ agents)
    (hunit : ∀ g, E.toExchangeMarket.totalSupply g = 1)
    (hend_pos : ∀ i, 0 < ∑ g : G, E.endowment i g)
    (hu_pos : ∀ i g, 0 < E.utility i g) (i₀ : I) :
    let out := E.auctionAlgorithm ε agents i₀
    let pmax := (1 + ε) * (E.maxUtility / E.minUtility)
    let roundFuel := auctionRoundBound (Fintype.card G) pmax ε E.minEndowment
    let iterFuel := auctionIterBound (Fintype.card G) pmax ε
    E.IsApproxEquilibrium ε out.allocation out.price ∧
    (∀ i, IsBudgetFeasible out.price (E.toExchangeMarket.income out.price i)
      (out.preAllocation i)) ∧
    (∀ i, (1 - ε) ^ 2 * E.optUtility out.price i ≤
      linearUtility (E.utility i) (out.preAllocation i)) ∧
    (∀ g, ∑ i : I, out.preAllocation i g ≤ 1) ∧
    (∀ i g, out.preAllocation i g ≤ out.allocation i g) ∧
    (∀ i, i ≠ i₀ → out.allocation i = out.preAllocation i) ∧
    (∀ g, 1 ≤ out.price g ∧ out.price g ≤ pmax) ∧
    (∃ g, out.price g = 1) ∧
    out.stats.iterations ≤ iterFuel ∧
    out.stats.rounds ≤ out.stats.iterations * roundFuel ∧
    out.stats.agentTurns ≤ Fintype.card I * out.stats.rounds := by
  intro out pmax roundFuel iterFuel
  have hvmin : 0 < E.minUtility := E.minUtility_pos hu_pos
  have hpmax1 : 1 ≤ pmax := by nlinarith [(one_le_div hvmin).2 E.minUtility_le_maxUtility]
  set res := runAuctionAux E ε agents (ε * E.minEndowment) roundFuel iterFuel AuctionState.init
  obtain ⟨hinv, hpmax_f, hiters, hrounds, hturns, hdone⟩ :=
    runAuctionAux_spec hnodup hmem hunit hvmin (E.minEndowment_pos hend_pos)
      (fun i g => ⟨E.minUtility_le i g, E.le_maxUtility i g⟩) hε iterFuel
      AuctionState.init (AuctionInv.init_inv E) fun _ => hpmax1
  have hstop : res.1.totalSurplus E ε ≤ ε * E.minEndowment :=
    hdone.elim id fun hsteps => by
      have hbd := hinv.totalPriceSteps_le hε hpmax_f
      have hinit0 : (AuctionState.init : AuctionState I G).totalPriceSteps = 0 := by
        simp [AuctionState.totalPriceSteps, AuctionState.init]
      simp only [hinit0, zero_add, iterFuel, auctionIterBound, pmax] at hsteps hbd
      omega
  refine ⟨hinv.isApproxEquilibrium_finalAllocation hunit hε hε1 E.minEndowment_le hstop i₀,
    fun i => hinv.isBudgetFeasible_holdings hε i,
    fun i => hinv.optUtility_le_linearUtility_holdings hε hε1 i
      (hstop.trans (mul_le_mul_of_nonneg_left (E.minEndowment_le i) hε.le)),
    fun g => sub_nonneg.1 (hinv.unsold_nonneg g), fun i g => ?_, fun i hi => ?_,
    fun g => ⟨hinv.one_le_price hε g, hpmax_f g⟩, hinv.exists_price_eq_one ‹Nonempty G›,
    hiters, hrounds, hturns⟩
  · simp only [out, auctionAlgorithm, AuctionState.finalAllocation]
    split_ifs
    · linarith [hinv.unsold_nonneg g]
    · linarith
  · funext g
    simp [out, auctionAlgorithm, AuctionState.finalAllocation, hi]

/-- Combinatorial step towards Theorem 5.26 of [Vazirani2007] (Section 5.12, p. 124), not its
running-time claim: real-valued `O((m n / ε^2) log(pmax) log(n pmax / (ε amin)))` combinatorial
agent-turn counter bound for `auctionAlgorithm` when `0 < ε ≤ 1` (leaving classical choice and
inner outbidding list scans uncharged; a machine-level running-time theorem remains open under
#7789). -/
theorem auctionAlgorithm_turns_le_real [Nonempty I] [Nonempty G] {E : LinearExchangeMarket I G}
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {agents : List I} (hnodup : agents.Nodup) (hmem : ∀ k : I, k ∈ agents)
    (hunit : ∀ g, E.toExchangeMarket.totalSupply g = 1)
    (hend_pos : ∀ i, 0 < ∑ g : G, E.endowment i g)
    (hu_pos : ∀ i g, 0 < E.utility i g) (i₀ : I) :
    let out := E.auctionAlgorithm ε agents i₀
    let pmax := (1 + ε) * (E.maxUtility / E.minUtility)
    (out.stats.agentTurns : ℝ) ≤
      (Fintype.card I : ℝ) *
        ((2 * (Fintype.card G : ℝ) / ε) * Real.log pmax + 1) *
        ((2 / ε) * max 0 (Real.log ((Fintype.card G : ℝ) * pmax / (ε * E.minEndowment))) + 1) := by
  intro out pmax
  obtain ⟨-, -, -, -, -, -, -, -, hiters, hrounds, hturns⟩ :=
    auctionAlgorithm_spec hε hε1 hnodup hmem hunit hend_pos hu_pos i₀
  have hpmax1 : 1 ≤ pmax := by
    nlinarith [(one_le_div (E.minUtility_pos hu_pos)).2 E.minUtility_le_maxUtility]
  have hfl_iter := AuctionInv.floor_div_log_one_add_le (x := Real.log pmax) hε hε1
  rw [max_eq_right (Real.log_nonneg hpmax1)] at hfl_iter
  have hiter_real : (out.stats.iterations : ℝ) ≤
      (2 * (Fintype.card G : ℝ) / ε) * Real.log pmax + 1 := by
    have heq : (2 * (Fintype.card G : ℝ) / ε) * Real.log pmax + 1 =
        (Fintype.card G : ℝ) * ((2 / ε) * Real.log pmax) + 1 := by ring
    rw [heq]
    simp only [auctionIterBound] at hiters
    cast_nlinarith [hiters, hfl_iter]
  have hround_real : (auctionRoundBound (Fintype.card G) pmax ε E.minEndowment : ℝ) ≤
      (2 / ε) * max 0 (Real.log ((Fintype.card G : ℝ) * pmax / (ε * E.minEndowment))) + 1 := by
    simp only [auctionRoundBound, Nat.cast_add, Nat.cast_one]
    linarith [AuctionInv.floor_div_log_one_add_le
      (x := Real.log ((Fintype.card G : ℝ) * pmax / (ε * E.minEndowment))) hε hε1]
  have hcomb : (out.stats.agentTurns : ℝ) ≤
      (Fintype.card I : ℝ) * ((out.stats.iterations : ℝ) *
        (auctionRoundBound (Fintype.card G) pmax ε E.minEndowment : ℝ)) := by
    cast_nlinarith [hturns, hrounds]
  rw [mul_assoc]
  have := Real.log_nonneg hpmax1
  exact hcomb.trans (by gcongr)

end Algorithm

end LinearExchangeMarket

end Cslib.GameTheory.Market
