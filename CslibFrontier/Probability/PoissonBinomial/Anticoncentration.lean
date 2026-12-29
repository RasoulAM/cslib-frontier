/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PoissonBinomial
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
import CslibFrontier.Foundations.Data.Nat.Choose.Central
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Anticoncentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Anticoncentration for Sums of Independent Bounded-Bias Bernoulli Trials

This module proves point-mass and interval anticoncentration bounds for fair binomial sums and for
sums of `n` independent Boolean random variables `X : Fin n → Bool` drawn from a product
distribution `PMF.pi ν` whose coordinate biases satisfy `a ≤ (ν i true).toReal ≤ 1 - a` for some
`0 < a ≤ 1 / 2`:

* **Fair binomial point-mass bound** (`Cslib.Probability.PMF.poissonBinomial_replicate_half_le`):
  every point mass of `Binomial(m, 1 / 2)` is at most `1 / √(m + 1)`.
* **Bounded-bias point-mass anticoncentration** (`Cslib.Probability.PMF.pi_bool_count_eq_le`):
  every natural value `k : ℕ` has probability at most `1 / √(2 * a * (n + 1))`.
* **Bounded-bias interval anticoncentration** (`Cslib.Probability.PMF.pi_bool_count_abs_sub_le`):
  for every center `c : ℝ` and radius `0 ≤ r`, the sum falls in `[c - r, c + r]` with probability
  at most `(2 * r + 1) / √(2 * a * (n + 1))`.

The proof decomposes each `ν i` as a `(2 * a, 1 - 2 * a)`-mixture of a fair coin `coin (1 / 2)`
and a residual coin. Conditioned on the indicator vector `g` of fair-coin coordinates (of count
`m ~ Binomial(n, 2 * a)`), the sum is a shifted `poissonBinomial (List.replicate m (1 / 2))`
variable whose point masses are bounded by `1 / √(m + 1)`. Averaging over `g`, Cauchy–Schwarz
(`sq_expect_le_expect_sq`), `Cslib.BitString.bernoulliAverage_comp_weight`, and the binomial
inverse-count identity yield `1 / √(2 * a * (n + 1))`.

## Main results

* `Cslib.Probability.PMF.poissonBinomial_replicate_half_le`: point-mass anticoncentration for
  `Binomial(m, 1 / 2)`.
* `Cslib.Probability.PMF.pi_bool_count_eq_le`: point-mass anticoncentration for independent
  bounded-bias Bernoulli sums.
* `Cslib.Probability.PMF.pi_bool_count_abs_sub_le`: interval anticoncentration for independent
  bounded-bias Bernoulli sums.
-/

public section

namespace Cslib.Probability.PMF

open Finset Cslib.BitString
open scoped BigOperators ENNReal unitInterval

/-- **Fair binomial point-mass anticoncentration:** every point mass of `Binomial(m, 1 / 2)`
(`poissonBinomial (List.replicate m ⟨1 / 2, _⟩)`) is at most `1 / √(m + 1)`. -/
theorem poissonBinomial_replicate_half_le (m k : ℕ) :
    (poissonBinomial (List.replicate m ⟨1 / 2, by norm_num, by norm_num⟩) k).toReal ≤
      1 / Real.sqrt (m + 1 : ℝ) := by
  have heven (j : ℕ) : (((2 * j).choose j : ℝ) / 2 ^ (2 * j)) ^ 2 ≤ 1 / (2 * j + 1 : ℝ) := by
    have hnat : ((2 * j).choose j : ℝ) ^ 2 * (2 * j + 1 : ℝ) ≤ (2 ^ (2 * j) : ℝ) ^ 2 := by
      have h : ((2 * j).choose j : ℝ) ^ 2 * (2 * j + 1 : ℝ) ≤ (16 : ℝ) ^ j := by
        exact_mod_cast (Nat.centralBinom_eq_two_mul_choose j ▸ Nat.centralBinom_sq_mul_le j)
      have h16 : (16 : ℝ) ^ j = ((2 : ℝ) ^ (2 * j)) ^ 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul, ← pow_mul,
          show 4 * j = 2 * j * 2 by ring]
      rwa [h16] at h
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact hnat
  rw [poissonBinomial_replicate_apply_toReal]
  by_cases hkm : k ≤ m
  · have hrew : (m.choose k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (m - k) =
        (m.choose k : ℝ) / 2 ^ m := by
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, mul_assoc, ← pow_add,
        Nat.add_sub_of_le hkm, one_div, inv_pow, div_eq_mul_inv]
    rw [show (⟨1 / 2, by norm_num, by norm_num⟩ : I).val = 1 / 2 from rfl, hrew]
    have hmid : (m.choose k : ℝ) ≤ (m.choose (m / 2) : ℝ) := by
      exact_mod_cast Nat.choose_le_middle k m
    refine (div_le_div_of_nonneg_right hmid (by positivity)).trans ?_
    have hsq : ((m.choose (m / 2) : ℝ) / 2 ^ m) ^ 2 ≤ 1 / (m + 1 : ℝ) := by
      rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
      · simpa [Nat.mul_div_right _ two_pos] using heven j
      · have hcho : (2 : ℝ) * ((2 * j + 1).choose j : ℝ) =
            ((2 * (j + 1)).choose (j + 1) : ℝ) := by
          exact_mod_cast (by
            rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.choose_succ_succ,
              Nat.choose_symm_half j, two_mul])
        have heq : ((2 * j + 1).choose ((2 * j + 1) / 2) : ℝ) / 2 ^ (2 * j + 1) =
            ((2 * (j + 1)).choose (j + 1) : ℝ) / 2 ^ (2 * (j + 1)) := by
          rw [show (2 * j + 1) / 2 = j by omega,
            show (2 : ℝ) ^ (2 * (j + 1)) = 2 * (2 : ℝ) ^ (2 * j + 1) by ring, ← hcho]
          field_simp
        rw [heq]
        refine (heven (j + 1)).trans (one_div_le_one_div_of_le (by positivity) ?_)
        push_cast
        linarith
    simpa only [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (m.choose (m / 2) : ℝ) / 2 ^ m),
      Real.sqrt_div zero_le_one, Real.sqrt_one] using Real.sqrt_le_sqrt hsq
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkm), Nat.cast_zero, zero_mul, zero_mul]
    positivity

private theorem bernoulli_eq_fair_mixture (ν : PMF Bool) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2)
    (hlo : a ≤ (ν true).toReal) (hhi : (ν true).toReal ≤ 1 - a) :
    ∃ r : I, ν = (coin ⟨2 * a, by linarith, by linarith⟩).bind fun g =>
      if g then coin ⟨1 / 2, by norm_num, by norm_num⟩ else coin r := by
  let r : I := if h : 2 * a = 1 then ⟨0, by norm_num, by norm_num⟩
    else ⟨((ν true).toReal - a) / (1 - 2 * a), div_nonneg (by linarith) (by linarith),
      (div_le_one (sub_pos.mpr (lt_of_le_of_ne (by linarith) h))).mpr (by linarith)⟩
  have htrue : (1 - 2 * a) * (r : ℝ) = (ν true).toReal - a := by
    by_cases h : 2 * a = 1 <;> simp only [r, h, ↓reduceDIte, Subtype.coe_mk]
    · linarith
    · field_simp [sub_ne_zero.mpr (Ne.symm h)]
  refine ⟨r, PMF.ext fun x => (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _)).mp ?_⟩
  simp only [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte,
    ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul]
  have hsum : (ν true).toReal + (ν false).toReal = 1 := by
    simpa only [Fintype.sum_bool] using sum_toReal ν
  cases x <;> simp only [coin_apply_toReal, Bool.false_eq_true, ↓reduceIte] <;> linarith

private theorem pi_ite_fair_count_le {n : ℕ} (g : Fin n → Bool) (r : Fin n → I) (k : ℕ) :
    ((pi fun i => if g i then coin ⟨1 / 2, by norm_num, by norm_num⟩ else coin (r i)).toOuterMeasure
        {x | (Finset.univ.filter fun i => x i = true).card = k}).toReal ≤
      1 / Real.sqrt (weight g + 1 : ℝ) := by
  let T := {i : Fin n // g i = true}
  let S := {i : Fin n // ¬ g i = true}
  let e := Equiv.piEquivPiSubtypeProd (fun i : Fin n => g i = true) (fun _ => Bool)
  rw [toOuterMeasure_apply_toReal, ← e.symm.sum_comp, Fintype.sum_prod_type_right]
  refine (Finset.sum_le_sum (g := fun b : S → Bool =>
      (∏ i : S, (coin (r i) (b i)).toReal) * (1 / Real.sqrt (weight g + 1 : ℝ)))
      fun b _ => ?_).trans_eq (by
    rw [← Finset.sum_mul, ← Fintype.prod_sum fun (i : S) (c : Bool) => (coin (r i) c).toReal,
      Finset.prod_eq_one fun i _ => by simpa only [Fintype.sum_bool] using sum_toReal (coin (r i)),
      one_mul])
  refine le_trans (le_of_eq (b := (∏ i : S, (coin (r i) (b i)).toReal) *
      bernoulliAverage (1 / 2) (fun f : T → Bool =>
        if weight f + weight b = k then (1 : ℝ) else 0)) ?_) ?_
  · rw [bernoulliAverage, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hcard : (Finset.univ.filter fun i => e.symm (f, b) i = true).card =
        weight f + weight b := by
      rw [weight, weight, Finset.card_filter, Finset.card_filter, Finset.card_filter,
        ← Fintype.sum_subtype_add_sum_subtype (fun i : Fin n => g i = true)]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun i _ => by simp only [e, Equiv.piEquivPiSubtypeProd_symm_apply,
          dite_eq_left i.property, Subtype.coe_eta])
        (Finset.sum_congr rfl fun i _ => by simp only [e, Equiv.piEquivPiSubtypeProd_symm_apply,
          dite_eq_right i.property, Subtype.coe_eta])
    have hprod : ((pi fun i => if g i then coin ⟨1 / 2, by norm_num, by norm_num⟩
          else coin (r i)) (e.symm (f, b))).toReal =
        (∏ i : S, (coin (r i) (b i)).toReal) * bernoulliWeight (1 / 2) f := by
      rw [pi_apply, ENNReal.toReal_prod,
        ← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin n => g i = true), mul_comm]
      exact congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun i _ => by simp only [e, Equiv.piEquivPiSubtypeProd_symm_apply,
          Subtype.coe_eta, Bool.eq_false_iff.mpr i.property, Bool.false_eq_true,
          ↓reduceIte, ↓reduceDIte])
        (Finset.prod_congr rfl fun i _ => by simp only [e, Equiv.piEquivPiSubtypeProd_symm_apply,
          Subtype.coe_eta, i.property, ↓reduceIte, ↓reduceDIte, coin_apply_toReal])
    simp only [Set.mem_ofPred_eq, hcard, hprod]
    split_ifs <;> ring
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
  let c (m : ℕ) : ℝ := ((weight g).choose m : ℝ) * (1 / 2) ^ m * (1 - 1 / 2) ^ (weight g - m)
  rw [bernoulliAverage_comp_weight (1 / 2) (fun m => if m + weight b = k then (1 : ℝ) else 0),
    Fintype.card_subtype, ← weight,
    Finset.sum_congr rfl fun m _ => show c m * (if m + weight b = k then (1 : ℝ) else 0) =
      if m = k - weight b then (if m + weight b = k then c m else 0) else 0 by
      split_ifs <;> first | omega | ring,
    Finset.sum_ite_eq']
  refine (show _ ≤ c (k - weight b) by split_ifs <;> first | exact le_rfl | positivity).trans ?_
  simpa only [c, poissonBinomial_replicate_apply_toReal] using
    poissonBinomial_replicate_half_le (weight g) (k - weight b)

/-- **Point-mass anticoncentration for independent bounded-bias Bernoulli sums:** if
`ν : Fin n → PMF Bool` satisfies `a ≤ (ν i true).toReal ≤ 1 - a` for `0 < a ≤ 1 / 2`, then the
count of `true` coordinates under `PMF.pi ν` hits any fixed integer `k : ℕ` with probability at
most `1 / √(2 * a * (n + 1))`. -/
theorem pi_bool_count_eq_le {n : ℕ} (ν : Fin n → PMF Bool) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a ≤ 1 / 2) (hlo : ∀ i, a ≤ (ν i true).toReal)
    (hhi : ∀ i, (ν i true).toReal ≤ 1 - a) (k : ℕ) :
    ((pi ν).toOuterMeasure {x | (Finset.univ.filter fun i => x i = true).card = k}).toReal ≤
      1 / Real.sqrt (2 * a * (n + 1 : ℝ)) := by
  let q : I := ⟨2 * a, by linarith, by linarith⟩
  choose r hr using fun i => bernoulli_eq_fair_mixture (ν i) ha0 ha1 (hlo i) (hhi i)
  have hstep1 :
      ((pi ν).toOuterMeasure {x | (Finset.univ.filter fun i => x i = true).card = k}).toReal ≤
        expect (iid (coin q) n) fun g => 1 / Real.sqrt (weight g + 1 : ℝ) := by
    rw [congrArg pi (funext hr), pi_bind, ← iid_eq_pi, toOuterMeasure_bind_toReal, expect]
    exact Finset.sum_le_sum fun g _ =>
      mul_le_mul_of_nonneg_left (pi_ite_fair_count_le g r k) ENNReal.toReal_nonneg
  have hsq_exp : expect (iid (coin q) n) (fun g => 1 / (weight g + 1 : ℝ)) ≤
      1 / ((n + 1 : ℝ) * (2 * a)) := by
    rw [show expect (iid (coin q) n) (fun g => 1 / (weight g + 1 : ℝ)) =
        bernoulliAverage (2 * a) (fun g : Fin n → Bool => 1 / (weight g + 1 : ℝ)) from
        Finset.sum_congr rfl fun g _ => by
          simp only [iid_apply, ENNReal.toReal_prod, coin_apply_toReal, bernoulliWeight, q],
      bernoulliAverage_comp_weight (2 * a) (fun m : ℕ => 1 / (m + 1 : ℝ)), Fintype.card_fin,
      le_div_iff₀ (by positivity : (0 : ℝ) < (n + 1 : ℝ) * (2 * a)), Finset.sum_mul,
      Finset.sum_congr rfl fun m _ => show (n.choose m : ℝ) * (2 * a) ^ m *
          (1 - 2 * a) ^ (n - m) * (1 / (m + 1 : ℝ)) * ((n + 1 : ℝ) * (2 * a)) = (2 * a) ^ (m + 1) *
          (1 - 2 * a) ^ (n + 1 - (m + 1)) * ((n + 1).choose (m + 1) : ℝ) by
        have hch : ((n + 1).choose (m + 1) : ℝ) * (m + 1 : ℝ) = (n + 1 : ℝ) * (n.choose m : ℝ) := by
          exact_mod_cast (Nat.add_one_mul_choose_eq n m).symm
        rw [Nat.succ_sub_succ_eq_sub, pow_succ]
        field_simp
        linear_combination (1 - 2 * a) ^ (n - m) * (-hch)]
    have hbinom := (add_pow (2 * a) (1 - 2 * a) (n + 1)).symm
    rw [add_sub_cancel, one_pow, Finset.sum_range_succ'] at hbinom
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero,
      one_mul] at hbinom
    linarith [pow_nonneg (show (0 : ℝ) ≤ 1 - 2 * a by linarith) (n + 1)]
  rw [show (1 : ℝ) / Real.sqrt (2 * a * (n + 1 : ℝ)) = Real.sqrt (1 / ((n + 1 : ℝ) * (2 * a))) by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, mul_comm]]
  refine hstep1.trans (Real.le_sqrt_of_sq_le ((sq_expect_le_expect_sq _ _).trans
    ((le_of_eq (Finset.sum_congr rfl fun g _ => ?_)).trans hsq_exp)))
  simp only [one_div, inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (weight g : ℝ) + 1)]

/-- **Interval anticoncentration for independent bounded-bias Bernoulli sums:** if
`ν : Fin n → PMF Bool` satisfies `a ≤ (ν i true).toReal ≤ 1 - a` for `0 < a ≤ 1 / 2`, then for
every center `c : ℝ` and radius `0 ≤ r`, the count of `true` coordinates under `PMF.pi ν` falls
within distance `r` of `c` with probability at most `(2 * r + 1) / √(2 * a * (n + 1))`. -/
theorem pi_bool_count_abs_sub_le {n : ℕ} (ν : Fin n → PMF Bool) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a ≤ 1 / 2) (hlo : ∀ i, a ≤ (ν i true).toReal)
    (hhi : ∀ i, (ν i true).toReal ≤ 1 - a) (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ((pi ν).toOuterMeasure
      {x | |((Finset.univ.filter fun i => x i = true).card : ℝ) - c| ≤ r}).toReal ≤
      (2 * r + 1) / Real.sqrt (2 * a * (n + 1 : ℝ)) := by
  classical
  set K : Finset ℕ := (range (n + 1)).filter fun k => |(k : ℝ) - c| ≤ r
  have hKcard : (K.card : ℝ) ≤ 2 * r + 1 := by
    rcases K.eq_empty_or_nonempty with hE | hNE
    · rw [hE, Finset.card_empty, Nat.cast_zero]
      linarith
    · let lo := K.min' hNE
      let hi := K.max' hNE
      have hle : lo ≤ hi := Finset.min'_le K hi (Finset.max'_mem K hNE)
      have hcard : K.card ≤ hi - lo + 1 := by
        have h1 := Finset.card_le_card (s := K) (t := Finset.Icc lo hi) fun k hk =>
          Finset.mem_Icc.mpr ⟨Finset.min'_le K k hk, Finset.le_max' K k hk⟩
        rw [Nat.card_Icc] at h1
        omega
      have hlo_ge : c - r ≤ (lo : ℝ) := by
        linarith [(abs_le.mp (Finset.mem_filter.mp (Finset.min'_mem K hNE)).2).1]
      have hhi_le : (hi : ℝ) ≤ c + r := by
        linarith [(abs_le.mp (Finset.mem_filter.mp (Finset.max'_mem K hNE)).2).2]
      have hcardR : (K.card : ℝ) ≤ ((hi - lo : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
      rw [Nat.cast_sub hle] at hcardR
      linarith
  have hdecomp :
      ((pi ν).toOuterMeasure
        {x | |((Finset.univ.filter fun i => x i = true).card : ℝ) - c| ≤ r}).toReal =
      ∑ k ∈ K, ((pi ν).toOuterMeasure
        {x | (Finset.univ.filter fun i => x i = true).card = k}).toReal := by
    rw [toOuterMeasure_apply_toReal]
    have hfib := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (g := fun x : Fin n → Bool => (Finset.univ.filter fun i => x i = true).card)
      (t := range (n + 1))
      (f := fun x => if x ∈ {x : Fin n → Bool |
          |((Finset.univ.filter fun i => x i = true).card : ℝ) - c| ≤ r}
        then (pi ν x).toReal else 0)
      (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        simpa only [Finset.card_fin] using
          Finset.card_filter_le Finset.univ (fun i : Fin n => x i = true))))).symm
    rw [hfib]
    dsimp only [K]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : |(k : ℝ) - c| ≤ r
    · rw [ite_eq_left hk, toOuterMeasure_apply_toReal]
      simp only [Set.mem_ofPred_eq]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : (Finset.univ.filter fun i => x i = true).card = k
      · simp only [hx, hk, ↓reduceIte]
      · simp only [hx, ↓reduceIte]
    · rw [ite_eq_right hk]
      exact Finset.sum_eq_zero fun x hx => by
        simp only [Set.mem_ofPred_eq, (Finset.mem_filter.mp hx).2, hk, ↓reduceIte]
  rw [hdecomp]
  calc ∑ k ∈ K, ((pi ν).toOuterMeasure
          {x | (Finset.univ.filter fun i => x i = true).card = k}).toReal
      ≤ ∑ _k ∈ K, (1 / Real.sqrt (2 * a * (n + 1 : ℝ))) :=
        Finset.sum_le_sum fun k _ => pi_bool_count_eq_le ν ha0 ha1 hlo hhi k
    _ = (K.card : ℝ) / Real.sqrt (2 * a * (n + 1 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ (2 * r + 1) / Real.sqrt (2 * a * (n + 1 : ℝ)) :=
        div_le_div_of_nonneg_right hKcard (Real.sqrt_nonneg _)

end Cslib.Probability.PMF
