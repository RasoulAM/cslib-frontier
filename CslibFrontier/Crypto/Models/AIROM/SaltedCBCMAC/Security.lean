/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedCBCMAC.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedCBCMAC.BlindPrf
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Foundations.Data.Nat.Choose.Two
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# PRF Security of Salted Domain-Separated CBC-MAC in `BF-ROM` and `AI-ROM`

This module proves concrete `(P, T)`-`BF-ROM` bounds, concrete `(S, T)`-`AI-ROM` bounds (both
general `(P, slack)` and balanced square-root forms), and sharp asymptotic `Negligible` lifts
(using `Cslib.Crypto.Negligible.sqrt`) for adaptive `q`-query PRF security of salted
domain-separated CBC-MAC (EMAC).

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedCBCMAC_prf_le`: concrete `(P, T)`-`BF-ROM` PRF advantage bound
  `P / (|Salt| * |K|) + ((q + 1) * T) / |K| + q.choose 2 * 3 * L ^ 2 / 2 ^ m`.
* `Cslib.Crypto.AIROM.airom_saltedCBCMAC_prf_le`,
  `Cslib.Crypto.AIROM.airom_saltedCBCMAC_prf_le_sqrt`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedCBCMAC_prf`: concrete and asymptotic `AI-ROM` PRF
  bounds.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

private local instance (priority := low) instFintypeArrow {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] : Fintype (α → β) :=
  @Pi.instFintype α (fun _ => β) _ _ (fun _ => inferInstance)

section PrfBounds

variable {Salt K State : Type} {L m : ℕ}

/-- **BF-ROM Salted CBC-MAC PRF Bound.** Against any `P`-bit-fixing oracle `O` on
`Salt x K x (Bool x BitString m) -> BitString m`, every adaptive `q`-query distinguisher making at
most `T` random-oracle queries per round has PRF advantage at most
`P / (|Salt| * |K|) + ((q + 1) * T) / |K| + q.choose 2 * 3 * L ^ 2 / 2 ^ m`. -/
public theorem bfrom_saltedCBCMAC_prf_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    {P q T : ℕ} (O : BitFixingOracle (SaltedCBCMACDomain Salt K m) (BitString m) P)
    (B : SaltedCBCMACPrfOnline Salt K State L m) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedCBCMACPrfRealExp q) B)
      (bfromGame O (saltedCBCMACPrfIdealExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q.choose 2 : ℕ) : ℝ) * (3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ) := by
  have hK_ne : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := K)
  have hr : (Game.succProbability (bfromGame O (saltedCBCMACPrfRealExp q) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H : SaltedCBCMACDomain Salt K m → BitString m, (O.toPMF H).toReal *
          Pr[(saltedCBCMACPrfRealLoop a k B q [] none).run fun x => pure (H x)] := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    simp_rw [saltedCBCMACPrfRealExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div,
      div_eq_inv_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have hi : (Game.succProbability (bfromGame O (saltedCBCMACPrfIdealExp q) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ _k : K,
        ∑ H : SaltedCBCMACDomain Salt K m → BitString m, (O.toPMF H).toReal *
          Pr[(saltedCBCMACPrfIdealLoop a B q [] none).run fun x => pure (H x)] := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    simp_rw [saltedCBCMACPrfIdealExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div,
      div_eq_inv_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      inv_mul_cancel_left₀ hK_ne, Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring)
  rw [Game.coe_advantage, hr, hi, ← mul_sub, ← Finset.sum_sub_distrib]
  refine (congrArg abs (congrArg _ (Finset.sum_congr rfl fun _ _ => by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring)))).trans_le
    (bfrom_saltedCBCMAC_prf_slice_le O B hB)

/-- **AI-ROM Salted CBC-MAC PRF Bound (general `(P, slack)` form).** -/
public theorem airom_saltedCBCMAC_prf_le
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    {S q T P : ℕ} (A : SaltedCBCMACPrfAdversary Salt K State L m S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    let T_exp : ℕ := (q + 1) * T + q * (L + 1)
    (Game.advantage (saltedCBCMACPrfRealGame q A) (saltedCBCMACPrfIdealGame q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q.choose 2 : ℕ) : ℝ) * (3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  classical
  have h1 := airom_to_bfrom_distinguish_of_le (saltedCBCMACPrfRealExp q)
    (saltedCBCMACPrfIdealExp q)
    (fun _ hB => isQueryBounded_saltedCBCMACPrfRealExp hB)
    (fun _ hB => (isQueryBounded_saltedCBCMACPrfIdealExp hB).mono (Nat.le_add_right _ _))
    A hA hP hslack fun O σ => bfrom_saltedCBCMAC_prf_le O (A.online σ) (hA.online_bounded σ)
  simpa only [saltedCBCMACPrfRealGame, saltedCBCMACPrfIdealGame] using h1

/-- **Balanced Square-Root `AI-ROM` Salted CBC-MAC PRF Bound.** -/
public theorem airom_saltedCBCMAC_prf_le_sqrt
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    {S q T : ℕ} (A : SaltedCBCMACPrfAdversary Salt K State L m S)
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let T_exp : ℕ := (q + 1) * T + q * (L + 1)
    let SK : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)
    (Game.advantage (saltedCBCMACPrfRealGame q A) (saltedCBCMACPrfIdealGame q A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * (T_exp : ℝ) / SK) +
        1 / SK + (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q.choose 2 : ℕ) : ℝ) * (3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  classical
  have h := airom_sqrt_of_exp_le
    (adv := (Game.advantage (saltedCBCMACPrfRealGame q A) (saltedCBCMACPrfIdealGame q A) : ℝ))
    (SK := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))
    (num := ((S : ℝ) + slack) * (((q + 1) * T + q * (L + 1) : ℕ) : ℝ))
    (rest := (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
      ((q.choose 2 : ℕ) : ℝ) * (3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ))
    (slack := slack) (by positivity) (by positivity) fun P hP => by
      have hp := airom_to_bfrom_distinguish_exp_of_le (saltedCBCMACPrfRealExp q)
        (saltedCBCMACPrfIdealExp q)
        (fun _ hB => isQueryBounded_saltedCBCMACPrfRealExp hB)
        (fun _ hB => (isQueryBounded_saltedCBCMACPrfIdealExp hB).mono (Nat.le_add_right _ _))
        A hA hP hslack fun O σ => bfrom_saltedCBCMAC_prf_le O (A.online σ) (hA.online_bounded σ)
      rw [mul_assoc (Real.log 2)] at hp
      simpa only [saltedCBCMACPrfRealGame, saltedCBCMACPrfIdealGame] using
        (by linarith [hp] : (Game.advantage (airomGame (saltedCBCMACPrfRealExp q) A)
          (airomGame (saltedCBCMACPrfIdealExp q) A) : ℝ) ≤ _)
  linarith [h]

private theorem prf_negl_step {Salt K State : Type} [Fintype Salt] [Nonempty Salt]
    [Fintype K] [Nonempty K] {S q T L m n : ℕ}
    (hSKn : (S + n + 1) * 2 ^ n ≤ Fintype.card Salt * Fintype.card K)
    (hKn : 2 ^ n ≤ Fintype.card K) (hmn : n ≤ m)
    (A : SaltedCBCMACPrfAdversary Salt K State L m S) (hA : A.IsQueryBounded T) :
    let Texp := (q + 1) * T + q * (L + 1)
    let poly : ℕ := 1 + (q + 1) * T + q.choose 2 * (3 * L ^ 2)
    let rad : ℝ≥0 := (Texp : ℝ≥0) / (2 : ℝ≥0) ^ n
    (Game.advantage (saltedCBCMACPrfRealGame q A) (saltedCBCMACPrfIdealGame q A) : ℝ) ≤
      ((3 * NNReal.sqrt rad + ((poly : ℝ≥0) / (2 : ℝ≥0) ^ n +
        ((2 : ℝ≥0) ^ (n + 1))⁻¹) : ℝ≥0) : ℝ) := by
  intro Texp poly rad
  have hb := airom_saltedCBCMAC_prf_le_sqrt (q := q) A hA
    (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))
  dsimp only at hb
  have hlog : 1 + 2 * Real.log 2 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have hSK' : ((S + (n + 1) : ℕ) : ℝ) * (2 : ℝ) ^ n ≤
      (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ) := by
    rw [add_assoc] at hSKn
    exact_mod_cast hSKn
  have hSK2 : (2 : ℝ) ^ n ≤ (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ) := by
    nlinarith [show (1 : ℝ) ≤ ((S + (n + 1) : ℕ) : ℝ) by
        exact_mod_cast (by omega : 1 ≤ S + (n + 1)),
      show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity]
  have hK' : (2 : ℝ) ^ n ≤ (Fintype.card K : ℝ) := by exact_mod_cast hKn
  have hm' : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hmn
  have hrad_le : ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp : ℝ) /
      ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) ≤ (rad : ℝ) := by
    dsimp only [rad]
    push_cast at hSK' ⊢
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0 : ℝ) ≤ (Texp : ℝ) by positivity]
  have hsq : Real.sqrt (rad : ℝ) = (NNReal.sqrt rad : ℝ) :=
    (Real.sqrt_eq_iff_eq_sq (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).mpr
      (by exact_mod_cast (NNReal.sq_sqrt rad).symm)
  have ht_sq := mul_le_mul hlog (Real.sqrt_le_sqrt hrad_le) (Real.sqrt_nonneg _) (by norm_num)
  rw [hsq] at ht_sq
  have ht1 : 1 / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) ≤ 1 / (2 : ℝ) ^ n := by gcongr
  have ht2 : (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) ≤
      (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ n := by gcongr
  have ht3 : ((q.choose 2 : ℕ) : ℝ) * (3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ) ≤
      ((q.choose 2 * (3 * L ^ 2) : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    push_cast
    gcongr
  rw [show (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) = ((2 : ℝ) ^ (n + 1))⁻¹ by
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]] at hb
  have hsum : 1 / (2 : ℝ) ^ n + (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ n +
      ((q.choose 2 * (3 * L ^ 2) : ℕ) : ℝ) / (2 : ℝ) ^ n = (poly : ℝ) / (2 : ℝ) ^ n := by
    dsimp only [poly]
    push_cast
    ring
  have hrhs : ((3 * NNReal.sqrt rad + ((poly : ℝ≥0) / (2 : ℝ≥0) ^ n +
      ((2 : ℝ≥0) ^ (n + 1))⁻¹) : ℝ≥0) : ℝ) =
      3 * (NNReal.sqrt rad : ℝ) + ((poly : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹) := by
    push_cast
    ring
  rw [hrhs]
  dsimp only [Texp] at ht_sq
  linarith [hb, ht_sq, ht1, ht2, ht3, hsum]

/-- **Asymptotic `AI-ROM` Salted CBC-MAC PRF Security.** Uses the balanced square-root bound and
`Cslib.Crypto.Negligible.sqrt` directly. -/
public theorem negligible_airom_saltedCBCMAC_prf
    {Salt K State : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    {S q T L m : ℕ → ℕ}
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T) (hL : PolynomiallyBounded L)
    (hSK : ∀ᶠ n in Filter.atTop,
      (S n + n + 1) * 2 ^ n ≤ Fintype.card (Salt n) * Fintype.card (K n))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hm : ∀ᶠ n in Filter.atTop, n ≤ m n)
    (A : ∀ n, SaltedCBCMACPrfAdversary (Salt n) (K n) (State n) (L n) (m n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n =>
      Game.advantage (saltedCBCMACPrfRealGame (q n) (A n))
        (saltedCBCMACPrfIdealGame (q n) (A n))) := by
  let Texp : ℕ → ℕ := fun n => (q n + 1) * T n + q n * (L n + 1)
  have hTexp : PolynomiallyBounded Texp :=
    ((hq.add (.const 1)).mul hT).add (hq.mul (hL.add (.const 1)))
  let poly : ℕ → ℕ := fun n => 1 + (q n + 1) * T n + (q n).choose 2 * (3 * (L n) ^ 2)
  have hpoly : PolynomiallyBounded poly :=
    (((PolynomiallyBounded.const 1).add ((hq.add (.const 1)).mul hT)).add
      ((hq.pow 2).mul ((PolynomiallyBounded.const 3).mul (hL.pow 2)))).mono
      (Filter.Eventually.of_forall fun n => by
        dsimp only [poly]
        have hc : (q n).choose 2 ≤ (q n) ^ 2 :=
          (by omega : (q n).choose 2 ≤ 2 * (q n).choose 2).trans
            (Cslib.ForMathlib.Nat.two_mul_choose_two_le (q n))
        gcongr)
  let rad : ℕ → ℝ≥0 := fun n => (Texp n : ℝ≥0) / (2 : ℝ≥0) ^ n
  have hrad_neg : Negligible rad := by negligible
  have hsqrt_neg : Negligible (fun n => 3 * NNReal.sqrt (rad n)) :=
    (Negligible.sqrt hrad_neg).polynomiallyBounded_mul (.const 3)
  have htail_neg : Negligible (fun n =>
      (poly n : ℝ≥0) / (2 : ℝ≥0) ^ n + ((2 : ℝ≥0) ^ (n + 1))⁻¹) := by negligible
  exact negligible_of_eventually_le (hsqrt_neg.add htail_neg) (by
    filter_upwards [hSK, hK, hm] with n hSKn hKn hmn
    rw [← NNReal.coe_le_coe]
    exact prf_negl_step (q := q n) hSKn hKn hmn (A n) (hA n))

end PrfBounds

end Cslib.Crypto.AIROM
