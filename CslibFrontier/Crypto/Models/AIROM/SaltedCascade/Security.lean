/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Models.AIROM.SaltedCascade.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedCascade.Coupling
import CslibFrontier.Foundations.Analysis.SpecialFunctions.CeilSqrtBalance
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Variable-Length Cascade / NMAC PRF Bounds in `BF-ROM` and `AI-ROM`

Combines `OuterStage.bfrom_saltedCascade_outer_le` and `Coupling.bfrom_saltedCascade_inner_le` to
prove concrete `(P, T)`-`BF-ROM`, general and balanced square-root `(S, T)`-`AI-ROM`, and
asymptotic `Negligible` PRF bounds for the salted variable-length Cascade / NMAC PRF.
-/

namespace Cslib.Crypto.AIROM.SaltedCascade

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Combined `BF-ROM` and `AI-ROM` Bounds -/

/-- **BF-ROM Salted Cascade / NMAC PRF Bound.** Against any `P`-bit-fixing oracle `O`, every
adaptive `q`-query adversary submitting block lists of length at most `L` and making at most `T`
random-oracle queries per round distinguishes `nmacEval` from a uniform random function on
`BlockMsg M L -> K` with advantage at most
`(q * L + 2) * P / (|Salt| * |K|) +
  ((q * L + 2) * ((q + 1) * T) + q * L + (q * L + 1).choose 2) / |K|`. -/
public theorem bfrom_saltedCascade_le {Salt K M State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M]
    {P L q T : ℕ} (O : BitFixingOracle (OracleDom Salt K M) K P)
    (B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedCascadeRealExp L q) B)
      (bfromGame O (saltedCascadeIdealExp L q) B) : ℝ) ≤
      ((q * L + 2 : ℕ) : ℝ) * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q * L + 2) * ((q + 1) * T) + q * L + (q * L + 1).choose 2 : ℕ) : ℝ) /
          (Fintype.card K : ℝ) := by
  have h1 := bfrom_saltedCascade_outer_le (L := L) (q := q) O B hB
  have h2 := bfrom_saltedCascade_inner_le (L := L) (q := q) O B hB
  have htri : (Game.advantage (bfromGame O (saltedCascadeRealExp L q) B)
      (bfromGame O (saltedCascadeIdealExp L q) B) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T + q * L : ℕ) : ℝ) / (Fintype.card K : ℝ)) +
      (((q * L + 1 : ℕ) : ℝ) * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q * L + 1) * ((q + 1) * T) + (q * L + 1).choose 2 : ℕ) : ℝ) /
          (Fintype.card K : ℝ)) := by
    game_trans using [h1, h2]
  refine htri.trans_eq ?_
  push_cast
  ring

/-- **AI-ROM Salted Cascade / NMAC PRF Bound (general `P >= 1`).** For every `(S, T)`-`AI-ROM`
adversary `A`, every `P >= 1`, and every `slack > 0`, lifts `bfrom_saltedCascade_le` through
`airom_to_bfrom_distinguish_of_le`. -/
public theorem airom_saltedCascade_le {Salt K M State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M]
    {S L q T P : ℕ}
    (A : AIROMAdversary (OracleDom Salt K M) K S
      (Salt × Option (State × K)) ((List M × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedCascadeRealGame L q A) (saltedCascadeIdealGame L q A) : ℝ) ≤
      ((q * L + 2 : ℕ) : ℝ) * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q * L + 2) * ((q + 1) * T) + q * L + (q * L + 1).choose 2 : ℕ) : ℝ) /
          (Fintype.card K : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q * (L + 1) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedCascadeRealExp L q) (saltedCascadeIdealExp L q)
    (fun _ hB => isQueryBounded_saltedCascadeRealExp hB)
    (fun _ hB => (isQueryBounded_saltedCascadeIdealExp hB).mono (Nat.le_add_right _ _))
    A hA hP hslack fun O σ => bfrom_saltedCascade_le O (A.online σ) (hA.online_bounded σ)

private theorem airom_saltedCascade_eq_zero_of_queries_zero {Salt K M State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M]
    {S L : ℕ}
    (A : AIROMAdversary (OracleDom Salt K M) K S
      (Salt × Option (State × K)) ((List M × State) ⊕ Bool)) :
    (Game.advantage (saltedCascadeRealGame L 0 A) (saltedCascadeIdealGame L 0 A) : ℝ) = 0 := by
  simp only [saltedCascadeRealGame, saltedCascadeIdealGame, airomGame, Game.coe_advantage,
    Game.coe_succProbability, Probability.PMF.bind_apply_toReal]
  have heq (H : OracleDom Salt K M → K) :
      Pr[(saltedCascadeRealExp L 0 (A.online (A.preprocess H))).run fun x => pure (H x)] =
        Pr[(saltedCascadeIdealExp L 0 (A.online (A.preprocess H))).run fun x => pure (H x)] := by
    have hz := congrArg NNReal.toReal
      (saltedCascade_advantage_eq_zero_of_queries_zero (PMF.pure H) L (A.online (A.preprocess H)))
    rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
      NNReal.coe_zero, abs_eq_zero, sub_eq_zero] at hz
    simpa [evalAgainstOracle] using hz
  simp_rw [heq, sub_self, abs_zero]

/-- **AI-ROM Salted Cascade / NMAC PRF Bound (balanced square-root form).** Optimizes `P` over
`Nat` to balance the bit-fixing and presampling terms, valid unconditionally for all `S, L, q, T`
and `slack > 0`. -/
public theorem airom_saltedCascade_sqrt_le {Salt K M State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M]
    {S L q T : ℕ}
    (A : AIROMAdversary (OracleDom Salt K M) K S
      (Salt × Option (State × K)) ((List M × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedCascadeRealGame L q A) (saltedCascadeIdealGame L q A) : ℝ) ≤
      2 * Real.sqrt (2 * Real.log 2 * ((S : ℝ) + slack) *
          (((q + 1) * T + q * (L + 1) : ℕ) : ℝ) * ((q * L + 2 : ℕ) : ℝ) /
          ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))) +
        ((q * L + 2 : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q * L + 2) * ((q + 1) * T) + q * L + (q * L + 1).choose 2 : ℕ) : ℝ) /
          (Fintype.card K : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  by_cases hq : q = 0
  · subst hq
    rw [airom_saltedCascade_eq_zero_of_queries_zero A]
    positivity
  · have hTexp_pos : (0 : ℝ) < (((q + 1) * T + q * (L + 1) : ℕ) : ℝ) := by
      have hpos : 0 < (q + 1) * T + q * (L + 1) := by
        exact lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero hq) (Nat.succ_pos L))
          (Nat.le_add_left _ _)
      exact_mod_cast hpos
    have hN_pos : (0 : ℝ) < (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ) := by
      exact_mod_cast Nat.mul_pos (Fintype.card_pos (α := Salt)) (Fintype.card_pos (α := K))
    set aC : ℝ := ((q * L + 2 : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))
    set bC : ℝ := 2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q * (L + 1) : ℕ) : ℝ)
    have haC_pos : 0 < aC := div_pos (by positivity) hN_pos
    have hbC_pos : 0 < bC := mul_pos (mul_pos (mul_pos two_pos (Real.log_pos (by norm_num)))
      (by positivity)) hTexp_pos
    obtain ⟨hP, hbal⟩ := Cslib.ForMathlib.Real.balance_ceil_sqrt haC_pos hbC_pos
    have hb := airom_saltedCascade_le (L := L) (q := q) A hA hP hslack
    have hprod : aC * bC =
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q * (L + 1) : ℕ) : ℝ) *
          ((q * L + 2 : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) := by
      dsimp only [aC, bC]
      ring
    rw [show ((q * L + 2 : ℕ) : ℝ) * (⌈Real.sqrt (bC / aC)⌉₊ : ℝ) /
        ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) = aC * ⌈Real.sqrt (bC / aC)⌉₊ by
      dsimp only [aC]
      ring] at hb
    rw [← hprod]
    linarith

private theorem saltedCascade_step_bound_le {Salt K : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    {S q T L n : ℕ} (hKn : 2 ^ n ≤ Fintype.card K) :
    let tExp := (q + 1) * T + q * (L + 1)
    let cFac := q * L + 2
    let polyA := 2 * tExp * cFac
    let polyC := 2 * (n + 1) * tExp * cFac
    let polyB := cFac + cFac * ((q + 1) * T) + q * L + (q * L + 1) * (q * L + 1)
    2 * Real.sqrt (2 * Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (tExp : ℝ) * (cFac : ℝ) /
        ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))) +
      (cFac : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
      ((cFac * ((q + 1) * T) + q * L + (q * L + 1).choose 2 : ℕ) : ℝ) / (Fintype.card K : ℝ) +
      (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) ≤
      2 * Real.sqrt ((polyA : ℝ) * ((S : ℝ) /
          ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))) +
        (polyC : ℝ) / (2 : ℝ) ^ n) +
      (polyB : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
  intro tExp cFac polyA polyC polyB
  have hSalt1 : (1 : ℝ) ≤ Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hK' : (2 : ℝ) ^ n ≤ Fintype.card K := by exact_mod_cast hKn
  have hN' : (2 : ℝ) ^ n ≤ (Fintype.card Salt : ℝ) * Fintype.card K := by nlinarith
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have hrad : 2 * Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (tExp : ℝ) * (cFac : ℝ) /
      ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) ≤
      (polyA : ℝ) * ((S : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))) +
        (polyC : ℝ) / (2 : ℝ) ^ n := by
    calc _ ≤ 2 * 1 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (tExp : ℝ) * (cFac : ℝ) /
            ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) := by gcongr
      _ = (polyA : ℝ) * ((S : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))) +
            (polyC : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) := by
            dsimp only [polyA, polyC]
            push_cast
            ring
      _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity) hN')
  have hchoose : (q * L + 1).choose 2 ≤ (q * L + 1) * (q * L + 1) := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hrem : (cFac : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
      ((cFac * ((q + 1) * T) + q * L + (q * L + 1).choose 2 : ℕ) : ℝ) / (Fintype.card K : ℝ) ≤
      (polyB : ℝ) / (2 : ℝ) ^ n := by
    calc _ ≤ (cFac : ℝ) / (2 : ℝ) ^ n +
            ((cFac * ((q + 1) * T) + q * L + (q * L + 1).choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
          gcongr
      _ = ((cFac + (cFac * ((q + 1) * T) + q * L + (q * L + 1).choose 2) : ℕ) : ℝ) /
            (2 : ℝ) ^ n := by
          rw [← add_div]
          push_cast [cFac]
          ring
      _ ≤ (polyB : ℝ) / (2 : ℝ) ^ n := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hle : cFac + (cFac * ((q + 1) * T) + q * L + (q * L + 1).choose 2) ≤ polyB := by
            dsimp only [polyB]
            omega
          exact_mod_cast hle
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
  linarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) (by norm_num : (0 : ℝ) ≤ 2)]

/-- **Asymptotic `AI-ROM` Salted Cascade / NMAC PRF Security.** For polynomially bounded
`(q, T, L)`, arbitrary advice schedule `S` with `Negligible (fun n => S n / (|Salt n| * |K n|))`,
and eventually `2 ^ n <= |K n|` (no separate `|Salt n|` assumption is needed), every
`(S n, T n)`-`AI-ROM` adversary family has negligible distinguishing advantage. -/
public theorem negligible_airom_saltedCascade
    {Salt K M State : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    {S q T L : ℕ → ℕ}
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T) (hL : PolynomiallyBounded L)
    (hSaltK : Negligible (fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (A : ∀ n, AIROMAdversary (OracleDom (Salt n) (K n) (M n)) (K n) (S n)
      (Salt n × Option (State n × K n)) ((List (M n) × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage
      (saltedCascadeRealGame (L n) (q n) (A n))
      (saltedCascadeIdealGame (L n) (q n) (A n))) := by
  let tExp : ℕ → ℕ := fun n => (q n + 1) * T n + q n * (L n + 1)
  let cFac : ℕ → ℕ := fun n => q n * L n + 2
  let polyA : ℕ → ℕ := fun n => 2 * tExp n * cFac n
  let polyC : ℕ → ℕ := fun n => 2 * (n + 1) * tExp n * cFac n
  let polyB : ℕ → ℕ := fun n =>
    cFac n + cFac n * ((q n + 1) * T n) + q n * L n + (q n * L n + 1) * (q n * L n + 1)
  have htExp : PolynomiallyBounded tExp :=
    ((hq.add (.const 1)).mul hT).add (hq.mul (hL.add (.const 1)))
  have hcFac : PolynomiallyBounded cFac := (hq.mul hL).add (.const 2)
  have hpolyA : PolynomiallyBounded polyA := ((PolynomiallyBounded.const 2).mul htExp).mul hcFac
  have hpolyC : PolynomiallyBounded polyC :=
    (((PolynomiallyBounded.const 2).mul (PolynomiallyBounded.id.add (.const 1))).mul htExp).mul
      hcFac
  have hpolyB : PolynomiallyBounded polyB :=
    ((hcFac.add (hcFac.mul ((hq.add (.const 1)).mul hT))).add (hq.mul hL)).add
      (((hq.mul hL).add (.const 1)).mul ((hq.mul hL).add (.const 1)))
  have hrad_neg : Negligible (fun n =>
      (polyA n : ℝ≥0) * ((S n : ℝ≥0) /
          ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))) +
        (polyC n : ℝ≥0) / (2 : ℝ≥0) ^ n) :=
    (hSaltK.polynomiallyBounded_mul hpolyA).add (by negligible)
  have hbound_neg : Negligible (fun n =>
      2 * NNReal.sqrt ((polyA n : ℝ≥0) * ((S n : ℝ≥0) /
          ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))) +
        (polyC n : ℝ≥0) / (2 : ℝ≥0) ^ n) +
      (polyB n : ℝ≥0) / (2 : ℝ≥0) ^ n + ((2 : ℝ≥0) ^ (n + 1))⁻¹) :=
    (((hrad_neg.sqrt).const_mul 2).add (by negligible)).add (by negligible)
  refine negligible_of_eventually_le hbound_neg ?_
  filter_upwards [hK] with n hKn
  have hb := (airom_saltedCascade_sqrt_le (L := L n) (q := q n) (A n) (hA n)
    (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)).trans (saltedCascade_step_bound_le hKn)
  have hsqrt (x : ℝ≥0) : ((NNReal.sqrt x : ℝ≥0) : ℝ) = Real.sqrt (x : ℝ) := by
    rw [← Real.sqrt_sq (NNReal.coe_nonneg (NNReal.sqrt x)), ← NNReal.coe_pow, NNReal.sq_sqrt]
  rw [← NNReal.coe_le_coe]
  push_cast [hsqrt]
  exact hb

end Cslib.Crypto.AIROM.SaltedCascade
