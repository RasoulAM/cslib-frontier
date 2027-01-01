/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDRBG.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedDRBG.Engine
import CslibFrontier.Foundations.Algebra.BigOperators.IteMem
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Random-Oracle DRBG Forward Security in `BF-ROM` and `AI-ROM`

This module formalizes forward-secure `L`-block pseudorandomness for an iterated state-refreshing
Deterministic Random Bit Generator (DRBG) built from a salted random oracle
`H : K x S -> S x Out`, with definitions in `CslibFrontier.Crypto.Models.AIROM.SaltedDRBG.Defs` and
the trace-planting/hitting engine in `CslibFrontier.Crypto.Models.AIROM.SaltedDRBG.Engine`.

## Main definitions

* `Cslib.Crypto.AIROM.saltedDrbgStep`, `Cslib.Crypto.AIROM.saltedDrbg`,
  `Cslib.Crypto.AIROM.saltedDrbgM`: single-step transition, `L`-block iteration, and its monadic
  oracle program.
* `Cslib.Crypto.AIROM.saltedDrbgRealExp`, `Cslib.Crypto.AIROM.saltedDrbgIdealExp`,
  `Cslib.Crypto.AIROM.saltedDrbgRealGame`, `Cslib.Crypto.AIROM.saltedDrbgIdealGame`: forward-secure
  `L`-block pseudorandomness experiments and their `AI-ROM` games.
* `Cslib.Crypto.AIROM.saltedDrbgPrgRealExp`, `Cslib.Crypto.AIROM.saltedDrbgPrgIdealExp`:
  state-hidden `L`-block PRG experiments obtained by discarding `st_L`.
* `Cslib.Crypto.AIROM.unsaltedDrbgAdversary`: zero-RO-query preprocessing distinguisher for the
  unsalted (`K = Unit`) DRBG when `|S -> S x Out| <= 2 ^ S_adv`.

## Main results

* `Cslib.Crypto.AIROM.isQueryBounded_saltedDrbgM`, `Cslib.Crypto.AIROM.run_saltedDrbgM`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedDrbgRealExp`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedDrbgIdealExp`: query bounds and deterministic-oracle
  semantics of the DRBG experiments.
* `Cslib.Crypto.AIROM.bfrom_saltedDrbg_le`: sharp concrete `(P, T)`-`BF-ROM` distinguishing bound
  `L * P / (|K| * |S|) + (L * (L + 1) / 2 + L * T) / |S|` with zero `1 / |Out|` loss.
* `Cslib.Crypto.AIROM.airom_saltedDrbg_le`, `Cslib.Crypto.AIROM.airom_saltedDrbg_le_sqrt`:
  concrete `(S_adv, T)`-`AI-ROM` distinguishing bounds lifted via presampling (with no positivity
  assumption on `slack` in the square-root form).
* `Cslib.Crypto.AIROM.negligible_airom_saltedDrbg`: asymptotic `Negligible` forward-secure
  pseudorandomness for polynomially bounded `(L, T)`, eventual query bound `hA`, and any advice
  schedule `S_adv` eventually satisfying `S_adv n * 2 ^ n <= |K n| * |S n|` and `2 ^ n <= |S n|`.
* `Cslib.Crypto.AIROM.bfrom_saltedDrbg_prg_le`,
  `Cslib.Crypto.AIROM.airom_saltedDrbg_prg_le_sqrt`: state-hidden PRG corollaries.
* `Cslib.Crypto.AIROM.advantage_unsaltedDrbgAdversary_ge`,
  `Cslib.Crypto.AIROM.salted_vs_unsalted_drbg_separation`: unsalted zero-query break and concrete
  separation witness (`>= 1 / 2` unsalted vs `< 1 / 4` salted).
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Main `BF-ROM` and `AI-ROM` Forward-Security Bounds -/

/-- **BF-ROM Salted DRBG Forward-Security Bound.** Against any `P`-bit-fixing oracle `O` on
`K x S -> S x Out`, every `T`-query adversary given `(a, st_L, outs)` distinguishes `L` blocks of
the salted DRBG from independent uniform `(st_L', outs')` with advantage at most
`L * P / (|K| * |S|) + (L * (L + 1) / 2 + L * T) / |S|`. -/
public theorem bfrom_saltedDrbg_le {K S Out : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype Out] [Nonempty Out]
    {P L T : ℕ} (O : BitFixingOracle (K × S) (S × Out) P)
    (B : K × S × (Fin L → Out) → ProbOracleComp (fun _ : K × S => S × Out) Bool)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedDrbgRealExp L) B)
      (bfromGame O (saltedDrbgIdealExp L) B) : ℝ) ≤
      (L : ℝ) * (P : ℝ) / ((Fintype.card K : ℝ) * (Fintype.card S : ℝ)) +
        ((L : ℝ) * ((L : ℝ) + 1) / 2 + (L : ℝ) * (T : ℝ)) / (Fintype.card S : ℝ) := by
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hS : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
  have hbad_sum : ∑ a : K, ((O.fixed.filter fun x => x.1 = a).image Prod.snd).card ≤ P :=
    (Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans_eq
      (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm |>.trans O.card_le
  rw [Game.coe_advantage, bfrom_saltedDrbg_real_eq_avg, bfrom_saltedDrbg_ideal_eq_avg, ← mul_sub,
    abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a _ => bfrom_saltedDrbg_salt_le O B hB a)) (by positivity)).trans ?_
  simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add]
  have hterm1 : (Fintype.card K : ℝ)⁻¹ *
      ((L : ℝ) * (∑ a : K, (((O.fixed.filter fun x => x.1 = a).image Prod.snd).card : ℝ)) /
        (Fintype.card S : ℝ)) ≤
      (L : ℝ) * (P : ℝ) / ((Fintype.card K : ℝ) * (Fintype.card S : ℝ)) := by
    have hcast : (∑ a : K, (((O.fixed.filter fun x => x.1 = a).image Prod.snd).card : ℝ)) ≤ P := by
      exact_mod_cast hbad_sum
    exact (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcast (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) (by positivity)).trans_eq
      (by rw [inv_mul_eq_div, div_div, mul_comm (Fintype.card S : ℝ)])
  have hrest : (Fintype.card K : ℝ)⁻¹ *
      (((L : ℝ) * ((Fintype.card K : ℝ) * (L : ℝ)) + (L : ℝ) * ((Fintype.card K : ℝ) * 1)) / 2 /
        (Fintype.card S : ℝ)) +
      (Fintype.card K : ℝ)⁻¹ * ((L : ℝ) * ((Fintype.card K : ℝ) * (T : ℝ)) /
        (Fintype.card S : ℝ)) =
      ((L : ℝ) * (L : ℝ) + (L : ℝ) * 1) / 2 / (Fintype.card S : ℝ) +
        (L : ℝ) * (T : ℝ) / (Fintype.card S : ℝ) := by
    field_simp [hK.ne', hS.ne']
  linarith

/-- **AI-ROM Salted DRBG Forward-Security Bound.** Every `(S_adv, T)`-`AI-ROM` adversary
distinguishes `L` blocks of the salted DRBG (with final state `st_L` exposed) from independent
uniform `(st_L', outs')` with advantage at most
`L * P / (|K| * |S|) + (L * (L + 1) / 2 + L * T) / |S| +
  2 * log 2 * (S_adv + slack) * (L + T) / P + 2 ^ (-slack)`
for every `P >= 1` and `slack > 0`. -/
public theorem airom_saltedDrbg_le {K S Out : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype Out] [Nonempty Out]
    {S_adv L T P : ℕ}
    (A : AIROMAdversary (K × S) (S × Out) S_adv (K × S × (Fin L → Out)) Bool)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedDrbgRealGame L A) (saltedDrbgIdealGame L A) : ℝ) ≤
      (L : ℝ) * (P : ℝ) / ((Fintype.card K : ℝ) * (Fintype.card S : ℝ)) +
        ((L : ℝ) * ((L : ℝ) + 1) / 2 + (L : ℝ) * (T : ℝ)) / (Fintype.card S : ℝ) +
        2 * Real.log 2 * ((S_adv : ℝ) + slack) * ((L + T : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedDrbgRealExp L) (saltedDrbgIdealExp L)
    (fun _ hB => isQueryBounded_saltedDrbgRealExp hB)
    (fun _ hB => (isQueryBounded_saltedDrbgIdealExp hB).mono (Nat.le_add_left T L))
    A hA hP hslack fun O σ => bfrom_saltedDrbg_le O (A.online σ) (hA.online_bounded σ)

private theorem saltedDrbg_zero_games_eq {K S Out : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype Out] [Nonempty Out] {S_adv : ℕ}
    (A : AIROMAdversary (K × S) (S × Out) S_adv (K × S × (Fin 0 → Out)) Bool) :
    saltedDrbgRealGame 0 A = saltedDrbgIdealGame 0 A := by
  unfold saltedDrbgRealGame saltedDrbgIdealGame airomGame saltedDrbgRealExp saltedDrbgIdealExp
    saltedDrbgM
  refine congrArg ((uniformOracle (K × S) (S × Out)).bind ·) (funext fun H => ?_)
  simp only [run_bind, run_sample, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg ((PMF.uniformOfFintype K).bind ·) (funext fun a =>
    congrArg ((PMF.uniformOfFintype S).bind ·) (funext fun st₀ => ?_))
  rw [show (fun outs : Fin 0 → Out =>
      ProbComp.eval ((A.online (A.preprocess H) (a, st₀, outs)).run fun x => pure (H x))) =
      fun _ => ProbComp.eval ((A.online (A.preprocess H) (a, st₀, Fin.elim0)).run
        fun x => pure (H x)) from
    funext fun outs => by rw [show outs = Fin.elim0 from Subsingleton.elim _ _]]
  exact (PMF.bind_const _ _).symm

private theorem airom_saltedDrbg_le_sqrt_pos {K S Out : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype Out] [Nonempty Out]
    {S_adv L T : ℕ} (hL : L ≠ 0) (hSadv : S_adv ≠ 0)
    (A : AIROMAdversary (K × S) (S × Out) S_adv (K × S × (Fin L → Out)) Bool)
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedDrbgRealGame L A) (saltedDrbgIdealGame L A) : ℝ) ≤
      4 * Real.sqrt ((L : ℝ) * ((S_adv : ℝ) + slack) * ((L + T : ℕ) : ℝ) /
        ((Fintype.card K : ℝ) * (Fintype.card S : ℝ))) +
        ((L : ℝ) * ((L : ℝ) + 1) / 2 + (L : ℝ) * (T : ℝ)) / (Fintype.card S : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  have hS_pos : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
  have hK_ge : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hL_ge : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hL
  have hSadv_ge : (1 : ℝ) ≤ (S_adv : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hSadv
  set a : ℝ := (L : ℝ) / ((Fintype.card K : ℝ) * (Fintype.card S : ℝ))
  set b : ℝ := ((S_adv : ℝ) + slack) * ((L + T : ℕ) : ℝ)
  have ha_pos : 0 < a := by positivity
  have hLT : (1 : ℝ) ≤ ((L + T : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_right_of_le (Nat.pos_of_ne_zero hL)
  have hb_gt : 1 < b := by nlinarith
  set x : ℝ := Real.sqrt (b / a)
  by_cases hx : x < 1
  · have hba : b / a < 1 := by
      nlinarith [Real.sqrt_nonneg (b / a), Real.sq_sqrt (show 0 ≤ b / a by positivity)]
    have h1 : a ≤ (L : ℝ) / (Fintype.card S : ℝ) := by
      simpa only [one_mul] using div_le_div_of_nonneg_left
        (show (0 : ℝ) ≤ L by positivity) hS_pos (by nlinarith)
    have ha_le :
        a ≤ ((L : ℝ) * ((L : ℝ) + 1) / 2 + (L : ℝ) * (T : ℝ)) / (Fintype.card S : ℝ) :=
      h1.trans (div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) T]) hS_pos.le)
    linarith [(div_lt_one ha_pos).mp hba,
      NNReal.coe_le_one.mpr (Game.advantage_le_one
        (saltedDrbgRealGame L A) (saltedDrbgIdealGame L A)),
      show 0 ≤ 4 * Real.sqrt ((L : ℝ) * ((S_adv : ℝ) + slack) * ((L + T : ℕ) : ℝ) /
        ((Fintype.card K : ℝ) * (Fintype.card S : ℝ))) by positivity,
      show 0 ≤ (2 : ℝ) ^ (-slack) by positivity]
  push Not at hx
  let P : ℕ := ⌈x⌉₊
  have hP_pos : 1 ≤ P := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hx_le : x ≤ (P : ℝ) := Nat.le_ceil x
  have hP_le : (P : ℝ) ≤ 2 * x := by linarith [Nat.ceil_lt_add_one (show 0 ≤ x by linarith)]
  have hax : a * x = Real.sqrt (a * b) := by
    rw [show a * x = Real.sqrt (a ^ 2) * Real.sqrt (b / a) from
        congrArg (· * x) (Real.sqrt_sq ha_pos.le).symm, ← Real.sqrt_mul (by positivity)]
    exact congrArg Real.sqrt (by field_simp [ha_pos.ne'])
  have hbx : b / x = Real.sqrt (a * b) := by
    rw [show b / x = Real.sqrt (b ^ 2) / Real.sqrt (b / a) from
        congrArg (· / x) (Real.sqrt_sq (by linarith : 0 ≤ b)).symm, ← Real.sqrt_div (by positivity)]
    exact congrArg Real.sqrt (by field_simp [ha_pos.ne', (show 0 < b by linarith).ne'])
  have ht1 : (L : ℝ) * (P : ℝ) / ((Fintype.card K : ℝ) * (Fintype.card S : ℝ)) ≤
      2 * Real.sqrt (a * b) := by
    rw [show (L : ℝ) * (P : ℝ) / ((Fintype.card K : ℝ) * (Fintype.card S : ℝ)) = a * P by ring,
      ← hax]
    nlinarith
  have ht3 : 2 * Real.log 2 * ((S_adv : ℝ) + slack) * ((L + T : ℕ) : ℝ) / (P : ℝ) ≤
      2 * Real.sqrt (a * b) := by
    have := Real.log_two_lt_one
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    rw [show 2 * Real.log 2 * ((S_adv : ℝ) + slack) * ((L + T : ℕ) : ℝ) / (P : ℝ) =
      2 * Real.log 2 * (b / P) by ring, ← hbx]
    exact (by gcongr : 2 * Real.log 2 * (b / P) ≤ 2 * 1 * (b / x)).trans_eq (by ring)
  have hsq_eq : 4 * Real.sqrt ((L : ℝ) * ((S_adv : ℝ) + slack) * ((L + T : ℕ) : ℝ) /
      ((Fintype.card K : ℝ) * (Fintype.card S : ℝ))) = 4 * Real.sqrt (a * b) :=
    congrArg (fun t => 4 * Real.sqrt t) (by ring)
  linarith [airom_saltedDrbg_le A hA hP_pos hslack]

/-- **AI-ROM Salted DRBG Square-Root Bound (Unconditional in `slack`).** Optimizing `P` balances
`L * P / (|K| * |S|)` against `2 * log 2 * (S_adv + slack) * (L + T) / P`, yielding advantage at
most `4 * sqrt (L * (S_adv + slack) * (L + T) / (|K| * |S|)) +
  (L * (L + 1) / 2 + L * T) / |S| + 2 ^ (-slack)` for every real `slack` (with no `0 < slack`
hypothesis). -/
public theorem airom_saltedDrbg_le_sqrt {K S Out : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype Out] [Nonempty Out]
    {S_adv L T : ℕ}
    (A : AIROMAdversary (K × S) (S × Out) S_adv (K × S × (Fin L → Out)) Bool)
    (hA : A.IsQueryBounded T) (slack : ℝ) :
    (Game.advantage (saltedDrbgRealGame L A) (saltedDrbgIdealGame L A) : ℝ) ≤
      4 * Real.sqrt ((L : ℝ) * ((S_adv : ℝ) + slack) * ((L + T : ℕ) : ℝ) /
        ((Fintype.card K : ℝ) * (Fintype.card S : ℝ))) +
        ((L : ℝ) * ((L : ℝ) + 1) / 2 + (L : ℝ) * (T : ℝ)) / (Fintype.card S : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  have hsq_nn : 0 ≤ 4 * Real.sqrt ((L : ℝ) * ((S_adv : ℝ) + slack) * ((L + T : ℕ) : ℝ) /
      ((Fintype.card K : ℝ) * (Fintype.card S : ℝ))) := by positivity
  have hb_nn : 0 ≤ ((L : ℝ) * ((L : ℝ) + 1) / 2 + (L : ℝ) * (T : ℝ)) / (Fintype.card S : ℝ) := by
    positivity
  have hsl_nn : 0 ≤ (2 : ℝ) ^ (-slack) := by positivity
  by_cases hslack : slack ≤ 0
  · linarith [Real.one_le_rpow (show (1 : ℝ) ≤ 2 by norm_num) (show 0 ≤ -slack by linarith),
      NNReal.coe_le_one.mpr (Game.advantage_le_one
        (saltedDrbgRealGame L A) (saltedDrbgIdealGame L A))]
  push Not at hslack
  by_cases hL : L = 0
  · subst hL
    rw [saltedDrbg_zero_games_eq A, Game.advantage_self, NNReal.coe_zero]
    linarith
  by_cases hSadv : S_adv = 0
  · subst hSadv
    let σ₀ : BitString 0 := fun i => i.elim0
    let O₀ : BitFixingOracle (K × S) (S × Out) 0 :=
      ⟨∅, by simp, fun _ => (Classical.arbitrary S, Classical.arbitrary Out)⟩
    have hgame (exp : _ → ProbOracleComp (fun _ : K × S => S × Out) Bool) :
        airomGame exp A = bfromGame O₀ exp (A.online σ₀) := by
      unfold airomGame bfromGame evalAgainstOracle
      rw [O₀.toPMF_of_fixed_eq_empty rfl]
      exact congrArg ((uniformOracle (K × S) (S × Out)).bind ·) (funext fun H => by
        rw [show A.preprocess H = σ₀ from Subsingleton.elim _ _])
    have hbf := bfrom_saltedDrbg_le O₀ (A.online σ₀) (hA.online_bounded σ₀)
    rw [saltedDrbgRealGame, saltedDrbgIdealGame, hgame, hgame]
    simp only [Nat.cast_zero, mul_zero, zero_div, zero_add] at hbf
    linarith
  exact airom_saltedDrbg_le_sqrt_pos hL hSadv A hA hslack

/-- **Asymptotic `AI-ROM` Salted DRBG Forward Security.** For polynomially bounded block count `L`
and online query budget `T`, and any advice schedule `S_adv` eventually satisfying
`S_adv n * 2 ^ n <= |K n| * |S n|` together with `2 ^ n <= |S n|`, every adversary family
eventually satisfying `(A n).IsQueryBounded (T n)` has negligible forward-secure distinguishing
advantage. -/
public theorem negligible_airom_saltedDrbg
    {K S Out : ℕ → Type}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)] [∀ n, DecidableEq (S n)]
    [∀ n, Fintype (Out n)] [∀ n, Nonempty (Out n)]
    {S_adv L T : ℕ → ℕ} (hL : PolynomiallyBounded L) (hT : PolynomiallyBounded T)
    (hKS : ∀ᶠ n in Filter.atTop, S_adv n * 2 ^ n ≤ Fintype.card (K n) * Fintype.card (S n))
    (hS : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (S n))
    (A : ∀ n, AIROMAdversary (K n × S n) (S n × Out n) (S_adv n)
      (K n × S n × (Fin (L n) → Out n)) Bool)
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedDrbgRealGame (L n) (A n))
      (saltedDrbgIdealGame (L n) (A n))) := by
  let poly1 : ℕ → ℕ := fun n => (n + 2) * L n * (L n + T n)
  let poly2 : ℕ → ℕ := fun n => L n * (L n + 1) + L n * T n
  have hpoly1 : PolynomiallyBounded poly1 := ((PolynomiallyBounded.id.add (.const 2)).mul hL).mul
    (hL.add hT)
  have hpoly2 : PolynomiallyBounded poly2 := (hL.mul (hL.add (.const 1))).add (hL.mul hT)
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (saltedDrbgRealGame (L n) (A n))
        (saltedDrbgIdealGame (L n) (A n)) : ℝ) ≤
        4 * Real.sqrt ((poly1 n : ℝ) / (2 : ℝ) ^ n) +
          (poly2 n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hKS, hS, hA] with n hKSn hSn hAn
    have hb := airom_saltedDrbg_le_sqrt (A n) hAn ((n + 1 : ℕ) : ℝ)
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hK_ge : 1 ≤ Fintype.card (K n) := Fintype.card_pos (α := K n)
    have hKS_nat : (S_adv n + (n + 1)) * 2 ^ n ≤
        (n + 2) * (Fintype.card (K n) * Fintype.card (S n)) := by
      have hSn' : 2 ^ n ≤ Fintype.card (K n) * Fintype.card (S n) :=
        hSn.trans (Nat.le_mul_of_pos_left _ hK_ge)
      nlinarith
    have hKS' : ((S_adv n + (n + 1) : ℕ) : ℝ) * (2 : ℝ) ^ n ≤
        ((n + 2 : ℕ) : ℝ) * ((Fintype.card (K n) : ℝ) * (Fintype.card (S n) : ℝ)) := by
      exact_mod_cast hKS_nat
    have hS' : (2 : ℝ) ^ n ≤ (Fintype.card (S n) : ℝ) := by exact_mod_cast hSn
    have ht1 : (L n : ℝ) * ((S_adv n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((L n + T n : ℕ) : ℝ) /
        ((Fintype.card (K n) : ℝ) * (Fintype.card (S n) : ℝ)) ≤
        (poly1 n : ℝ) / (2 : ℝ) ^ n := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ = ((L n : ℝ) * ((L n + T n : ℕ) : ℝ)) *
              (((S_adv n + (n + 1) : ℕ) : ℝ) * (2 : ℝ) ^ n) := by
            push_cast
            ring
        _ ≤ ((L n : ℝ) * ((L n + T n : ℕ) : ℝ)) *
              (((n + 2 : ℕ) : ℝ) * ((Fintype.card (K n) : ℝ) * (Fintype.card (S n) : ℝ))) := by
            gcongr
        _ = (poly1 n : ℝ) * ((Fintype.card (K n) : ℝ) * (Fintype.card (S n) : ℝ)) := by
            simp only [poly1]
            push_cast
            ring
    have hnum : (L n : ℝ) * ((L n : ℝ) + 1) / 2 + (L n : ℝ) * (T n : ℝ) ≤ (poly2 n : ℝ) := by
      have hp2 : (poly2 n : ℝ) = (L n : ℝ) * ((L n : ℝ) + 1) + (L n : ℝ) * (T n : ℝ) := by
        simp [poly2]
      rw [hp2]
      nlinarith [Nat.cast_nonneg (α := ℝ) (L n)]
    have ht2 : ((L n : ℝ) * ((L n : ℝ) + 1) / 2 + (L n : ℝ) * (T n : ℝ)) /
        (Fintype.card (S n) : ℝ) ≤ (poly2 n : ℝ) / (2 : ℝ) ^ n :=
      (div_le_div_of_nonneg_right hnum (by positivity)).trans (by gcongr)
    linarith [Real.sqrt_le_sqrt ht1]
  negligible eventually hle

/-- **State-Hidden PRG Corollary (`BF-ROM`).** Follows immediately from `bfrom_saltedDrbg_le` by
ignoring the exposed final state `st_L`. -/
public theorem bfrom_saltedDrbg_prg_le {K S Out : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype Out] [Nonempty Out]
    {P L T : ℕ} (O : BitFixingOracle (K × S) (S × Out) P)
    (B : K × (Fin L → Out) → ProbOracleComp (fun _ : K × S => S × Out) Bool)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedDrbgPrgRealExp L) B)
      (bfromGame O (saltedDrbgPrgIdealExp L) B) : ℝ) ≤
      (L : ℝ) * (P : ℝ) / ((Fintype.card K : ℝ) * (Fintype.card S : ℝ)) +
        ((L : ℝ) * ((L : ℝ) + 1) / 2 + (L : ℝ) * (T : ℝ)) / (Fintype.card S : ℝ) :=
  bfrom_saltedDrbg_le O (fun c => B (c.1, c.2.2)) fun c => hB (c.1, c.2.2)

/-- **State-Hidden PRG Corollary (`AI-ROM` Square-Root Form).** Follows immediately from
`airom_saltedDrbg_le_sqrt` by ignoring the exposed final state `st_L`. -/
public theorem airom_saltedDrbg_prg_le_sqrt {K S Out : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype Out] [Nonempty Out]
    {S_adv L T : ℕ}
    (A : AIROMAdversary (K × S) (S × Out) S_adv (K × (Fin L → Out)) Bool)
    (hA : A.IsQueryBounded T) (slack : ℝ) :
    (Game.advantage (airomGame (saltedDrbgPrgRealExp L) A)
      (airomGame (saltedDrbgPrgIdealExp L) A) : ℝ) ≤
      4 * Real.sqrt ((L : ℝ) * ((S_adv : ℝ) + slack) * ((L + T : ℕ) : ℝ) /
        ((Fintype.card K : ℝ) * (Fintype.card S : ℝ))) +
        ((L : ℝ) * ((L : ℝ) + 1) / 2 + (L : ℝ) * (T : ℝ)) / (Fintype.card S : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_saltedDrbg_le_sqrt
    ⟨A.preprocess, fun σ c => A.online σ (c.1, c.2.2)⟩
    (AIROMAdversary.isQueryBounded_of_forall fun σ c => hA.online_bounded σ (c.1, c.2.2))
    slack

/-! ### Unsalted Zero-Query Preprocessing Break and Separation Witness -/

private noncomputable def unsaltedDrbgEmb {S Out : Type}
    [Fintype S] [DecidableEq S] [Fintype Out]
    {S_adv : ℕ} (hS : Fintype.card (S → S × Out) ≤ 2 ^ S_adv) :
    (S → S × Out) ↪ BitString S_adv :=
  Classical.choice
    (Function.Embedding.nonempty_of_card_le (hS.trans_eq BitString.card.symm))

private theorem unsaltedDrbgEmb_inv {S Out : Type}
    [Fintype S] [Nonempty S] [DecidableEq S] [Fintype Out] [Nonempty Out]
    {S_adv : ℕ} (hS : Fintype.card (S → S × Out) ≤ 2 ^ S_adv) (H : Unit × S → S × Out) :
    (fun x : Unit × S =>
      Function.invFun (unsaltedDrbgEmb hS) (unsaltedDrbgEmb hS (fun s => H ((), s))) x.2) =
    H := by
  funext ⟨⟨⟩, s⟩
  exact congrFun
    (Function.leftInverse_invFun (unsaltedDrbgEmb hS).injective (fun s => H ((), s))) s

/-- Zero-RO-query preprocessing distinguisher for the unsalted (`K = Unit`) DRBG: when
`|S -> S x Out| <= 2 ^ S_adv`, `preprocess H` encodes `s |-> H ((), s)` into `S_adv` bits, and
`online` checks whether `(st_L, outs)` lies in the image of `st_0 |-> saltedDrbg H () L st_0`. -/
public noncomputable def unsaltedDrbgAdversary {S Out : Type}
    [Fintype S] [Nonempty S] [DecidableEq S] [Fintype Out] [Nonempty Out]
    {S_adv : ℕ} (L : ℕ) (hS : Fintype.card (S → S × Out) ≤ 2 ^ S_adv) :
    AIROMAdversary (Unit × S) (S × Out) S_adv (Unit × S × (Fin L → Out)) Bool where
  preprocess H := unsaltedDrbgEmb hS (fun s => H ((), s))
  online σ := fun (_, stL, outs) =>
    let h := Function.invFun (unsaltedDrbgEmb hS) σ
    open Classical in
    pure (decide (∃ st₀ : S, saltedDrbg (fun x => h x.2) () L st₀ = (stL, outs)))

/-- `unsaltedDrbgAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem unsaltedDrbgAdversary_isQueryBounded {S Out : Type}
    [Fintype S] [Nonempty S] [DecidableEq S] [Fintype Out] [Nonempty Out]
    {S_adv : ℕ} (L : ℕ) (hS : Fintype.card (S → S × Out) ≤ 2 ^ S_adv) :
    (unsaltedDrbgAdversary L hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

private theorem unsaltedDrbg_ideal_le {S Out : Type}
    [Fintype S] [Nonempty S] [DecidableEq S] [Fintype Out] [Nonempty Out]
    {S_adv : ℕ} (L : ℕ) (hS : Fintype.card (S → S × Out) ≤ 2 ^ S_adv) :
    (Game.succProbability (saltedDrbgIdealGame L (unsaltedDrbgAdversary L hS)) : ℝ) ≤
      1 / (Fintype.card Out : ℝ) ^ L := by
  classical
  have hS_pos : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
  have hO_pos : (0 : ℝ) < Fintype.card Out := by exact_mod_cast Fintype.card_pos (α := Out)
  rw [Game.coe_succProbability, saltedDrbgIdealGame, airomGame,
    Probability.PMF.bind_apply_toReal]
  refine (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_
    ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
  let img : Finset (S × (Fin L → Out)) := Finset.univ.image fun st₀ => saltedDrbg H () L st₀
  have himg_card : (img.card : ℝ) ≤ Fintype.card S := by exact_mod_cast Finset.card_image_le
  unfold saltedDrbgIdealExp unsaltedDrbgAdversary
  simp only [run_bind, run_sample, run_pure, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
    one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
    ProbComp.eval_pure, PMF.pure_apply, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  calc _ = ((Fintype.card S : ℝ) * (Fintype.card Out : ℝ) ^ L)⁻¹ *
          ∑ p : S × (Fin L → Out), if p ∈ img then (1 : ℝ) else 0 := by
        simp_rw [← Finset.mul_sum, ← mul_assoc, mul_inv]
        refine congrArg _ (Fintype.sum_prod_type _ |>.trans (Finset.sum_congr rfl fun stL _ =>
          Finset.sum_congr rfl fun outs _ => ?_)).symm
        rw [unsaltedDrbgEmb_inv hS H]
        by_cases hm : (stL, outs) ∈ img
        · obtain ⟨st₀, _, hst₀⟩ := Finset.mem_image.mp hm
          rw [ite_eq_left hm, ite_eq_left (decide_eq_true ⟨st₀, hst₀⟩).symm, ENNReal.toReal_one]
        · have hno : ¬ ∃ st₀ : S, saltedDrbg H () L st₀ = (stL, outs) :=
            fun ⟨st₀, hst₀⟩ => hm (Finset.mem_image.mpr ⟨st₀, Finset.mem_univ _, hst₀⟩)
          have hne : true ≠ decide (∃ st₀ : S, saltedDrbg H () L st₀ = (stL, outs)) := by
            rw [decide_eq_false hno]
            exact Bool.false_ne_true.symm
          rw [ite_eq_right hm, ite_eq_right hne, ENNReal.toReal_zero]
    _ = (img.card : ℝ) / ((Fintype.card S : ℝ) * (Fintype.card Out : ℝ) ^ L) := by
        rw [Fintype.sum_ite_mem_const img (1 : ℝ) 0]
        ring
    _ ≤ (Fintype.card S : ℝ) / ((Fintype.card S : ℝ) * (Fintype.card Out : ℝ) ^ L) := by gcongr
    _ = 1 / (Fintype.card Out : ℝ) ^ L := by field_simp [hS_pos.ne', hO_pos.ne']

/-- **Unsalted DRBG Preprocessing Break.** Whenever `|S -> S x Out| <= 2 ^ S_adv`, the zero-query
`unsaltedDrbgAdversary L hS` distinguishes the unsalted (`K = Unit`) `L`-block DRBG from uniform
with advantage at least `1 - 1 / |Out| ^ L`. -/
public theorem advantage_unsaltedDrbgAdversary_ge {S Out : Type}
    [Fintype S] [Nonempty S] [DecidableEq S] [Fintype Out] [Nonempty Out]
    {S_adv : ℕ} (L : ℕ) (hS : Fintype.card (S → S × Out) ≤ 2 ^ S_adv) :
    1 - 1 / (Fintype.card Out : ℝ) ^ L ≤
      (Game.advantage (saltedDrbgRealGame L (unsaltedDrbgAdversary L hS))
        (saltedDrbgIdealGame L (unsaltedDrbgAdversary L hS)) : ℝ) := by
  have hreal_game : saltedDrbgRealGame L (unsaltedDrbgAdversary L hS) = PMF.pure true := by
    unfold saltedDrbgRealGame airomGame saltedDrbgRealExp unsaltedDrbgAdversary
    simp only [run_bind, run_sample, run_saltedDrbgM, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    exact (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun ⟨⟩ _ =>
        (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun st₀ _ => by
          rw [unsaltedDrbgEmb_inv hS H]
          simp).trans (PMF.bind_const _ _)).trans
        (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
  have hreal_one : (Game.succProbability
      (saltedDrbgRealGame L (unsaltedDrbgAdversary L hS)) : ℝ) = 1 := by
    rw [hreal_game]
    simp [Game.succProbability]
  rw [Game.coe_advantage, hreal_one, abs_of_nonneg (by
    linarith [NNReal.coe_le_one.mpr (Game.succProbability_le_one
      (saltedDrbgIdealGame L (unsaltedDrbgAdversary L hS)))])]
  linarith [unsaltedDrbg_ideal_le L hS]

/-- **Salted vs. Unsalted DRBG Separation Witness.** On `S = BitString 4`, `Out = Bool`, `L = 1`,
`S_adv = 80`, and `T = 0`: the unsalted (`K = Unit`) DRBG is distinguished with advantage at least
`1 / 2` by `unsaltedDrbgAdversary 1`, whereas every `(80, 0)`-`AI-ROM` adversary against the salted
DRBG with `K = BitString 16` has advantage strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_drbg_separation :
    (∃ (hS : Fintype.card (BitString 4 → BitString 4 × Bool) ≤ 2 ^ 80),
      (unsaltedDrbgAdversary 1 hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.advantage (saltedDrbgRealGame 1 (unsaltedDrbgAdversary 1 hS))
        (saltedDrbgIdealGame 1 (unsaltedDrbgAdversary 1 hS)) : ℝ)) ∧
    (∀ (A : AIROMAdversary (BitString 16 × BitString 4) (BitString 4 × Bool) 80
        (BitString 16 × BitString 4 × (Fin 1 → Bool)) Bool),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedDrbgRealGame 1 A) (saltedDrbgIdealGame 1 A) : ℝ) < 1 / 4) := by
  constructor
  · have hS : Fintype.card (BitString 4 → BitString 4 × Bool) ≤ 2 ^ 80 := by
      rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, BitString.card]
      norm_num
    refine ⟨hS, unsaltedDrbgAdversary_isQueryBounded 1 hS, ?_⟩
    have h := advantage_unsaltedDrbgAdversary_ge (S := BitString 4) (Out := Bool) 1 hS
    simp only [Fintype.card_bool, Nat.cast_ofNat, pow_one] at h
    linarith
  · intro A hA
    have h := airom_saltedDrbg_le (P := 2048) (slack := 4) A hA (by norm_num) (by norm_num)
    have hlog := Real.log_two_lt_one
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [BitString.card, BitString.card, h2pow] at h
    nlinarith

/-! ### Non-vacuity witnesses -/

private example :
    (Game.advantage
      (bfromGame
        ({ fixed := ∅, card_le := by simp, vals := fun _ => (0, false) } :
          BitFixingOracle (Fin 4 × Fin 16) (Fin 16 × Bool) 2)
        (saltedDrbgRealExp 1) fun _ => pure true)
      (bfromGame
        ({ fixed := ∅, card_le := by simp, vals := fun _ => (0, false) } :
          BitFixingOracle (Fin 4 × Fin 16) (Fin 16 × Bool) 2)
        (saltedDrbgIdealExp 1) fun _ => pure true) : ℝ) ≤ 1 / 4 :=
  (bfrom_saltedDrbg_le _ _ fun _ => .pure _ 1).trans (by
    simp
    norm_num)

private example :
    ∃ (hS : Fintype.card (BitString 3 → BitString 3 × BitString 2) ≤ 2 ^ 40),
    (3 / 4 : ℝ) ≤ (Game.advantage
      (saltedDrbgRealGame 1 (unsaltedDrbgAdversary 1 hS))
      (saltedDrbgIdealGame 1 (unsaltedDrbgAdversary 1 hS)) : ℝ) := by
  have hS : Fintype.card (BitString 3 → BitString 3 × BitString 2) ≤ 2 ^ 40 := by
    rw [Fintype.card_fun, Fintype.card_prod, BitString.card, BitString.card]
    norm_num
  refine ⟨hS, ?_⟩
  have h := advantage_unsaltedDrbgAdversary_ge (S := BitString 3) (Out := BitString 2) 1 hS
  rw [BitString.card] at h
  norm_num at h
  exact h

private example :
    Negligible (fun n => Game.advantage
      (saltedDrbgRealGame 1
        ({ preprocess := fun _ _ => false, online := fun _ _ => pure true } :
          AIROMAdversary (Unit × BitString n) (BitString n × Bool) 0
            (Unit × BitString n × (Fin 1 → Bool)) Bool))
      (saltedDrbgIdealGame 1
        ({ preprocess := fun _ _ => false, online := fun _ _ => pure true } :
          AIROMAdversary (Unit × BitString n) (BitString n × Bool) 0
            (Unit × BitString n × (Fin 1 → Bool)) Bool))) :=
  negligible_airom_saltedDrbg (.const 1) (.const 0)
    (Filter.Eventually.of_forall fun _ => by simp)
    (Filter.Eventually.of_forall fun n => by rw [BitString.card])
    _ (Filter.Eventually.of_forall fun _ =>
      AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0)

end Cslib.Crypto.AIROM
