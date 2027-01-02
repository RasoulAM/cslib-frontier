/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTweakable.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Crypto.Models.AIROM.SaltedTweakable.XexBound
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Random-Oracle XEX Tweakable PRF: `BF-ROM` and `AI-ROM` Bounds

This module proves concrete adaptive distinguishing advantage bounds for the salted XEX-style
tweakable PRF (`tweakableEval`) against a uniform tweakable random function in both the
`(P, T)`-bit-fixing random oracle model (`BF-ROM`) and the `(S, T)`-auxiliary-input random oracle
model (`AI-ROM`), together with a balanced square-root `AI-ROM` bound and an asymptotic
`Negligible` corollary accepting canonical `n`-bit parameters (`Salt n = K n = BitString n`).

As noted in `CslibFrontier.Crypto.Models.AIROM.SaltedTweakable.Defs`, because the underlying
random oracle `H` is a uniform function rather than a random permutation, these bounds govern
forward-query tweakable PRF security, not strong tweakable PRP security with inverse queries.

## Main results

* `Cslib.Crypto.AIROM.SaltedTweakable.bfrom_saltedTweakable_le`: `(P, T)`-`BF-ROM` adaptive
  distinguishing bound `P / (|Salt| * |K|) + (q + 1) * T / |K| + q.choose 2 / 2 ^ m`, valid for
  all `P, q, T : Nat` (including `0`).
* `Cslib.Crypto.AIROM.SaltedTweakable.airom_saltedTweakable_le`: `(S, T)`-`AI-ROM` linear
  presampling bound for `1 <= P` and `0 < slack`.
* `Cslib.Crypto.AIROM.SaltedTweakable.airom_saltedTweakable_sqrt_le`: balanced square-root
  `(S, T)`-`AI-ROM` bound valid for all `S, q, T : Nat` and arbitrary `slack : Real`.
* `Cslib.Crypto.AIROM.SaltedTweakable.negligible_airom_saltedTweakable`: asymptotic `Negligible`
  tweakable PRF security under `Filter.Eventually` parameter assumptions.
-/

namespace Cslib.Crypto.AIROM.SaltedTweakable

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

section Helpers

variable {Salt K Tweak State : Type} {m : ℕ}

private noncomputable def blindXexLoop
    (H : TweakableDomain Salt K Tweak m → BitString m) (a : Salt)
    (B : TweakableAlg Salt K Tweak State m) :
    ℕ → Option (State × BitString m) →
      ProbOracleComp (fun _ : Tweak × BitString m => BitString m) Bool
  | r, st => do
    let resp ← ProbOracleComp.simulate (fun q => ProbOracleComp.sample (pure (H q))) (B (a, st))
    match resp with
    | Sum.inr b => return b
    | Sum.inl ((t, x), st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let y ← ProbOracleComp.query (t, x)
        blindXexLoop H a B r' (some (st', y))

private theorem isQueryBounded_blindXexLoop
    (H : TweakableDomain Salt K Tweak m → BitString m) (a : Salt)
    (B : TweakableAlg Salt K Tweak State m) :
    ∀ (r : ℕ) (st : Option (State × BitString m)),
      (blindXexLoop H a B r st).IsQueryBounded r := by
  have hsim (st : Option (State × BitString m)) :
      (ProbOracleComp.simulate (spec' := fun _ : Tweak × BitString m => BitString m)
        (fun q => ProbOracleComp.sample (pure (H q))) (B (a, st))).IsQueryBounded 0 :=
    ProbOracleComp.isCostBounded_simulate (coinCost := fun _ => 0) (cost := fun _ => 0)
      (cost' := fun _ => 1) (fun _ => IsQueryBounded.sample _)
      (OracleComp.IsCostBounded.of_forall_cost_eq_zero (fun q => by cases q <;> rfl) _)
  intro r
  induction r with
  | zero =>
    intro st
    unfold blindXexLoop
    refine (OracleComp.IsCostBounded.bind (m := 0) (hsim st) ?_).mono (by omega)
    rintro (p | b)
    · exact .pure false 0
    · exact .pure b 0
  | succ r' ih =>
    intro st
    unfold blindXexLoop
    refine (OracleComp.IsCostBounded.bind (m := r' + 1) (hsim st) ?_).mono (by omega)
    rintro (⟨⟨t, x⟩, st'⟩ | b)
    · exact ((IsQueryBounded.query (t, x)).bind fun y => ih (some (st', y))).mono
        (Nat.add_comm 1 r').le
    · exact .pure b _

private theorem run_blindXexLoop_eq_ideal
    (H : TweakableDomain Salt K Tweak m → BitString m)
    (g : Tweak × BitString m → BitString m) (a : Salt)
    (B : TweakableAlg Salt K Tweak State m) :
    ∀ (r : ℕ) (st : Option (State × BitString m)),
      (blindXexLoop H a B r st).run (fun p => pure (g p)) =
        (saltedXexIdealLoop a g B r st).run fun q => pure (H q)
  | r, st => by
    unfold blindXexLoop saltedXexIdealLoop
    simp only [run_bind, run_simulate, run_sample]
    congr 1
    funext resp
    cases resp with
    | inr b => simp
    | inl p =>
      cases r with
      | zero => simp
      | succ r' =>
        exact run_blindXexLoop_eq_ideal H g a B r' (some (p.2, g p.1))

private noncomputable def hitXexLoop [DecidableEq Salt] [DecidableEq K]
    (H : TweakableDomain Salt K Tweak m → BitString m)
    (f : Tweak ⊕ BitString m → BitString m) (a : Salt) (k : K)
    (B : TweakableAlg Salt K Tweak State m) :
    ℕ → Option (State × BitString m) → ProbComp Bool
  | r, st =>
    evalFlag H a k false (B (a, st)) fun resp =>
      match resp with
      | Sum.inr _ => pure false
      | Sum.inl ((t, x), st') =>
        match r with
        | 0 => pure false
        | r' + 1 =>
          hitXexLoop H f a k B r'
            (some (st', xexFn (fun t' => f (Sum.inl t')) (fun x' => f (Sum.inr x')) (t, x)))

private theorem saltedXexRealLoop_plant_sub_blind_le_hit [DecidableEq Salt] [DecidableEq K]
    (H : TweakableDomain Salt K Tweak m → BitString m)
    (f : Tweak ⊕ BitString m → BitString m) (a : Salt) (k : K)
    (B : TweakableAlg Salt K Tweak State m) :
    ∀ (r : ℕ) (st : Option (State × BitString m)),
      |Pr[(saltedXexRealLoop a k B r st).run fun q => pure (plantOracle a k H f q)] -
        Pr[(blindXexLoop H a B r st).run fun p =>
          pure (xexFn (fun t' => f (Sum.inl t')) (fun x' => f (Sum.inr x')) p)]| ≤
        Pr[hitXexLoop H f a k B r st]
  | r, st => by
    let xex := xexFn (fun t' => f (Sum.inl t')) (fun x' => f (Sum.inr x'))
    let c₁ : TweakableOutput Tweak State m →
        ProbOracleComp (fun _ : TweakableDomain Salt K Tweak m => BitString m) Bool
      | .inr b => pure b
      | .inl ((t, x), st') => match r with
        | 0 => pure false
        | r' + 1 => tweakableEvalM a k t x >>= fun y =>
            saltedXexRealLoop a k B r' (some (st', y))
    let c₂ : TweakableOutput Tweak State m →
        ProbOracleComp (fun _ : TweakableDomain Salt K Tweak m => BitString m) Bool
      | .inr b => pure b
      | .inl ((t, x), st') => match r with
        | 0 => pure false
        | r' + 1 => ProbOracleComp.sample
            ((blindXexLoop H a B r' (some (st', xex (t, x)))).run fun p => pure (xex p))
    have hblind : Pr[(blindXexLoop H a B r st).run fun p => pure (xex p)] =
        Pr[(B (a, st) >>= c₂).run fun q => pure (H q)] := by
      rw [blindXexLoop, run_bind, run_simulate, run_bind]
      refine congrArg (Pr[·]) (congrArg (_ >>= ·) (funext ?_))
      rintro (⟨⟨t, x⟩, st'⟩ | b) <;>
        cases r <;> simp [c₂, run_bind, run_query, run_pure, run_sample]
    rw [saltedXexRealLoop, hitXexLoop, hblind]
    refine abs_plant_step_le H f a k c₁ c₂ _ ?_
    rintro (⟨⟨t, x⟩, st'⟩ | b)
    · cases r with
      | zero => simp [c₁, c₂, run_pure]
      | succ r' =>
        have hev : tweakableEval (plantOracle a k H f) a k t x = xex (t, x) := by
          simp [tweakableEval, plantOracle, xex, xexFn]
        simpa [c₁, c₂, run_bind, run_tweakableEvalM, run_sample, hev] using
          saltedXexRealLoop_plant_sub_blind_le_hit H f a k B r' (some (st', xex (t, x)))
    · simp [c₁, c₂, run_pure]

private theorem sum_hitXexLoop_le [Fintype K] [DecidableEq Salt] [DecidableEq K]
    {T : ℕ} (H : TweakableDomain Salt K Tweak m → BitString m)
    (f : Tweak ⊕ BitString m → BitString m) (a : Salt)
    {B : TweakableAlg Salt K Tweak State m} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × BitString m)),
      ∑ k : K, Pr[hitXexLoop H f a k B r st] ≤ (((r + 1) * T : ℕ) : ℝ)
  | 0, st => by
    unfold hitXexLoop
    refine (sum_evalFlag_le H a (hB (a, st)) _ (C := 0) fun resp => ?_).trans_eq (by simp)
    cases resp <;> simp
  | r' + 1, st => by
    unfold hitXexLoop
    refine (sum_evalFlag_le H a (hB (a, st)) _ (C := (((r' + 1) * T : ℕ) : ℝ)) fun resp =>
      ?_).trans_eq (by
        push_cast
        ring)
    cases resp with
    | inr _ =>
      simp only [ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero, Finset.sum_const_zero]
      positivity
    | inl p =>
      exact sum_hitXexLoop_le H f a hB r' (some (p.2,
        xexFn (fun t' => f (Sum.inl t')) (fun x' => f (Sum.inr x')) p.1))

end Helpers

/-! ### Main `BF-ROM`, `AI-ROM`, and Asymptotic Security Bounds -/

/-- **BF-ROM Salted XEX Tweakable PRF Bound.** Against any `P`-bit-fixing oracle `O` on
`Salt x K x (Tweak + BitString m) -> BitString m`, every adaptive `q`-query distinguisher making
at most `T` random-oracle queries per round distinguishes `tweakableEval` from a uniform random
function with advantage at most `P / (|Salt| * |K|) + (q + 1) * T / |K| + q.choose 2 / 2 ^ m`.
Valid for all `P, q, T : Nat`, including `0`. -/
public theorem bfrom_saltedTweakable_le {Salt K Tweak State : Type} {m P q T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype Tweak] [DecidableEq Tweak]
    (O : BitFixingOracle (TweakableDomain Salt K Tweak m) (BitString m) P)
    (B : TweakableAlg Salt K Tweak State m) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedXexRealExp q) B)
      (bfromGame O (saltedXexIdealExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
  have hK_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hreal : Pr[bfromGame O (saltedXexRealExp q) B] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H, (O.toPMF H).toReal *
          Pr[(saltedXexRealLoop a k B q none).run fun x => pure (H x)] := by
    rw [bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    simp_rw [saltedXexRealExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun H _ => by ring)
  have hideal : Pr[bfromGame O (saltedXexIdealExp q) B] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ _k : K,
        ∑ H, (O.toPMF H).toReal * ∑ g : Tweak × BitString m → BitString m,
          (uniformOracle (Tweak × BitString m) (BitString m) g).toReal *
            Pr[(saltedXexIdealLoop a g B q none).run fun x => pure (H x)] := by
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hK_pos.ne']
    rw [bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    simp_rw [saltedXexIdealExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun H _ =>
      Finset.sum_congr rfl fun g _ => by
        simp only [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal]
        ring
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hreal, hideal,
    ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub]
  exact bfrom_slice_avg_le O
    (fun a k H => Pr[(saltedXexRealLoop a k B q none).run fun x => pure (H x)])
    (fun a H f => Pr[(blindXexLoop H a B q none).run fun p =>
      pure (xexFn (fun t' => f (Sum.inl t')) (fun x' => f (Sum.inr x')) p)])
    (fun a k H f => Pr[hitXexLoop H f a k B q none])
    (fun a H => ∑ g, (uniformOracle (Tweak × BitString m) (BitString m) g).toReal *
      Pr[(saltedXexIdealLoop a g B q none).run fun x => pure (H x)])
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ => ⟨by positivity, (Finset.sum_le_sum fun _ _ =>
      mul_le_of_le_one_right ENNReal.toReal_nonneg (Probability.PMF.toReal_apply_le_one _ _)
      ).trans_eq (Probability.PMF.sum_toReal _)⟩)
    (budget := (((q + 1) * T : ℕ) : ℝ)) (err := ((q.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ m)
    (fun a k H f => saltedXexRealLoop_plant_sub_blind_le_hit H f a k B q none)
    (fun a H f => sum_hitXexLoop_le H f a hB q none)
    (fun a H => by
      rw [sum_uniformOracle_sumElim]
      simp_rw [← run_blindXexLoop_eq_ideal H _ a B q none, Sum.elim_inl, Sum.elim_inr]
      exact xex_prf_advantage_le (blindXexLoop H a B q none)
        (isQueryBounded_blindXexLoop H a B q none))

/-- **AI-ROM Salted XEX Tweakable PRF Bound (linear presampling form).** For every `P >= 1` and
`slack > 0`, every `(S, T)`-`AI-ROM` adversary making at most `q` evaluation queries and `T`
random-oracle queries per round distinguishes `tweakableEval` from a uniform random function with
advantage at most
`P / (|Salt| * |K|) + (q + 1) * T / |K| + q.choose 2 / 2 ^ m +
  2 * log 2 * (S + slack) * ((q + 1) * T + 2 * q) / P + 2 ^ (-slack)`. -/
public theorem airom_saltedTweakable_le {Salt K Tweak State : Type} {m S q T P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype Tweak] [DecidableEq Tweak]
    (A : TweakableAdv Salt K Tweak State S m) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedXexRealGame q A) (saltedXexIdealGame q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ m +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + 2 * q : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  have h := airom_to_bfrom_distinguish_of_le
    (saltedXexRealExp q) (saltedXexIdealExp q)
    (fun _ hB => isQueryBounded_saltedXexRealExp hB)
    (fun _ hB => isQueryBounded_saltedXexIdealExp hB)
    A hA hP hslack (fun O σ => bfrom_saltedTweakable_le O (A.online σ) (hA.online_bounded σ))
  simpa only [saltedXexRealGame, saltedXexIdealGame, add_assoc] using h

/-- **AI-ROM Salted XEX Tweakable PRF Bound (balanced square-root form).** Valid for all
`S, q, T : Nat` (including `q = 0` and `T = 0`) and arbitrary `slack : Real`. -/
public theorem airom_saltedTweakable_sqrt_le {Salt K Tweak State : Type} {m S q T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype Tweak] [DecidableEq Tweak]
    (A : TweakableAdv Salt K Tweak State S m) (hA : A.IsQueryBounded T) (slack : ℝ) :
    (Game.advantage (saltedXexRealGame q A) (saltedXexIdealGame q A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * (((q + 1) * T + 2 * q : ℕ) : ℝ) /
          ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))) +
        1 / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ m +
        (2 : ℝ) ^ (-slack) := by
  by_cases hslack : slack ≤ 0
  · have h1 := NNReal.coe_le_one.mpr (Game.advantage_le_one (saltedXexRealGame q A)
      (saltedXexIdealGame q A))
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) :=
      Real.one_le_rpow one_le_two (neg_nonneg.mpr hslack)
    have hlog_nn : 0 ≤ 1 + 2 * Real.log 2 := by linarith [Real.log_nonneg one_le_two]
    linarith [show 0 ≤ (1 + 2 * Real.log 2) *
        Real.sqrt (((S : ℝ) + slack) * (((q + 1) * T + 2 * q : ℕ) : ℝ) /
          ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))) +
      1 / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
      (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
      ((q.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ m by positivity]
  · push Not at hslack
    have h := airom_sqrt_of_exp_le
      (adv := (Game.advantage (saltedXexRealGame q A) (saltedXexIdealGame q A) : ℝ))
      (SK := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))
      (num := ((S : ℝ) + slack) * (((q + 1) * T + 2 * q : ℕ) : ℝ))
      (rest := (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ m)
      (slack := slack) (by positivity) (by positivity) fun P hP => by
        have hp := airom_to_bfrom_distinguish_exp_of_le
          (saltedXexRealExp q) (saltedXexIdealExp q)
          (fun _ hB => isQueryBounded_saltedXexRealExp hB)
          (fun _ hB => isQueryBounded_saltedXexIdealExp hB)
          A hA hP hslack (fun O σ => bfrom_saltedTweakable_le O (A.online σ) (hA.online_bounded σ))
        simpa only [saltedXexRealGame, saltedXexIdealGame, mul_assoc, add_assoc] using hp
    linarith

private theorem saltedTweakable_dyadic_step_le {n S q T m cardSalt cardK : ℕ}
    (hSalt : 1 ≤ cardSalt) (hSK : S * 2 ^ n ≤ cardSalt * cardK)
    (hK : 2 ^ n ≤ cardK) (hm : n ≤ m) :
    let Texp := (q + 1) * T + 2 * q
    (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp : ℝ) /
        ((cardSalt : ℝ) * (cardK : ℝ))) +
      1 / ((cardSalt : ℝ) * (cardK : ℝ)) +
      (((q + 1) * T : ℕ) : ℝ) / (cardK : ℝ) +
      ((q.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ m +
      (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) ≤
      ((3 * ((n + 2) * Texp + 1) + 1 + (q + 1) * T + q * q + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2) := by
  intro Texp
  have hhalf : (2 : ℝ) ^ (n / 2) ≤ (2 : ℝ) ^ n :=
    pow_le_pow_right₀ one_le_two (Nat.div_le_self n 2)
  have h2half : (2 : ℝ) ^ (n / 2) * (2 : ℝ) ^ (n / 2) ≤ (2 : ℝ) ^ n := by
    rw [← pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)
  have hSK1_nat : 2 ^ n ≤ cardSalt * cardK := hK.trans (Nat.le_mul_of_pos_left _ hSalt)
  have hSK1 : (2 : ℝ) ^ n ≤ (cardSalt : ℝ) * (cardK : ℝ) := by exact_mod_cast hSK1_nat
  have hSK' : ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ n ≤
      ((n + 2 : ℕ) : ℝ) * ((cardSalt : ℝ) * (cardK : ℝ)) := by
    exact_mod_cast show (S + (n + 1)) * 2 ^ n ≤ (n + 2) * (cardSalt * cardK) by nlinarith
  have hSK1_pos : (0 : ℝ) < (cardSalt : ℝ) * (cardK : ℝ) := lt_of_lt_of_le (by positivity) hSK1
  have ht1 : Real.sqrt (((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp : ℝ) /
      ((cardSalt : ℝ) * (cardK : ℝ))) ≤ (((n + 2) * Texp + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, div_le_div_iff₀ hSK1_pos (by positivity)]
    have hnum : ((n + 2 : ℕ) : ℝ) * (Texp : ℝ) ≤ (((n + 2) * Texp + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast
      nlinarith
    calc ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp : ℝ) * ((2 : ℝ) ^ (n / 2)) ^ 2
        = (Texp : ℝ) * (((S : ℝ) + ((n + 1 : ℕ) : ℝ)) *
            ((2 : ℝ) ^ (n / 2) * (2 : ℝ) ^ (n / 2))) := by ring
      _ ≤ (Texp : ℝ) * (((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ n) := by gcongr
      _ ≤ (Texp : ℝ) * (((n + 2 : ℕ) : ℝ) * ((cardSalt : ℝ) * (cardK : ℝ))) := by gcongr
      _ = ((n + 2 : ℕ) : ℝ) * (Texp : ℝ) * ((cardSalt : ℝ) * (cardK : ℝ)) := by ring
      _ ≤ (((n + 2) * Texp + 1 : ℕ) : ℝ) ^ 2 * ((cardSalt : ℝ) * (cardK : ℝ)) := by gcongr
  have ht1' : (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp : ℝ) /
      ((cardSalt : ℝ) * (cardK : ℝ))) ≤
      3 * ((((n + 2) * Texp + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2)) :=
    (mul_le_mul_of_nonneg_right (by linarith [Real.log_two_lt_one]) (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_left ht1 (by linarith))
  have ht2 : 1 / ((cardSalt : ℝ) * (cardK : ℝ)) ≤ 1 / (2 : ℝ) ^ (n / 2) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (hhalf.trans hSK1)
  have ht3 : (((q + 1) * T : ℕ) : ℝ) / (cardK : ℝ) ≤ (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (hhalf.trans (by exact_mod_cast hK))
  have ht4 : ((q.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ m ≤ ((q * q : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2) :=
    div_le_div₀ (by positivity)
      (by exact_mod_cast (by nlinarith [Nat.two_mul_choose_two q, Nat.sub_le q 1] :
        q.choose 2 ≤ q * q))
      (by positivity) (hhalf.trans (pow_le_pow_right₀ one_le_two hm))
  have ht5 : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) ≤ 1 / (2 : ℝ) ^ (n / 2) := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  have hrhs : ((3 * ((n + 2) * Texp + 1) + 1 + (q + 1) * T + q * q + 1 : ℕ) : ℝ) /
      (2 : ℝ) ^ (n / 2) =
      3 * ((((n + 2) * Texp + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2)) + 1 / (2 : ℝ) ^ (n / 2) +
      (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2) + ((q * q : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2) +
      1 / (2 : ℝ) ^ (n / 2) := by
    push_cast
    ring
  linarith

/-- **Asymptotic `AI-ROM` Salted XEX Tweakable PRF Security.** For polynomially bounded `q` and
`T`, and parameter families eventually satisfying `S n * 2 ^ n <= |Salt n| * |K n|`,
`2 ^ n <= |K n|`, and `n <= m n` (covering canonical `n`-bit parameters
`Salt n = K n = BitString n`, `m n = n`, as well as `S n = 0` with `Salt n = Unit`), every
`(S n, T n)`-`AI-ROM` adversary family has negligible distinguishing advantage. -/
public theorem negligible_airom_saltedTweakable
    {Salt K Tweak State : ℕ → Type} {m : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (Tweak n)] [∀ n, DecidableEq (Tweak n)]
    {S q T : ℕ → ℕ} (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : ∀ᶠ n in Filter.atTop,
      S n * 2 ^ n ≤ Fintype.card (Salt n) * Fintype.card (K n))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hm : ∀ᶠ n in Filter.atTop, n ≤ m n)
    (A : ∀ n, TweakableAdv (Salt n) (K n) (Tweak n) (State n) (S n) (m n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage
      (saltedXexRealGame (q n) (A n)) (saltedXexIdealGame (q n) (A n))) := by
  let poly : ℕ → ℕ := fun n =>
    3 * ((n + 2) * ((q n + 1) * T n + 2 * q n) + 1) + 1 + (q n + 1) * T n + q n * q n + 1
  have hpoly : PolynomiallyBounded poly := by fun_prop
  have hle : ∀ᶠ n in Filter.atTop,
      Game.advantage (saltedXexRealGame (q n) (A n)) (saltedXexIdealGame (q n) (A n)) ≤
        ((poly n : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (n / 2) := by
    filter_upwards [hSK, hK, hm] with n hSKn hKn hmn
    rw [← NNReal.coe_le_coe]
    push_cast
    exact (airom_saltedTweakable_sqrt_le (q := q n) (A n) (hA n) ((n + 1 : ℕ) : ℝ)).trans
      (saltedTweakable_dyadic_step_le Fintype.card_pos hSKn hKn hmn)
  negligible eventually hle

end Cslib.Crypto.AIROM.SaltedTweakable
