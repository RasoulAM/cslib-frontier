/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedFeistel.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Positivity

/-!
# `BF-ROM` PRP bound for salted 3-round Luby-Rackoff Feistel

This module proves the concrete adaptive CPA pseudorandom-permutation (PRP) distinguishing
advantage bound for `saltedFeistel3` in the bit-fixing random oracle model (`BF-ROM`).

The proof combines:
1. Slice planting via `SaltedSlice.plantOracle` and `SaltedSlice.toPMF_bind_plantOracle` to replace
   the three round functions at a good `(a, k)` (no fixed coordinate in `O.fixed`) with an
   independent uniform table `f : Fin 3 x BitString m -> BitString m`.
2. A two-sided hit-flag coupling via `SaltedSlice.evalFlag`, `SaltedSlice.abs_plant_step_le`, and
   `SaltedSlice.sum_evalFlag_le` bounding `|Pr[Real] - Pr[BlindFeistel]| <= Pr[Hit]`, where
   `sum_k Pr[Hit] <= (q + 1) * T`.
3. Direct reuse of `Cslib.Crypto.LubyRackoff.advantage_feistel3RandomRounds_prpIdealExperiment_le`
   on the blind adversary `blindFeistelLoop` to compare random rounds against a uniform permutation,
   combined via `SaltedSlice.bfrom_slice_avg_le`.

## Main results

* `Cslib.Crypto.AIROM.SaltedFeistel.bfrom_saltedFeistel_advantage_eq_zero`: zero advantage at
  `q = 0` in `BF-ROM`.
* `Cslib.Crypto.AIROM.SaltedFeistel.bfrom_saltedFeistel_le`: concrete `(P, T)`-`BF-ROM` PRP
  advantage bound valid for all `P, q, T`.
-/

namespace Cslib.Crypto.AIROM.SaltedFeistel

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section Helpers

variable {Salt K State : Type} {m : ℕ}

private noncomputable def blindFeistelLoop
    (H : FeistelDomain Salt K m → BitString m) (a : Salt)
    (B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool)) :
    ℕ → Option (State × Block m) → ProbOracleComp (fun _ : Block m => Block m) Bool
  | r, st => do
    let resp ← ProbOracleComp.sample ((B (a, st)).run fun x => pure (H x))
    match resp with
    | Sum.inr b => return b
    | Sum.inl (p, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let c ← ProbOracleComp.query p
        blindFeistelLoop H a B r' (some (st', c))

private theorem isQueryBounded_blindFeistelLoop
    (H : FeistelDomain Salt K m → BitString m) (a : Salt)
    (B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool)) :
    ∀ (r : ℕ) (st : Option (State × Block m)),
      (blindFeistelLoop H a B r st).IsQueryBounded r
  | 0, st => by
    unfold blindFeistelLoop
    refine ((IsQueryBounded.sample _).bind (m := 0) fun resp => ?_).mono (by omega)
    cases resp with
    | inr b => exact .pure b 0
    | inl _ => exact .pure false 0
  | r' + 1, st => by
    unfold blindFeistelLoop
    refine ((IsQueryBounded.sample _).bind (m := 1 + r') fun resp => ?_).mono (by omega)
    cases resp with
    | inr b => exact .pure b _
    | inl p =>
      exact (IsQueryBounded.query p.1).bind fun c =>
        isQueryBounded_blindFeistelLoop H a B r' (some (p.2, c))

private theorem run_saltedFeistelIdealLoop_eq_blind
    (H : FeistelDomain Salt K m → BitString m) (a : Salt) (pi : Equiv.Perm (Block m))
    (B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool)) :
    ∀ (r : ℕ) (st : Option (State × Block m)),
      (saltedFeistelIdealLoop a pi B r st).run (fun x => pure (H x)) =
        (blindFeistelLoop H a B r st).run (fun p => pure (pi p))
  | r, st => by
    rw [saltedFeistelIdealLoop, blindFeistelLoop, run_bind, run_bind, run_sample]
    congr 1
    funext resp
    cases resp with
    | inr b => simp [run_pure]
    | inl p =>
      cases r with
      | zero => simp [run_pure]
      | succ r' =>
        simp only [run_bind, run_query, pure_bind]
        exact run_saltedFeistelIdealLoop_eq_blind H a pi B r' (some (p.2, pi p.1))

private def evalTableFeistel (f : Fin 3 × BitString m → BitString m) (p : Block m) : Block m :=
  LubyRackoff.feistel3 (fun x => f (0, x)) (fun x => f (1, x)) (fun x => f (2, x)) p

private def hitFeistelLoop [DecidableEq Salt] [DecidableEq K]
    (H : FeistelDomain Salt K m → BitString m) (f : Fin 3 × BitString m → BitString m)
    (a : Salt) (k : K)
    (B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool)) :
    ℕ → Option (State × Block m) → ProbComp Bool
  | r, st => do
    let (resp, hit) ← (ProbOracleComp.runState (B (a, st)) (flagKeyOracle H a k)).run false
    if hit then return true
    else match resp with
      | Sum.inr _ => return false
      | Sum.inl (p, st') =>
        match r with
        | 0 => return false
        | r' + 1 => hitFeistelLoop H f a k B r' (some (st', evalTableFeistel f p))

private theorem abs_sub_saltedFeistelRealLoop_blind_le [DecidableEq Salt] [DecidableEq K]
    (H : FeistelDomain Salt K m → BitString m) (f : Fin 3 × BitString m → BitString m)
    (a : Salt) (k : K)
    (B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool)) :
    ∀ (r : ℕ) (st : Option (State × Block m)),
      |Pr[(saltedFeistelRealLoop a k B r st).run fun x => pure (plantOracle a k H f x)] -
        Pr[(LubyRackoff.feistel3MultiKeyAdversary (blindFeistelLoop H a B r st)).run
          fun q => pure (f q)]| ≤ Pr[hitFeistelLoop H f a k B r st]
  | r, st => by
    let c1 : (Block m × State) ⊕ Bool →
        ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) Bool
      | .inr b => pure b
      | .inl (p, st') => match r with
        | 0 => pure false
        | r' + 1 => saltedFeistelQuery a k p >>= fun c =>
            saltedFeistelRealLoop a k B r' (some (st', c))
    let c2 : (Block m × State) ⊕ Bool →
        ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) Bool
      | .inr b => pure b
      | .inl (p, st') => match r with
        | 0 => pure false
        | r' + 1 => ProbOracleComp.sample
            ((LubyRackoff.feistel3MultiKeyAdversary
              (blindFeistelLoop H a B r' (some (st', evalTableFeistel f p)))).run
              fun q => pure (f q))
    have hblind :
        Pr[(LubyRackoff.feistel3MultiKeyAdversary (blindFeistelLoop H a B r st)).run
          fun q => pure (f q)] = Pr[(B (a, st) >>= c2).run fun x => pure (H x)] := by
      rw [LubyRackoff.feistel3MultiKeyAdversary, blindFeistelLoop, run_simulate, run_bind,
        run_sample, run_bind]
      refine congrArg (Pr[·]) (congrArg (_ >>= ·) (funext ?_))
      rintro (⟨p, st'⟩ | b)
      · cases r with
        | zero => simp [c2, run_pure]
        | succ r' =>
          simp only [c2, run_bind, run_query, run_sample, evalTableFeistel,
            LubyRackoff.feistel3MultiKeyAdversary, run_simulate]
          rw [LubyRackoff.run_feistel3ChannelQuery (fun r x => f (r, x)) p, pure_bind]
      · simp [c2, run_pure]
    have hhit : Pr[hitFeistelLoop H f a k B r st] =
        Pr[evalFlag H a k false (B (a, st)) (fun resp => match resp with
          | .inr _ => pure false
          | .inl (p, st') => match r with
            | 0 => pure false
            | r' + 1 => hitFeistelLoop H f a k B r' (some (st', evalTableFeistel f p)))] := by
      cases r <;> (rw [hitFeistelLoop]; rfl)
    rw [saltedFeistelRealLoop, hblind, hhit]
    refine abs_plant_step_le H f a k c1 c2 _ ?_
    rintro (⟨p, st'⟩ | b)
    · cases r with
      | zero => simp [c1, c2, run_pure]
      | succ r' =>
        have hq : saltedFeistel3 (plantOracle a k H f) a k p = evalTableFeistel f p := by
          simp [saltedFeistel3, evalTableFeistel, plantOracle, LubyRackoff.feistel3_apply]
        simpa [c1, c2, run_bind, run_saltedFeistelQuery, hq, run_sample] using
          abs_sub_saltedFeistelRealLoop_blind_le H f a k B r' (some (st', evalTableFeistel f p))
    · simp [c1, c2, run_pure]

private theorem sum_hitFeistelLoop_le [Fintype K] [DecidableEq Salt] [DecidableEq K]
    {T : ℕ} (H : FeistelDomain Salt K m → BitString m) (f : Fin 3 × BitString m → BitString m)
    (a : Salt)
    {B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × Block m)),
      ∑ k : K, Pr[hitFeistelLoop H f a k B r st] ≤ (((r + 1) * T : ℕ) : ℝ)
  | 0, st => by
    have heq (k : K) : hitFeistelLoop H f a k B 0 st =
        evalFlag H a k false (B (a, st)) (fun _ => pure false) := by
      unfold hitFeistelLoop evalFlag
      congr 1
      funext ⟨resp, hit⟩
      cases hit <;> cases resp <;> rfl
    simp_rw [heq]
    simpa using sum_evalFlag_le H a (hB (a, st)) (fun _ _ => pure false) (C := 0) (by simp)
  | r' + 1, st => by
    unfold hitFeistelLoop
    refine (sum_evalFlag_le H a (hB (a, st))
      (fun k resp => match resp with
        | .inr _ => pure false
        | .inl (p, st') => hitFeistelLoop H f a k B r' (some (st', evalTableFeistel f p)))
      (C := (((r' + 1) * T : ℕ) : ℝ)) fun resp => ?_).trans_eq (by
        push_cast
        ring)
    cases resp with
    | inr _ =>
      simp only [ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero, Finset.sum_const_zero]
      positivity
    | inl p => exact sum_hitFeistelLoop_le H f a hB r' (some (p.2, evalTableFeistel f p.1))

private theorem abs_sub_blind_ideal_H_le {q : ℕ}
    (H : FeistelDomain Salt K m → BitString m)
    (B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool))
    (a : Salt) :
    |(∑ f : Fin 3 × BitString m → BitString m,
        (uniformOracle (Fin 3 × BitString m) (BitString m) f).toReal *
          Pr[(LubyRackoff.feistel3MultiKeyAdversary (blindFeistelLoop H a B q none)).run
            fun x => pure (f x)]) -
      (∑ pi : Equiv.Perm (Block m),
        (PMF.uniformOfFintype (Equiv.Perm (Block m)) pi).toReal *
          Pr[(saltedFeistelIdealLoop a pi B q none).run fun x => pure (H x)])| ≤
      2 * (q.choose 2 : ℝ) * ((2 : ℝ) ^ m)⁻¹ + (q.choose 2 : ℝ) * (((2 : ℝ) ^ m)⁻¹) ^ 2 := by
  have hlr := LubyRackoff.advantage_feistel3RandomRounds_prpIdealExperiment_le
    (isQueryBounded_blindFeistelLoop H a B q none)
  have hmid : (∑ f : Fin 3 × BitString m → BitString m,
      (uniformOracle (Fin 3 × BitString m) (BitString m) f).toReal *
        Pr[(LubyRackoff.feistel3MultiKeyAdversary (blindFeistelLoop H a B q none)).run
          fun x => pure (f x)]) =
      Pr[ProbComp.eval (PRF.multiKeyIdealExperiment
        (LubyRackoff.feistel3MultiKeyAdversary (blindFeistelLoop H a B q none)))] := by
    let e := Equiv.curry (Fin 3) (BitString m) (BitString m)
    have heq := congrArg (fun nu : PMF Bool => Pr[nu])
      (Probability.PMF.uniformOfFintype_bind_bijective e.bijective
        (k := fun tables => ProbComp.eval
          ((LubyRackoff.feistel3MultiKeyAdversary (blindFeistelLoop H a B q none)).run
            fun (i, x) => pure (tables i x)))
        (k' := fun f => ProbComp.eval
          ((LubyRackoff.feistel3MultiKeyAdversary (blindFeistelLoop H a B q none)).run
            fun x => pure (f x)))
        fun _ => rfl)
    simpa only [PRF.multiKeyIdealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
      Probability.PMF.bind_apply_toReal, uniformOracle] using heq
  have hid : (∑ pi : Equiv.Perm (Block m),
      (PMF.uniformOfFintype (Equiv.Perm (Block m)) pi).toReal *
        Pr[(saltedFeistelIdealLoop a pi B q none).run fun x => pure (H x)]) =
      Pr[ProbComp.eval (PRP.idealExperiment (blindFeistelLoop H a B q none))] := by
    simp_rw [run_saltedFeistelIdealLoop_eq_blind H a _ B q none]
    simp only [PRP.idealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
      Probability.PMF.bind_apply_toReal]
  rw [hmid, hid]
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability] at hlr
  simpa only [Fintype.card_pi, Fintype.card_fin, Fintype.card_bool, Finset.prod_const,
    Finset.card_univ, Nat.cast_pow, Nat.cast_ofNat] using hlr

end Helpers

/-! ### Main `BF-ROM` PRP Bounds -/

/-- With zero block queries, every `BF-ROM` adversary has zero distinguishing advantage between the
real and ideal salted 3-round Luby-Rackoff Feistel games. -/
public theorem bfrom_saltedFeistel_advantage_eq_zero {Salt K State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] {m P : ℕ}
    (O : BitFixingOracle (FeistelDomain Salt K m) (BitString m) P)
    (B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool)) :
    Game.advantage (bfromGame O (saltedFeistelRealExp 0) B)
      (bfromGame O (saltedFeistelIdealExp 0) B) = 0 := by
  rw [bfromGame, bfromGame, evalAgainstOracle_saltedFeistelRealExp_zero O.toPMF B,
    Game.advantage_self]

/-- **BF-ROM Salted 3-Round Feistel PRP Bound.** Against any `P`-bit-fixing oracle `O` on
`Salt x K x Fin 3 x BitString m -> BitString m`, every adaptive `q`-block-query CPA adversary
making at most `T` random-oracle queries per round distinguishes `saltedFeistel3` from a uniform
permutation on `Block m` with advantage at most
`P / (|Salt| * |K|) + ((q + 1) * T) / |K| + 2 * q.choose 2 / 2^m + q.choose 2 / (2^m)^2`.
Valid unconditionally for all `P, q, T : Nat` (including `P = 0`, `T = 0`, `q = 0`). -/
public theorem bfrom_saltedFeistel_le {Salt K State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] {m P q T : ℕ}
    (O : BitFixingOracle (FeistelDomain Salt K m) (BitString m) P)
    (B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedFeistelRealExp q) B)
      (bfromGame O (saltedFeistelIdealExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (2 * (q.choose 2 : ℝ) * ((2 : ℝ) ^ m)⁻¹ +
          (q.choose 2 : ℝ) * (((2 : ℝ) ^ m)⁻¹) ^ 2) := by
  rw [bfromGame, bfromGame, saltedFeistelRealExp, saltedFeistelIdealExp, bfrom_salted_adv_eq_avg O]
  simp_rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform]
  exact bfrom_slice_avg_le O
    (fun a k H => Pr[(saltedFeistelRealLoop a k B q none).run fun x => pure (H x)])
    (fun a H f => Pr[(LubyRackoff.feistel3MultiKeyAdversary
      (blindFeistelLoop H a B q none)).run fun q => pure (f q)])
    (fun a k H f => Pr[hitFeistelLoop H f a k B q none])
    (fun a H => ∑ pi : Equiv.Perm (Block m),
      (PMF.uniformOfFintype (Equiv.Perm (Block m)) pi).toReal *
        Pr[(saltedFeistelIdealLoop a pi B q none).run fun x => pure (H x)])
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ => ⟨Finset.sum_nonneg fun _ _ => by positivity,
      (Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (Probability.PMF.toReal_apply_le_one _ _)).trans_eq (Probability.PMF.sum_toReal _)⟩)
    (fun a k H f => abs_sub_saltedFeistelRealLoop_blind_le H f a k B q none)
    (fun a H f => sum_hitFeistelLoop_le H f a hB q none)
    (fun a H => abs_sub_blind_ideal_H_le H B a)

end Cslib.Crypto.AIROM.SaltedFeistel
