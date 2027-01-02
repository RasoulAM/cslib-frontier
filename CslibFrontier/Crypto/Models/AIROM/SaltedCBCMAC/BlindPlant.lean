/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedCBCMAC.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Oracle.RunProb

/-!
# Key-Hit and Slice-Planting Helpers for Salted Domain-Separated CBC-MAC

Internal helper module proving the key-hit budget and slice-planting step bounds used by
`CslibFrontier.Crypto.Models.AIROM.SaltedCBCMAC.BlindPrf`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section BlindPlant

variable {Salt K State : Type} {L m : ℕ}

/-- Key-hit indicator loop for the adaptive salted CBC-MAC PRF experiment. -/
public noncomputable def hitCBCMACLoop [DecidableEq Salt] [DecidableEq K]
    (H : SaltedCBCMACDomain Salt K m → BitString m)
    (f : SaltedCBCMACInput m → BitString m) (a : Salt) (k : K)
    (B : SaltedCBCMACPrfOnline Salt K State L m) :
    ℕ → List (BoundedMsg L m × BitString m) → Option (State × BitString m) → ProbComp Bool
  | 0, _, st =>
    Prod.snd <$> (ProbOracleComp.runState (B (a, st)) (flagKeyOracle H a k)).run false
  | r' + 1, log, st => do
    let (resp, hit) ← (ProbOracleComp.runState (B (a, st)) (flagKeyOracle H a k)).run false
    if hit then return true
    else match resp with
      | .inr _ => pure false
      | .inl (msg, st') =>
        let t := match log.lookup msg with
          | some t => t
          | none => saltedCBCMAC f msg.val
        let log' := match log.lookup msg with
          | some _ => log
          | none => (msg, t) :: log
        hitCBCMACLoop H f a k B r' log' (some (st', t))

/-- Sum over keys of the key-hit probability is bounded by `(r + 1) * T`. -/
public theorem sum_hitCBCMACLoop_le [Fintype K] [DecidableEq Salt] [DecidableEq K] {T : ℕ}
    (H : SaltedCBCMACDomain Salt K m → BitString m)
    (f : SaltedCBCMACInput m → BitString m) (a : Salt)
    {B : SaltedCBCMACPrfOnline Salt K State L m} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (BoundedMsg L m × BitString m)) (st : Option (State × BitString m)),
      ∑ k : K, Pr[hitCBCMACLoop H f a k B r log st] ≤ (((r + 1) * T : ℕ) : ℝ)
  | 0, log, st => by
    have heq (k : K) : hitCBCMACLoop H f a k B 0 log st =
        evalFlag H a k false (B (a, st)) (fun _ => pure false) := by
      unfold hitCBCMACLoop evalFlag
      rw [map_eq_pure_bind]
      congr 1
      funext ⟨_, hit⟩
      cases hit <;> rfl
    simp_rw [heq]
    simpa using sum_evalFlag_le H a (hB (a, st)) (fun _ _ => pure false) (C := 0) (by simp)
  | r' + 1, log, st => by
    refine (sum_evalFlag_le H a (hB (a, st))
      (fun k resp => match resp with
        | .inr _ => pure false
        | .inl (msg, st') =>
          let t := match log.lookup msg with
            | some t => t
            | none => saltedCBCMAC f msg.val
          let log' := match log.lookup msg with
            | some _ => log
            | none => (msg, t) :: log
          hitCBCMACLoop H f a k B r' log' (some (st', t)))
      (C := (((r' + 1) * T : ℕ) : ℝ)) fun resp => ?_).trans_eq (by
        push_cast
        ring)
    cases resp with
    | inr _ =>
      simp only [ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero, Finset.sum_const_zero]
      positivity
    | inl _ => exact sum_hitCBCMACLoop_le H f a hB r' _ _

/-- Blinded real PRF loop replacing the secret-key slice with an independent function `f`. -/
public noncomputable def blindCBCMACRealLoop
    (H : SaltedCBCMACDomain Salt K m → BitString m)
    (f : SaltedCBCMACInput m → BitString m) (a : Salt)
    (B : SaltedCBCMACPrfOnline Salt K State L m) :
    ℕ → List (BoundedMsg L m × BitString m) → Option (State × BitString m) → ProbComp Bool
  | 0, _, st => do
    match ← (B (a, st)).run fun x => pure (H x) with
    | .inr b => pure b
    | .inl _ => pure false
  | r' + 1, log, st => do
    match ← (B (a, st)).run fun x => pure (H x) with
    | .inr b => pure b
    | .inl (msg, st') =>
      match log.lookup msg with
      | some t => blindCBCMACRealLoop H f a B r' log (some (st', t))
      | none =>
        let t := saltedCBCMAC f msg.val
        blindCBCMACRealLoop H f a B r' ((msg, t) :: log) (some (st', t))

/-- Base equation for `blindCBCMACRealLoop`. -/
public theorem blindCBCMACRealLoop_zero
    (H : SaltedCBCMACDomain Salt K m → BitString m)
    (f : SaltedCBCMACInput m → BitString m) (a : Salt)
    (B : SaltedCBCMACPrfOnline Salt K State L m)
    (log : List (BoundedMsg L m × BitString m)) (st : Option (State × BitString m)) :
    blindCBCMACRealLoop H f a B 0 log st =
      ((B (a, st)).run fun x => pure (H x)) >>= fun
        | .inr b => pure b
        | .inl _ => pure false := by
  rw [blindCBCMACRealLoop]
  rfl

/-- Step equation for `blindCBCMACRealLoop`. -/
public theorem blindCBCMACRealLoop_succ
    (H : SaltedCBCMACDomain Salt K m → BitString m)
    (f : SaltedCBCMACInput m → BitString m) (a : Salt)
    (B : SaltedCBCMACPrfOnline Salt K State L m) (r' : ℕ)
    (log : List (BoundedMsg L m × BitString m)) (st : Option (State × BitString m)) :
    blindCBCMACRealLoop H f a B (r' + 1) log st =
      ((B (a, st)).run fun x => pure (H x)) >>= fun
        | .inr b => pure b
        | .inl (msg, st') =>
          match log.lookup msg with
          | some t => blindCBCMACRealLoop H f a B r' log (some (st', t))
          | none =>
            let t := saltedCBCMAC f msg.val
            blindCBCMACRealLoop H f a B r' ((msg, t) :: log) (some (st', t)) := by
  rw [blindCBCMACRealLoop]
  rfl

private theorem abs_plant_sub_blind_zero [DecidableEq Salt] [DecidableEq K]
    (H : SaltedCBCMACDomain Salt K m → BitString m)
    (f : SaltedCBCMACInput m → BitString m) (a : Salt) (k : K)
    (B : SaltedCBCMACPrfOnline Salt K State L m)
    (log : List (BoundedMsg L m × BitString m)) (st : Option (State × BitString m)) :
    (|Pr[(saltedCBCMACPrfRealLoop a k B 0 log st).run fun x => pure (plantOracle a k H f x)] -
      Pr[blindCBCMACRealLoop H f a B 0 log st]|) ≤ Pr[hitCBCMACLoop H f a k B 0 log st] := by
  let c₁ : (BoundedMsg L m × State) ⊕ Bool →
      ProbOracleComp (fun _ : SaltedCBCMACDomain Salt K m => BitString m) Bool
    | .inr b => pure b
    | .inl _ => pure false
  have hhit : Pr[hitCBCMACLoop H f a k B 0 log st] =
      Pr[evalFlag H a k false (B (a, st)) (fun _ => pure false)] := by
    unfold hitCBCMACLoop evalFlag
    rw [map_eq_pure_bind, ProbComp.probability_bind_tsum, ProbComp.probability_bind_tsum]
    exact tsum_congr fun ⟨_, hit⟩ => by cases hit <;> simp
  have hb : Pr[blindCBCMACRealLoop H f a B 0 log st] =
      Pr[(B (a, st) >>= c₁).run fun x => pure (H x)] := by
    rw [blindCBCMACRealLoop, run_bind, ProbComp.probability_bind_tsum,
      ProbComp.probability_bind_tsum]
    exact tsum_congr fun resp => by cases resp <;> simp [c₁]
  have ha : (do match ← B (a, st) with | .inr b => pure b | .inl _ => pure false) =
      B (a, st) >>= c₁ :=
    congrArg (B (a, st) >>= ·) (funext fun resp => by cases resp <;> rfl)
  rw [saltedCBCMACPrfRealLoop, hhit, hb, ha]
  exact abs_plant_step_le H f a k c₁ c₁ _ fun resp => by cases resp <;> simp [c₁]

private theorem blindCBCMACRealLoop_succ_eq
    (H : SaltedCBCMACDomain Salt K m → BitString m)
    (f : SaltedCBCMACInput m → BitString m) (a : Salt)
    (B : SaltedCBCMACPrfOnline Salt K State L m) (r' : ℕ)
    (log : List (BoundedMsg L m × BitString m)) (st : Option (State × BitString m)) :
    Pr[blindCBCMACRealLoop H f a B (r' + 1) log st] =
      Pr[(B (a, st) >>= fun
        | .inr b => pure b
        | .inl (msg, st') =>
          match log.lookup msg with
          | some t => ProbOracleComp.sample (blindCBCMACRealLoop H f a B r' log (some (st', t)))
          | none => ProbOracleComp.sample
              (blindCBCMACRealLoop H f a B r' ((msg, saltedCBCMAC f msg.val) :: log)
                (some (st', saltedCBCMAC f msg.val)))).run fun x => pure (H x)] := by
  rw [blindCBCMACRealLoop, run_bind, ProbComp.probability_bind_tsum, ProbComp.probability_bind_tsum]
  refine tsum_congr fun resp => congrArg _ ?_
  cases resp with
  | inr _ => simp
  | inl p => cases hlk : log.lookup p.1 <;> simp [hlk, run_sample]

private theorem hitCBCMACLoop_succ_eq [DecidableEq Salt] [DecidableEq K]
    (H : SaltedCBCMACDomain Salt K m → BitString m)
    (f : SaltedCBCMACInput m → BitString m) (a : Salt) (k : K)
    (B : SaltedCBCMACPrfOnline Salt K State L m) (r' : ℕ)
    (log : List (BoundedMsg L m × BitString m)) (st : Option (State × BitString m)) :
    Pr[hitCBCMACLoop H f a k B (r' + 1) log st] =
      Pr[evalFlag H a k false (B (a, st)) fun
        | .inr _ => pure false
        | .inl (msg, st') =>
          match log.lookup msg with
          | some t => hitCBCMACLoop H f a k B r' log (some (st', t))
          | none => hitCBCMACLoop H f a k B r' ((msg, saltedCBCMAC f msg.val) :: log)
              (some (st', saltedCBCMAC f msg.val))] := by
  rw [hitCBCMACLoop, evalFlag, ProbComp.probability_bind_tsum, ProbComp.probability_bind_tsum]
  refine tsum_congr fun ⟨resp, hit⟩ => congrArg _ ?_
  cases hit with
  | true => simp
  | false =>
    cases resp with
    | inr _ => simp
    | inl p => cases hlk : log.lookup p.1 <;> simp [hlk]

private theorem abs_plant_sub_blind_succ [DecidableEq Salt] [DecidableEq K]
    (H : SaltedCBCMACDomain Salt K m → BitString m)
    (f : SaltedCBCMACInput m → BitString m) (a : Salt) (k : K)
    (B : SaltedCBCMACPrfOnline Salt K State L m) (r' : ℕ)
    (log : List (BoundedMsg L m × BitString m)) (st : Option (State × BitString m))
    (ih : ∀ log' st',
      (|Pr[(saltedCBCMACPrfRealLoop a k B r' log' st').run fun x => pure (plantOracle a k H f x)] -
        Pr[blindCBCMACRealLoop H f a B r' log' st']|) ≤ Pr[hitCBCMACLoop H f a k B r' log' st']) :
    (|Pr[(saltedCBCMACPrfRealLoop a k B (r' + 1) log st).run
          fun x => pure (plantOracle a k H f x)] -
      Pr[blindCBCMACRealLoop H f a B (r' + 1) log st]|) ≤
      Pr[hitCBCMACLoop H f a k B (r' + 1) log st] := by
  have ha : saltedCBCMACPrfRealLoop a k B (r' + 1) log st = B (a, st) >>= fun
      | .inr b => pure b
      | .inl (msg, st') =>
        match log.lookup msg with
        | some t => saltedCBCMACPrfRealLoop a k B r' log (some (st', t))
        | none => saltedCBCMACQuery a k msg.val >>= fun t =>
            saltedCBCMACPrfRealLoop a k B r' ((msg, t) :: log) (some (st', t)) := by
    rw [saltedCBCMACPrfRealLoop]
    exact congrArg (B (a, st) >>= ·) (funext fun resp => by cases resp <;> rfl)
  have hslice (ms : List (BitString m)) :
      saltedCBCMACKeyed a k (plantOracle a k H f) ms = saltedCBCMAC f ms := by
    simp [saltedCBCMACKeyed, plantOracle]
  rw [ha, blindCBCMACRealLoop_succ_eq, hitCBCMACLoop_succ_eq]
  refine abs_plant_step_le H f a k _ _ _ fun
    | .inr _ => by simp
    | .inl p => by
      cases hlk : log.lookup p.1 with
      | some t => simpa [hlk] using ih log (some (p.2, t))
      | none =>
        simpa [hlk, run_bind, saltedCBCMACQuery_run, hslice] using
          ih ((p.1, saltedCBCMAC f p.1.val) :: log) (some (p.2, saltedCBCMAC f p.1.val))

/-- Key-hit planting gap between the planted real PRF loop and the blinded real PRF loop. -/
public theorem abs_saltedCBCMACPrfRealLoop_plant_sub_blind_le
    [DecidableEq Salt] [DecidableEq K]
    (H : SaltedCBCMACDomain Salt K m → BitString m)
    (f : SaltedCBCMACInput m → BitString m) (a : Salt) (k : K)
    (B : SaltedCBCMACPrfOnline Salt K State L m) :
    ∀ (r : ℕ) (log : List (BoundedMsg L m × BitString m)) (st : Option (State × BitString m)),
      (|Pr[(saltedCBCMACPrfRealLoop a k B r log st).run fun x => pure (plantOracle a k H f x)] -
        Pr[blindCBCMACRealLoop H f a B r log st]|) ≤ Pr[hitCBCMACLoop H f a k B r log st]
  | 0, log, st => abs_plant_sub_blind_zero H f a k B log st
  | r' + 1, log, st =>
    abs_plant_sub_blind_succ H f a k B r' log st fun log' st' =>
      abs_saltedCBCMACPrfRealLoop_plant_sub_blind_le H f a k B r' log' st'

end BlindPlant

end Cslib.Crypto.AIROM
