/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSIV.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedSIV.Planting
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Blind-Simulation Coupling Helpers for Salted SIV MRAE

Internal helper module used by `CslibFrontier.Crypto.Models.AIROM.SaltedSIV.MRAE` (not re-exported
by the `SaltedSIV` umbrella). Provides the blind real/dec-none/bad-decryption/ideal loops, the
planting and key-hitting bounds, the identical-until-bad decryption-rejection bound, and the
lazy IV-collision distance bound to the ideal world.
-/

namespace Cslib.Crypto.AIROM.SaltedSIV

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Blind MRAE, Dec-None, Bad-Decryption, and Ideal Loops -/

/-- Blind MRAE loop using separated tables `(f0, f1)` directly (real decryption when
`realDec = true`, always-`none` decryption when `realDec = false`). -/
public noncomputable def blindMraeLoop {Salt K AD State : Type} {ivLen msgLen : ℕ}
    [DecidableEq AD] (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen)
    (f0 : AD × BitString msgLen → BitString ivLen) (f1 : BitString ivLen → BitString msgLen)
    (a : Salt) (realDec : Bool)
    (B : Salt × Option (State × SivMraeReply ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivMraeAction AD ivLen msgLen State)) :
    ℕ → ℕ → List (AD × BitString msgLen) → List (AD × SivCiphertext ivLen msgLen) →
      Option (State × SivMraeReply ivLen msgLen) → ProbComp Bool
  | qe, qd, seen, log, st => do
    let resp ← (B (a, st)).run fun x => pure (H x)
    match resp with
    | .done b => return b
    | .query (.enc ad m) st' =>
      match qe with
      | 0 => return false
      | qe' + 1 =>
        if (ad, m) ∈ seen then return false
        else
          let ct := sivEncPair f0 f1 ad m
          blindMraeLoop H f0 f1 a realDec B qe' qd ((ad, m) :: seen) ((ad, ct) :: log)
            (some (st', .enc ct))
    | .query (.dec ad ct) st' =>
      match qd with
      | 0 => return false
      | qd' + 1 =>
        if (ad, ct) ∈ log then return false
        else
          let dec := if realDec then sivDecPair f0 f1 ad ct else none
          blindMraeLoop H f0 f1 a realDec B qe qd' seen log (some (st', .dec dec))
termination_by qe qd => qe + qd

/-- Bad-event loop returning `true` iff any unlogged decryption query would succeed under
`(f0, f1)` while answering every unlogged decryption query with `none`. -/
public noncomputable def blindBadDecLoop {Salt K AD State : Type} {ivLen msgLen : ℕ}
    [DecidableEq AD] (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen)
    (f0 : AD × BitString msgLen → BitString ivLen) (f1 : BitString ivLen → BitString msgLen)
    (a : Salt)
    (B : Salt × Option (State × SivMraeReply ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivMraeAction AD ivLen msgLen State)) :
    ℕ → ℕ → List (AD × BitString msgLen) → List (AD × SivCiphertext ivLen msgLen) →
      Option (State × SivMraeReply ivLen msgLen) → ProbComp Bool
  | qe, qd, seen, log, st => do
    let resp ← (B (a, st)).run fun x => pure (H x)
    match resp with
    | .done _ => return false
    | .query (.enc ad m) st' =>
      match qe with
      | 0 => return false
      | qe' + 1 =>
        if (ad, m) ∈ seen then return false
        else
          let ct := sivEncPair f0 f1 ad m
          blindBadDecLoop H f0 f1 a B qe' qd ((ad, m) :: seen) ((ad, ct) :: log)
            (some (st', .enc ct))
    | .query (.dec ad ct) st' =>
      match qd with
      | 0 => return false
      | qd' + 1 =>
        if (ad, ct) ∈ log then return false
        else if (sivDecPair f0 f1 ad ct).isSome then return true
        else blindBadDecLoop H f0 f1 a B qe qd' seen log (some (st', .dec none))
termination_by qe qd => qe + qd

/-- Blind ideal MRAE loop (uniform ciphertexts on fresh encryptions, `none` on unlogged
decryptions). -/
public noncomputable def blindIdealLoop {Salt K AD State : Type} {ivLen msgLen : ℕ}
    [DecidableEq AD] (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen)
    (a : Salt)
    (B : Salt × Option (State × SivMraeReply ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivMraeAction AD ivLen msgLen State)) :
    ℕ → ℕ → List (AD × BitString msgLen) → List (AD × SivCiphertext ivLen msgLen) →
      Option (State × SivMraeReply ivLen msgLen) → ProbComp Bool
  | qe, qd, seen, log, st => do
    let resp ← (B (a, st)).run fun x => pure (H x)
    match resp with
    | .done b => return b
    | .query (.enc ad m) st' =>
      match qe with
      | 0 => return false
      | qe' + 1 =>
        if (ad, m) ∈ seen then return false
        else
          let ct ← ProbComp.uniform (SivCiphertext ivLen msgLen)
          blindIdealLoop H a B qe' qd ((ad, m) :: seen) ((ad, ct) :: log) (some (st', .enc ct))
    | .query (.dec ad ct) st' =>
      match qd with
      | 0 => return false
      | qd' + 1 =>
        if (ad, ct) ∈ log then return false
        else blindIdealLoop H a B qe qd' seen log (some (st', .dec none))
termination_by qe qd => qe + qd

/-- Key-hit flag loop for the real MRAE experiment against a planted `(a, k)` slice. -/
public noncomputable def hitMraeLoop {Salt K AD State : Type} {ivLen msgLen : ℕ}
    [DecidableEq Salt] [DecidableEq K] [DecidableEq AD]
    (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen)
    (f : ((AD × BitString msgLen) ⊕ BitString ivLen) → SivCiphertext ivLen msgLen)
    (a : Salt) (k : K)
    (B : Salt × Option (State × SivMraeReply ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivMraeAction AD ivLen msgLen State)) :
    ℕ → ℕ → List (AD × BitString msgLen) → List (AD × SivCiphertext ivLen msgLen) →
      Option (State × SivMraeReply ivLen msgLen) → ProbComp Bool
  | qe, qd, seen, log, st =>
    let f0 := fun x => (f (.inl x)).1
    let f1 := fun iv => (f (.inr iv)).2
    evalFlag H a k false (B (a, st)) fun resp =>
      match resp with
      | .done _ => pure false
      | .query (.enc ad m) st' =>
        match qe with
        | 0 => pure false
        | qe' + 1 =>
          if (ad, m) ∈ seen then pure false
          else
            let ct := sivEncPair f0 f1 ad m
            hitMraeLoop H f a k B qe' qd ((ad, m) :: seen) ((ad, ct) :: log) (some (st', .enc ct))
      | .query (.dec ad ct) st' =>
        match qd with
        | 0 => pure false
        | qd' + 1 =>
          if (ad, ct) ∈ log then pure false
          else
            hitMraeLoop H f a k B qe qd' seen log (some (st', .dec (sivDecPair f0 f1 ad ct)))
termination_by qe qd => qe + qd

/-! ### Planting and Key-Hit Bounds -/

private theorem blindMraeLoop_eq_bind_sample {Salt K AD State : Type} {ivLen msgLen : ℕ}
    [DecidableEq AD] (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen)
    (f0 : AD × BitString msgLen → BitString ivLen) (f1 : BitString ivLen → BitString msgLen)
    (a : Salt)
    (B : Salt × Option (State × SivMraeReply ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivMraeAction AD ivLen msgLen State))
    (qe qd : ℕ) (seen : List (AD × BitString msgLen))
    (log : List (AD × SivCiphertext ivLen msgLen))
    (st : Option (State × SivMraeReply ivLen msgLen)) :
    Pr[blindMraeLoop H f0 f1 a true B qe qd seen log st] =
      Pr[(B (a, st) >>= fun resp => match resp with
        | .done b => pure b
        | .query (.enc ad m) st' => match qe with
          | 0 => pure false
          | qe' + 1 => if (ad, m) ∈ seen then pure false else
              ProbOracleComp.sample (blindMraeLoop H f0 f1 a true B qe' qd ((ad, m) :: seen)
                ((ad, sivEncPair f0 f1 ad m) :: log) (some (st', .enc (sivEncPair f0 f1 ad m))))
        | .query (.dec ad ct) st' => match qd with
          | 0 => pure false
          | qd' + 1 => if (ad, ct) ∈ log then pure false else
              ProbOracleComp.sample (blindMraeLoop H f0 f1 a true B qe qd' seen log
                (some (st', .dec (sivDecPair f0 f1 ad ct))))).run fun x => pure (H x)] := by
  rw [blindMraeLoop, run_bind]
  refine congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun resp => ?_))
  cases resp with
  | done _ => rfl
  | query q _ =>
    cases q with
    | enc ad m =>
      cases qe with
      | zero => rfl
      | succ _ => by_cases h : (ad, m) ∈ seen <;> simp [h, run_sample, run_pure]
    | dec ad ct =>
      cases qd with
      | zero => rfl
      | succ _ => by_cases h : (ad, ct) ∈ log <;> simp [h, run_sample, run_pure]

/-- Two-sided distance between the planted real MRAE loop and the blind MRAE loop is at most the
key-hit probability `Pr[hitMraeLoop ...]`. -/
public theorem abs_mraeReal_plant_sub_blind_le {Salt K AD State : Type} {ivLen msgLen : ℕ}
    [DecidableEq Salt] [DecidableEq K] [DecidableEq AD]
    (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen)
    (f : ((AD × BitString msgLen) ⊕ BitString ivLen) → SivCiphertext ivLen msgLen)
    (a : Salt) (k : K)
    (B : Salt × Option (State × SivMraeReply ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivMraeAction AD ivLen msgLen State)) :
    ∀ (qe qd : ℕ) (seen : List (AD × BitString msgLen))
      (log : List (AD × SivCiphertext ivLen msgLen))
      (st : Option (State × SivMraeReply ivLen msgLen)),
      |Pr[(saltedSivMraeRealLoop a k B qe qd seen log st).run
            fun x => pure (plantOracle a k H f x)] -
        Pr[blindMraeLoop H (fun x => (f (.inl x)).1) (fun iv => (f (.inr iv)).2)
            a true B qe qd seen log st]| ≤
        Pr[hitMraeLoop H f a k B qe qd seen log st]
  | qe, qd, seen, log, st => by
    let f0 := fun x => (f (.inl x)).1
    let f1 := fun iv => (f (.inr iv)).2
    rw [saltedSivMraeRealLoop, blindMraeLoop_eq_bind_sample, hitMraeLoop]
    refine abs_plant_step_le H f a k _ _ _ fun resp => ?_
    cases resp with
    | done b => simp [run_pure]
    | query q st' =>
      cases q with
      | enc ad m =>
        cases qe with
        | zero => simp [run_pure]
        | succ qe' =>
          by_cases hmem : (ad, m) ∈ seen
          · simp [hmem, run_pure]
          · have hih := abs_mraeReal_plant_sub_blind_le H f a k B qe' qd
              ((ad, m) :: seen) ((ad, sivEncPair f0 f1 ad m) :: log)
              (some (st', .enc (sivEncPair f0 f1 ad m)))
            simpa [hmem, run_bind, run_sivEncM, run_sample, sivEnc, sivEncPair, f0, f1] using hih
      | dec ad ct =>
        cases qd with
        | zero => simp [run_pure]
        | succ qd' =>
          by_cases hmem : (ad, ct) ∈ log
          · simp [hmem, run_pure]
          · have hih := abs_mraeReal_plant_sub_blind_le H f a k B qe qd'
              seen log (some (st', .dec (sivDecPair f0 f1 ad ct)))
            simpa [hmem, run_bind, run_sivDecM, run_sample, sivDec, sivDecPair, f0, f1] using hih
termination_by qe qd => qe + qd

/-- Summing the MRAE key-hit probability over all keys `k : K` gives at most `(qe + qd + 1) * T`.
-/
public theorem sum_hitMraeLoop_le {Salt K AD State : Type} {ivLen msgLen T : ℕ}
    [Fintype K] [DecidableEq Salt] [DecidableEq K] [DecidableEq AD]
    (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen)
    (f : ((AD × BitString msgLen) ⊕ BitString ivLen) → SivCiphertext ivLen msgLen) (a : Salt)
    {B : Salt × Option (State × SivMraeReply ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivMraeAction AD ivLen msgLen State)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (qe qd : ℕ) (seen : List (AD × BitString msgLen))
      (log : List (AD × SivCiphertext ivLen msgLen))
      (st : Option (State × SivMraeReply ivLen msgLen)),
      ∑ k : K, Pr[hitMraeLoop H f a k B qe qd seen log st] ≤ (((qe + qd + 1) * T : ℕ) : ℝ)
  | qe, qd, seen, log, st => by
    unfold hitMraeLoop
    refine (sum_evalFlag_le H a (hB (a, st)) _ (C := (((qe + qd) * T : ℕ) : ℝ))
      fun resp => ?_).trans_eq (by
        push_cast
        ring)
    have h0 : ∑ _k : K, Pr[(pure false : ProbComp Bool)] ≤ (((qe + qd) * T : ℕ) : ℝ) := by
      simp only [ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero, Finset.sum_const_zero]
      positivity
    cases resp with
    | done _ => exact h0
    | query q st' =>
      cases q with
      | enc ad m =>
        cases qe with
        | zero => exact h0
        | succ qe' =>
          dsimp only
          split_ifs
          · exact h0
          · refine (sum_hitMraeLoop_le H f a hB qe' qd _ _ _).trans_eq ?_
            have : qe' + qd + 1 = qe' + 1 + qd := by omega
            rw [this]
      | dec ad ct =>
        cases qd with
        | zero => exact h0
        | succ qd' =>
          dsimp only
          split_ifs
          · exact h0
          · refine (sum_hitMraeLoop_le H f a hB qe qd' _ _ _).trans_eq ?_
            have : qe + qd' + 1 = qe + (qd' + 1) := by omega
            rw [this]
termination_by qe qd => qe + qd

/-! ### Identical-Until-Bad Decryption-Rejection Bound -/

/-- Pointwise identical-until-bad bound between real-decryption and always-`none` blind MRAE. -/
public theorem abs_blindMrae_sub_decNone_le {Salt K AD State : Type} {ivLen msgLen : ℕ}
    [DecidableEq AD] (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen)
    (f0 : AD × BitString msgLen → BitString ivLen) (f1 : BitString ivLen → BitString msgLen)
    (a : Salt)
    (B : Salt × Option (State × SivMraeReply ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivMraeAction AD ivLen msgLen State)) :
    ∀ (qe qd : ℕ) (seen : List (AD × BitString msgLen))
      (log : List (AD × SivCiphertext ivLen msgLen))
      (st : Option (State × SivMraeReply ivLen msgLen)),
      |Pr[blindMraeLoop H f0 f1 a true B qe qd seen log st] -
        Pr[blindMraeLoop H f0 f1 a false B qe qd seen log st]| ≤
        Pr[blindBadDecLoop H f0 f1 a B qe qd seen log st]
  | qe, qd, seen, log, st => by
    unfold blindMraeLoop blindBadDecLoop
    refine abs_run_pure_bind_sub_le H (B (a, st)) _ _ _ fun resp => ?_
    cases resp with
    | done b =>
      simp only [sub_self, abs_zero]
      exact ENNReal.toReal_nonneg
    | query q st' =>
      cases q with
      | enc ad m =>
        cases qe with
        | zero =>
          simp only [sub_self, abs_zero]
          exact ENNReal.toReal_nonneg
        | succ qe' =>
          dsimp only
          split_ifs
          · simp only [sub_self, abs_zero]
            exact ENNReal.toReal_nonneg
          · exact abs_blindMrae_sub_decNone_le H f0 f1 a B qe' qd _ _ _
      | dec ad ct =>
        cases qd with
        | zero =>
          simp only [sub_self, abs_zero]
          exact ENNReal.toReal_nonneg
        | succ qd' =>
          dsimp only
          by_cases hmem : (ad, ct) ∈ log
          · simp only [hmem, ↓reduceIte, sub_self, abs_zero]
            exact ENNReal.toReal_nonneg
          · by_cases hs : (sivDecPair f0 f1 ad ct).isSome
            · simp only [hmem, ↓reduceIte, hs, ProbComp.eval_pure, PMF.pure_apply,
                ENNReal.toReal_one]
              simpa only [Game.coe_advantage, Game.coe_succProbability] using
                NNReal.coe_le_one.mpr (Game.advantage_le_one (ProbComp.eval _) (ProbComp.eval _))
            · have hnone : sivDecPair f0 f1 ad ct = none := Option.not_isSome_iff_eq_none.mp hs
              simp only [hmem, ↓reduceIte, Bool.false_eq_true, hnone]
              exact abs_blindMrae_sub_decNone_le H f0 f1 a B qe qd' seen log (some (st', .dec none))
termination_by qe qd => qe + qd

private theorem prob_blindBadDec_step_le {AD : Type} {ivLen msgLen P0 P1 : ℕ}
    [Fintype AD] [DecidableEq AD]
    (O0 : BitFixingOracle (AD × BitString msgLen) (BitString ivLen) P0)
    (O1 : BitFixingOracle (BitString ivLen) (BitString msgLen) P1)
    (log : List (AD × SivCiphertext ivLen msgLen)) (hinv : SivCacheInv O0 O1 log)
    (ad : AD) (ct : SivCiphertext ivLen msgLen) (hmem : (ad, ct) ∉ log) (qd' : ℕ)
    (rest : (AD × BitString msgLen → BitString ivLen) →
      (BitString ivLen → BitString msgLen) → ProbComp Bool)
    (hrest : ∑ f0, (O0.toPMF f0).toReal * ∑ f1, (O1.toPMF f1).toReal * Pr[rest f0 f1] ≤
      (qd' : ℝ) / (2 : ℝ) ^ ivLen) :
    ∑ f0, (O0.toPMF f0).toReal * ∑ f1, (O1.toPMF f1).toReal *
      Pr[if (sivDecPair f0 f1 ad ct).isSome then pure true else rest f0 f1] ≤
      ((qd' + 1 : ℕ) : ℝ) / (2 : ℝ) ^ ivLen := by
  have hpt (f0 : AD × BitString msgLen → BitString ivLen)
      (f1 : BitString ivLen → BitString msgLen) :
      Pr[if (sivDecPair f0 f1 ad ct).isSome then pure true else rest f0 f1] ≤
        (if (sivDecPair f0 f1 ad ct).isSome then (1 : ℝ) else 0) + Pr[rest f0 f1] := by
    split_ifs
    · simp only [ProbComp.eval_pure, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one]
      exact le_add_of_nonneg_right ENNReal.toReal_nonneg
    · simp only [zero_add, le_refl]
  refine (Finset.sum_le_sum fun f0 _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun f1 _ => mul_le_mul_of_nonneg_left (hpt f0 f1)
      ENNReal.toReal_nonneg) ENNReal.toReal_nonneg).trans ?_
  simp only [mul_add, Finset.sum_add_distrib]
  have h1 := sivDec_hit_prob_le O0 O1 log hinv ad ct hmem
  rw [Nat.cast_succ, add_div]
  linarith

private theorem sum_mul_prod_eq {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (g : ι → κ → ℝ) :
    ∑ i, a i * ∑ j, b j * g i j = ∑ x : ι × κ, (a x.1 * b x.2) * g x.1 x.2 := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  exact (Fintype.sum_prod_type' _).symm

private theorem sum_o0_o1_run_bind_le {D R α ι κ : Type} [Fintype ι] [Fintype κ]
    (H : D → R) (p : ProbOracleComp (fun _ : D => R) α) (a : ι → ℝ) (b : κ → ℝ)
    (next : ι → κ → α → ProbComp Bool) {C : ℝ}
    (hstep : ∀ v, ∑ i, a i * ∑ j, b j * Pr[next i j v] ≤ C) :
    ∑ i, a i * ∑ j, b j * Pr[p.run (fun x => pure (H x)) >>= next i j] ≤ C := by
  rw [sum_mul_prod_eq]
  refine sum_run_pure_bind_le H p (fun x : ι × κ => next x.1 x.2)
    (fun x : ι × κ => a x.1 * b x.2) fun v => ?_
  rw [Fintype.sum_prod_type]
  simpa only [mul_assoc, ← Finset.mul_sum] using hstep v

private theorem abs_sum_o0_o1_run_bind_sub_le {D R α ι κ : Type} [Fintype ι] [Fintype κ]
    (H : D → R) (p : ProbOracleComp (fun _ : D => R) α) (a : ι → ℝ) (b : κ → ℝ)
    (next1 : ι → κ → α → ProbComp Bool) (next2 : α → ProbComp Bool) {C : ℝ}
    (hstep : ∀ v, |∑ i, a i * ∑ j, b j * Pr[next1 i j v] - Pr[next2 v]| ≤ C) :
    |∑ i, a i * ∑ j, b j * Pr[p.run (fun x => pure (H x)) >>= next1 i j] -
      Pr[p.run (fun x => pure (H x)) >>= next2]| ≤ C := by
  rw [sum_mul_prod_eq]
  refine abs_sum_run_pure_bind_sub_le H p (fun x : ι × κ => next1 x.1 x.2) next2
    (fun x : ι × κ => a x.1 * b x.2) fun v => ?_
  rw [Fintype.sum_prod_type]
  simpa only [mul_assoc, ← Finset.mul_sum] using hstep v

/-- Under `O0.fixed = seen.toFinset` and `SivCacheInv O0 O1 log`, the probability that any of `qd`
unlogged decryption queries succeeds in `blindBadDecLoop` is at most `qd / 2 ^ ivLen`. -/
public theorem prob_blindBadDecLoop_le {Salt K AD State : Type} {ivLen msgLen P0 P1 : ℕ}
    [Fintype AD] [DecidableEq AD]
    (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen) (a : Salt)
    (B : Salt × Option (State × SivMraeReply ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivMraeAction AD ivLen msgLen State)) :
    ∀ (qe qd : ℕ) (O0 : BitFixingOracle (AD × BitString msgLen) (BitString ivLen) P0)
      (O1 : BitFixingOracle (BitString ivLen) (BitString msgLen) P1)
      (seen : List (AD × BitString msgLen)) (log : List (AD × SivCiphertext ivLen msgLen))
      (st : Option (State × SivMraeReply ivLen msgLen)),
      O0.fixed = seen.toFinset → SivCacheInv O0 O1 log →
      ∑ f0, (O0.toPMF f0).toReal * ∑ f1, (O1.toPMF f1).toReal *
        Pr[blindBadDecLoop H f0 f1 a B qe qd seen log st] ≤ (qd : ℝ) / (2 : ℝ) ^ ivLen
  | qe, qd, O0, O1, seen, log, st, hseen, hinv => by
    unfold blindBadDecLoop
    refine sum_o0_o1_run_bind_le H (B (a, st)) _ _ _ fun resp => ?_
    have h0 : ∑ f0, (O0.toPMF f0).toReal * ∑ f1, (O1.toPMF f1).toReal *
        Pr[(pure false : ProbComp Bool)] ≤ (qd : ℝ) / (2 : ℝ) ^ ivLen := by
      simp only [ProbComp.probability_pure, Bool.false_eq_true, ↓reduceIte,
        mul_zero, Finset.sum_const_zero]
      positivity
    cases resp with
    | done _ => exact h0
    | query q st' => cases q with
      | enc ad m => cases qe with
        | zero => exact h0
        | succ qe' =>
          by_cases hmem : (ad, m) ∈ seen
          · simpa only [hmem, ↓reduceIte] using h0
          · have hfr : (ad, m) ∉ O0.fixed := by rwa [hseen, List.mem_toFinset]
            have hs (iv : BitString ivLen) :
                (fixPoint O0 (ad, m) iv).fixed = ((ad, m) :: seen).toFinset := by
              simp [fixPoint, hseen]
            simpa only [hmem, ↓reduceIte] using
              sum_sivEnc_expect_le O0 O1 ad m hfr
                (fun f0 f1 ct => Pr[blindBadDecLoop H f0 f1 a B qe' qd ((ad, m) :: seen)
                  ((ad, ct) :: log) (some (st', .enc ct))])
                (fun iv hiv => prob_blindBadDecLoop_le H a B qe' qd _ _ _ _ _
                  (hs iv) (hinv.insert_enc_mem hfr hiv))
                (fun iv pad hiv => prob_blindBadDecLoop_le H a B qe' qd _ _ _ _ _
                  (hs iv) (hinv.insert_enc_fresh hfr hiv))
      | dec ad ct => cases qd with
        | zero => exact h0
        | succ qd' =>
          by_cases hmem : (ad, ct) ∈ log
          · simpa only [hmem, ↓reduceIte] using h0
          · simpa only [hmem, ↓reduceIte] using
              prob_blindBadDec_step_le O0 O1 log hinv ad ct hmem qd'
                (fun f0 f1 => blindBadDecLoop H f0 f1 a B qe qd' seen log (some (st', .dec none)))
                (prob_blindBadDecLoop_le H a B qe qd' O0 O1 seen log _ hseen hinv)
termination_by qe qd => qe + qd

/-! ### Lazy IV-Collision Distance Between Dec-None Real and Ideal MRAE -/

private theorem abs_sivEnc_ideal_iv_fresh {AD : Type} {ivLen msgLen P0 P1 : ℕ}
    [Fintype AD] [DecidableEq AD]
    (O0 : BitFixingOracle (AD × BitString msgLen) (BitString ivLen) P0)
    (O1 : BitFixingOracle (BitString ivLen) (BitString msgLen) P1)
    (ad : AD) (m : BitString msgLen) (iv : BitString ivLen) (hiv : iv ∉ O1.fixed)
    (g1 : (AD × BitString msgLen → BitString ivLen) → (BitString ivLen → BitString msgLen) →
      SivCiphertext ivLen msgLen → ℝ) (g2 : SivCiphertext ivLen msgLen → ℝ) {M : ℝ}
    (hstep : ∀ c : BitString msgLen,
      |(∑ f0, ((fixPoint O0 (ad, m) iv).toPMF f0).toReal *
          ∑ f1, ((fixPoint O1 iv (m + c)).toPMF f1).toReal * g1 f0 f1 (iv, c)) - g2 (iv, c)| ≤ M) :
    |(∑ f0, ((fixPoint O0 (ad, m) iv).toPMF f0).toReal *
        ∑ f1, (O1.toPMF f1).toReal * g1 f0 f1 (sivEncPair f0 f1 ad m)) -
      ((2 : ℝ) ^ msgLen)⁻¹ * ∑ c : BitString msgLen, g2 (iv, c)| ≤ M := by
  rw [sum_sivEnc_fresh_eq O0 O1 ad m iv hiv g1, ← (Equiv.sum_comp (Equiv.addLeft m) _)]
  simp only [Equiv.coe_addLeft, BitString.add_cancel_left]
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
  exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun c _ => hstep c)) (by positivity)).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, BitString.card,
        Nat.cast_pow, Nat.cast_ofNat]
      exact inv_mul_cancel_left₀ (by positivity) M)

private theorem iv_coll_bound_nonneg (ivLen p qe : ℕ) :
    0 ≤ ((qe : ℝ) * (2 * (p : ℝ) + (qe : ℝ) - 1)) / (2 * (2 : ℝ) ^ ivLen) := by
  have : 0 ≤ (qe : ℝ) * (2 * (p : ℝ) + (qe : ℝ) - 1) := by
    cases qe with
    | zero => simp
    | succ n =>
      push_cast
      nlinarith
  positivity

private theorem abs_sivEnc_ideal_step_le {AD : Type} {ivLen msgLen P0 P1 : ℕ}
    [Fintype AD] [DecidableEq AD]
    (O0 : BitFixingOracle (AD × BitString msgLen) (BitString ivLen) P0)
    (O1 : BitFixingOracle (BitString ivLen) (BitString msgLen) P1)
    (ad : AD) (m : BitString msgLen) (hfresh : (ad, m) ∉ O0.fixed)
    (g1 : (AD × BitString msgLen → BitString ivLen) → (BitString ivLen → BitString msgLen) →
      SivCiphertext ivLen msgLen → ℝ) (g2 : SivCiphertext ivLen msgLen → ℝ)
    (hg1 : ∀ f0 f1 ct, 0 ≤ g1 f0 f1 ct ∧ g1 f0 f1 ct ≤ 1)
    (hg2 : ∀ ct, 0 ≤ g2 ct ∧ g2 ct ≤ 1) (qe' : ℕ)
    (hstep : ∀ (iv : BitString ivLen) (c : BitString msgLen), iv ∉ O1.fixed →
      |(∑ f0, ((fixPoint O0 (ad, m) iv).toPMF f0).toReal *
          ∑ f1, ((fixPoint O1 iv (m + c)).toPMF f1).toReal * g1 f0 f1 (iv, c)) - g2 (iv, c)| ≤
        ((qe' : ℝ) * (2 * ((O1.fixed.card + 1 : ℕ) : ℝ) + (qe' : ℝ) - 1)) /
          (2 * (2 : ℝ) ^ ivLen)) :
    |(∑ f0, (O0.toPMF f0).toReal * ∑ f1, (O1.toPMF f1).toReal * g1 f0 f1 (sivEncPair f0 f1 ad m)) -
      ((2 : ℝ) ^ ivLen)⁻¹ * ∑ iv : BitString ivLen,
        ((2 : ℝ) ^ msgLen)⁻¹ * ∑ c : BitString msgLen, g2 (iv, c)| ≤
      (((qe' + 1 : ℕ) : ℝ) * (2 * (O1.fixed.card : ℝ) + ((qe' + 1 : ℕ) : ℝ) - 1)) /
        (2 * (2 : ℝ) ^ ivLen) := by
  set M := ((qe' : ℝ) * (2 * ((O1.fixed.card + 1 : ℕ) : ℝ) + (qe' : ℝ) - 1)) / (2 * (2 : ℝ) ^ ivLen)
  have hM_nn : 0 ≤ M := iv_coll_bound_nonneg ivLen (O1.fixed.card + 1) qe'
  have hpmf {ι : Type} [Fintype ι] (μ : PMF ι) (f : ι → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
      0 ≤ ∑ x, (μ x).toReal * f x ∧ ∑ x, (μ x).toReal * f x ≤ 1 :=
    ⟨Finset.sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (hf x).1,
     (Finset.sum_le_sum fun x _ => mul_le_of_le_one_right ENNReal.toReal_nonneg (hf x).2).trans_eq
       (Probability.PMF.sum_toReal _)⟩
  rw [toPMF_sum_fresh O0 hfresh, show (Fintype.card (BitString ivLen) : ℝ) = (2 : ℝ) ^ ivLen by
    simp [BitString], ← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
  have hiv_le (iv : BitString ivLen) :
      |(∑ f0, ((fixPoint O0 (ad, m) iv).toPMF f0).toReal *
          ∑ f1, (O1.toPMF f1).toReal * g1 f0 f1 (sivEncPair f0 f1 ad m)) -
        ((2 : ℝ) ^ msgLen)⁻¹ * ∑ c : BitString msgLen, g2 (iv, c)| ≤
        (if iv ∈ O1.fixed then (1 : ℝ) else 0) + M := by
    by_cases hiv : iv ∈ O1.fixed
    · have h1 := hpmf (fixPoint O0 (ad, m) iv).toPMF _ fun f0 =>
        hpmf O1.toPMF _ fun f1 => hg1 f0 f1 (sivEncPair f0 f1 ad m)
      have h2 := hpmf (PMF.uniformOfFintype (BitString msgLen)) (fun c => g2 (iv, c))
        fun c => hg2 (iv, c)
      simp only [Probability.PMF.uniformOfFintype_apply_toReal, BitString.card,
        Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum] at h2
      rw [ite_eq_left hiv]
      exact (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩ : _ ≤ (1 : ℝ)).trans (by linarith)
    · rw [ite_eq_right hiv, zero_add]
      exact abs_sivEnc_ideal_iv_fresh O0 O1 ad m iv hiv g1 g2 fun c => hstep iv c hiv
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun iv _ => hiv_le iv)) (by positivity)).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one, BitString.card,
    Nat.cast_pow, Nat.cast_ofNat]
  dsimp only [M]
  field_simp [show (2 : ℝ) ^ ivLen ≠ 0 by positivity]
  push_cast
  ring

private theorem prob_uniform_sivCt_bind {ivLen msgLen : ℕ}
    (g : SivCiphertext ivLen msgLen → ProbComp Bool) :
    Pr[ProbComp.uniform (SivCiphertext ivLen msgLen) >>= g] =
      ((2 : ℝ) ^ ivLen)⁻¹ * ∑ iv : BitString ivLen,
        ((2 : ℝ) ^ msgLen)⁻¹ * ∑ c : BitString msgLen, Pr[g (iv, c)] := by
  simp only [ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_prod, Nat.cast_mul, mul_inv,
    BitString.card, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
  rw [Fintype.sum_prod_type, mul_assoc]

/-- Distance between the dec-none blind MRAE loop and the ideal MRAE loop is bounded by the
birthday IV-collision term `qe * (2 * |O1.fixed| + qe - 1) / (2 * 2 ^ ivLen)`. -/
public theorem abs_decNone_sub_ideal_le {Salt K AD State : Type} {ivLen msgLen P0 P1 : ℕ}
    [Fintype AD] [DecidableEq AD]
    (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen) (a : Salt)
    (B : Salt × Option (State × SivMraeReply ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivMraeAction AD ivLen msgLen State)) :
    ∀ (qe qd : ℕ) (O0 : BitFixingOracle (AD × BitString msgLen) (BitString ivLen) P0)
      (O1 : BitFixingOracle (BitString ivLen) (BitString msgLen) P1)
      (seen : List (AD × BitString msgLen)) (log : List (AD × SivCiphertext ivLen msgLen))
      (st : Option (State × SivMraeReply ivLen msgLen)), O0.fixed = seen.toFinset →
      |(∑ f0, (O0.toPMF f0).toReal * ∑ f1, (O1.toPMF f1).toReal *
          Pr[blindMraeLoop H f0 f1 a false B qe qd seen log st]) -
        Pr[blindIdealLoop H a B qe qd seen log st]| ≤
        ((qe : ℝ) * (2 * (O1.fixed.card : ℝ) + (qe : ℝ) - 1)) / (2 * (2 : ℝ) ^ ivLen)
  | qe, qd, O0, O1, seen, log, st, hseen => by
    unfold blindMraeLoop blindIdealLoop
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine abs_sum_o0_o1_run_bind_sub_le H (B (a, st)) _ _ _ _ fun resp => ?_
    have hsame (b : Bool) : |(∑ f0, (O0.toPMF f0).toReal *
          ∑ f1, (O1.toPMF f1).toReal * Pr[(pure b : ProbComp Bool)]) -
        Pr[(pure b : ProbComp Bool)]| ≤
        ((qe : ℝ) * (2 * (O1.fixed.card : ℝ) + (qe : ℝ) - 1)) / (2 * (2 : ℝ) ^ ivLen) := by
      simp_rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul, sub_self, abs_zero]
      exact iv_coll_bound_nonneg ivLen O1.fixed.card qe
    cases resp with
    | done b => exact hsame b
    | query q st' => cases q with
      | dec ad ct => cases qd with
        | zero => exact hsame false
        | succ qd' =>
          by_cases hmem : (ad, ct) ∈ log
          · simpa only [hmem, ↓reduceIte] using hsame false
          · simpa only [hmem, ↓reduceIte] using
              abs_decNone_sub_ideal_le H a B qe qd' O0 O1 seen log _ hseen
      | enc ad m => cases qe with
        | zero => exact hsame false
        | succ qe' =>
          by_cases hmem : (ad, m) ∈ seen
          · simpa only [hmem, ↓reduceIte] using hsame false
          · simpa only [hmem, ↓reduceIte, prob_uniform_sivCt_bind] using
              abs_sivEnc_ideal_step_le O0 O1 ad m (by rwa [hseen, List.mem_toFinset])
                (fun f0 f1 ct => Pr[blindMraeLoop H f0 f1 a false B qe' qd ((ad, m) :: seen)
                  ((ad, ct) :: log) (some (st', .enc ct))])
                (fun ct => Pr[blindIdealLoop H a B qe' qd ((ad, m) :: seen) ((ad, ct) :: log)
                  (some (st', .enc ct))])
                (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
                (fun _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
                qe' fun iv c hiv => by
                  simpa only [show (fixPoint O1 iv (m + c)).fixed.card = O1.fixed.card + 1 from
                    Finset.card_insert_of_notMem hiv] using
                    abs_decNone_sub_ideal_le H a B qe' qd (fixPoint O0 (ad, m) iv)
                      (fixPoint O1 iv (m + c)) ((ad, m) :: seen) ((ad, (iv, c)) :: log)
                      (some (st', .enc (iv, c))) (by simp [fixPoint, hseen])
termination_by qe qd => qe + qd

/-- Pure execution of `saltedSivMraeIdealLoop` agrees with `blindIdealLoop`. -/
public theorem run_saltedSivMraeIdealLoop_eq {Salt K AD State : Type} {ivLen msgLen : ℕ}
    [DecidableEq AD] (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen)
    (a : Salt)
    (B : Salt × Option (State × SivMraeReply ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivMraeAction AD ivLen msgLen State)) :
    ∀ (r1 r2 : ℕ) (seen : List (AD × BitString msgLen))
      (log : List (AD × SivCiphertext ivLen msgLen))
      (st : Option (State × SivMraeReply ivLen msgLen)),
      (saltedSivMraeIdealLoop a B r1 r2 seen log st).run (fun x => pure (H x)) =
        blindIdealLoop H a B r1 r2 seen log st
  | r1, r2, seen, log, st => by
    rw [saltedSivMraeIdealLoop, blindIdealLoop, run_bind]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp with
    | done b => rfl
    | query q st' =>
      cases q with
      | enc ad m =>
        cases r1 with
        | zero => rfl
        | succ r1' =>
          dsimp only
          split_ifs
          · rfl
          · rw [run_bind, run_sample]
            exact congrArg (_ >>= ·) (funext fun ct =>
              run_saltedSivMraeIdealLoop_eq H a B r1' r2 _ _ _)
      | dec ad ct =>
        cases r2 with
        | zero => rfl
        | succ r2' =>
          dsimp only
          split_ifs
          · rfl
          · exact run_saltedSivMraeIdealLoop_eq H a B r1 r2' _ _ _
termination_by r1 r2 => r1 + r2

end Cslib.Crypto.AIROM.SaltedSIV
