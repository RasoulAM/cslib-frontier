/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAE.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedAE.IntCtxt
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Foundations.Algebra.BigOperators.IteMem
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `IND$-CPA` and `IND-CCA` Security of Salted Random-Oracle Encrypt-then-MAC AE

This module proves concrete `BF-ROM` and `AI-ROM` `IND$-CPA` and `IND-CCA` bounds and the asymptotic
`IND-CCA` corollary for the domain-separated salted random-oracle Encrypt-then-MAC scheme defined in
`CslibFrontier.Crypto.Models.AIROM.SaltedAE.Defs`, bridging blind `IND-CCA` to blind `IND$-CPA`
via the blind `INT-CTXT` bound from `CslibFrontier.Crypto.Models.AIROM.SaltedAE.IntCtxt`.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedAE_indCpa_le`: concrete `BF-ROM` `IND$-CPA` bound.
* `Cslib.Crypto.AIROM.airom_saltedAE_indCpa_le`: concrete `AI-ROM` `IND$-CPA` bound.
* `Cslib.Crypto.AIROM.bfrom_saltedAE_indCca_le`: concrete `BF-ROM` `IND-CCA` bound.
* `Cslib.Crypto.AIROM.airom_saltedAE_indCca_le`: concrete `AI-ROM` `IND-CCA` bound.
* `Cslib.Crypto.AIROM.negligible_airom_saltedAE_indCca`: asymptotic `AI-ROM` `IND-CCA` security.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

private local instance (priority := low) instFintypeArrow {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] : Fintype (α → β) :=
  @Pi.instFintype α (fun _ => β) _ _ (fun _ => inferInstance)

section BlindCca

variable {Salt K N State : Type} {n : ℕ}

private noncomputable def hitAECcaLoop [Fintype N] [Nonempty N] [DecidableEq Salt] [DecidableEq K]
    (H : SaltedAEDomain Salt K N n → BitString n)
    (f : SaltedAEInput N n → BitString n) (a : Salt) (k : K)
    (B : SaltedAEOnline Salt K N State n) :
    ℕ → List (SaltedAECiphertext N n) → Option (State × SaltedAEReply N n) → ProbComp Bool
  | 0, _, st =>
    Prod.snd <$> (ProbOracleComp.runState (B (a, st)) (flagKeyOracle H a k)).run false
  | r' + 1, log, st => do
    let (resp, hit) ← (ProbOracleComp.runState (B (a, st)) (flagKeyOracle H a k)).run false
    if hit then return true
    else match resp with
      | .inr _ => pure false
      | .inl (.enc m st') => do
        let r ← $ᵗ N
        let ct : SaltedAECiphertext N n := ⟨r, m + f (.inl r), f (.inr (r, m + f (.inl r)))⟩
        hitAECcaLoop H f a k B r' (ct :: log) (some (st', .inl ct))
      | .inl (.dec ct st') =>
        (open scoped Classical in
        if ct ∈ log then hitAECcaLoop H f a k B r' log (some (st', .inr none))
        else if f (.inr (ct.nonce, ct.body)) = ct.tag then
          hitAECcaLoop H f a k B r' log (some (st', .inr (some (ct.body + f (.inl ct.nonce)))))
        else hitAECcaLoop H f a k B r' log (some (st', .inr none)))

private theorem sum_hitAECcaLoop_le [Fintype K] [Fintype N] [Nonempty N]
    [DecidableEq Salt] [DecidableEq K] {T : ℕ}
    (H : SaltedAEDomain Salt K N n → BitString n) (f : SaltedAEInput N n → BitString n)
    (a : Salt) {B : SaltedAEOnline Salt K N State n} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (SaltedAECiphertext N n)) (st : Option (State × SaltedAEReply N n)),
      ∑ k : K, Pr[hitAECcaLoop H f a k B r log st] ≤ (((r + 1) * T : ℕ) : ℝ)
  | 0, log, st => by
    have heq (k : K) : hitAECcaLoop H f a k B 0 log st =
        evalFlag H a k false (B (a, st)) (fun _ => pure false) := by
      unfold hitAECcaLoop evalFlag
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
        | .inl (.enc m st') => ($ᵗ N) >>= fun r =>
            let ct : SaltedAECiphertext N n := ⟨r, m + f (.inl r), f (.inr (r, m + f (.inl r)))⟩
            hitAECcaLoop H f a k B r' (ct :: log) (some (st', .inl ct))
        | .inl (.dec ct st') =>
            (open scoped Classical in
            if ct ∈ log then hitAECcaLoop H f a k B r' log (some (st', .inr none))
            else if f (.inr (ct.nonce, ct.body)) = ct.tag then
              hitAECcaLoop H f a k B r' log (some (st', .inr (some (ct.body + f (.inl ct.nonce)))))
            else hitAECcaLoop H f a k B r' log (some (st', .inr none))))
      (C := (((r' + 1) * T : ℕ) : ℝ)) fun resp => ?_).trans_eq (by
        push_cast
        ring)
    cases resp with
    | inr _ =>
      simp only [ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero, Finset.sum_const_zero]
      positivity
    | inl qry => cases qry with
      | dec ct st' =>
        dsimp only
        split_ifs <;> exact sum_hitAECcaLoop_le H f a hB r' log _
      | enc m st' =>
        simp_rw [ProbComp.probability_bind, ProbComp.eval_uniform,
          Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
        rw [← Finset.mul_sum, Finset.sum_comm]
        exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ =>
          sum_hitAECcaLoop_le H f a hB r' _ _) (by positivity)).trans_eq (by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero (α := N))])

private noncomputable def blindCcaRealLoop [Fintype N] [Nonempty N]
    (H : SaltedAEDomain Salt K N n → BitString n) (f : SaltedAEInput N n → BitString n)
    (a : Salt) (B : SaltedAEOnline Salt K N State n) :
    ℕ → List (SaltedAECiphertext N n) → Option (State × SaltedAEReply N n) → ProbComp Bool
  | 0, _, st => do
    match ← (B (a, st)).run fun x => pure (H x) with
    | .inr b => pure b
    | _ => pure false
  | r' + 1, log, st => do
    match ← (B (a, st)).run fun x => pure (H x) with
    | .inr b => pure b
    | .inl (.enc m st') => do
      let r ← $ᵗ N
      let ct : SaltedAECiphertext N n := ⟨r, m + f (.inl r), f (.inr (r, m + f (.inl r)))⟩
      blindCcaRealLoop H f a B r' (ct :: log) (some (st', .inl ct))
    | .inl (.dec ct st') =>
      (open scoped Classical in
      if ct ∈ log then blindCcaRealLoop H f a B r' log (some (st', .inr none))
      else if f (.inr (ct.nonce, ct.body)) = ct.tag then
        blindCcaRealLoop H f a B r' log (some (st', .inr (some (ct.body + f (.inl ct.nonce)))))
      else blindCcaRealLoop H f a B r' log (some (st', .inr none)))

private noncomputable def blindCcaNullDecLoop [Fintype N] [Nonempty N]
    (H : SaltedAEDomain Salt K N n → BitString n) (a : Salt)
    (B : SaltedAEOnline Salt K N State n) :
    ℕ → Option (State × SaltedAEReply N n) →
      ProbOracleComp (fun _ : SaltedAEInput N n => BitString n) Bool
  | 0, st => do
    match ← ProbOracleComp.sample ((B (a, st)).run fun x => pure (H x)) with
    | .inr b => pure b
    | .inl _ => pure false
  | r' + 1, st => do
    match ← ProbOracleComp.sample ((B (a, st)).run fun x => pure (H x)) with
    | .inr b => pure b
    | .inl (.enc m st') => do
      let r ← ProbOracleComp.sample ($ᵗ N)
      let pad ← ProbOracleComp.query (.inl r)
      let t ← ProbOracleComp.query (.inr (r, m + pad))
      blindCcaNullDecLoop H a B r' (some (st', .inl ⟨r, m + pad, t⟩))
    | .inl (.dec _ st') => blindCcaNullDecLoop H a B r' (some (st', .inr none))

private noncomputable def ccaRealStep [Fintype N] [Nonempty N]
    (a : Salt) (k : K) (B : SaltedAEOnline Salt K N State n) (r' : ℕ)
    (log : List (SaltedAECiphertext N n)) :
    SaltedAEQuery N n State ⊕ Bool →
      ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n) Bool
  | .inr b => pure b
  | .inl (.enc m st') => do
      let r ← ProbOracleComp.sample ($ᵗ N)
      let pad ← ProbOracleComp.query (a, k, Sum.inl r)
      let t ← ProbOracleComp.query (a, k, Sum.inr (r, m + pad))
      saltedAECcaRealLoop a k B r' (⟨r, m + pad, t⟩ :: log) (some (st', .inl ⟨r, m + pad, t⟩))
  | .inl (.dec ct st') =>
      (open scoped Classical in
      if ct ∈ log then saltedAECcaRealLoop a k B r' log (some (st', .inr none))
      else do
        let t' ← ProbOracleComp.query (a, k, Sum.inr (ct.nonce, ct.body))
        if t' = ct.tag then do
          let pad ← ProbOracleComp.query (a, k, Sum.inl ct.nonce)
          saltedAECcaRealLoop a k B r' log (some (st', .inr (some (ct.body + pad))))
        else saltedAECcaRealLoop a k B r' log (some (st', .inr none)))

private noncomputable def ccaBlindStep [Fintype N] [Nonempty N]
    (H : SaltedAEDomain Salt K N n → BitString n) (f : SaltedAEInput N n → BitString n)
    (a : Salt) (B : SaltedAEOnline Salt K N State n) (r' : ℕ)
    (log : List (SaltedAECiphertext N n)) :
    SaltedAEQuery N n State ⊕ Bool →
      ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n) Bool
  | .inr b => pure b
  | .inl (.enc m st') => ProbOracleComp.sample <| ($ᵗ N) >>= fun r =>
      let ct : SaltedAECiphertext N n := ⟨r, m + f (.inl r), f (.inr (r, m + f (.inl r)))⟩
      blindCcaRealLoop H f a B r' (ct :: log) (some (st', .inl ct))
  | .inl (.dec ct st') => ProbOracleComp.sample <|
      open scoped Classical in
      if ct ∈ log then blindCcaRealLoop H f a B r' log (some (st', .inr none))
      else if f (.inr (ct.nonce, ct.body)) = ct.tag then
        blindCcaRealLoop H f a B r' log (some (st', .inr (some (ct.body + f (.inl ct.nonce)))))
      else blindCcaRealLoop H f a B r' log (some (st', .inr none))

private theorem abs_saltedAECcaRealLoop_plant_sub_blind_le
    [Fintype N] [Nonempty N] [DecidableEq Salt] [DecidableEq K]
    (H : SaltedAEDomain Salt K N n → BitString n) (f : SaltedAEInput N n → BitString n)
    (a : Salt) (k : K) (B : SaltedAEOnline Salt K N State n) :
    ∀ (r : ℕ) (log : List (SaltedAECiphertext N n)) (st : Option (State × SaltedAEReply N n)),
      |Pr[(saltedAECcaRealLoop a k B r log st).run
            fun x => pure (plantOracle a k H f x)] -
        Pr[blindCcaRealLoop H f a B r log st]| ≤ Pr[hitAECcaLoop H f a k B r log st]
  | 0, log, st => by
    let c : SaltedAEQuery N n State ⊕ Bool →
        ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n) Bool
      | .inr b => pure b
      | .inl _ => pure false
    have h0 : Pr[blindCcaRealLoop H f a B 0 log st] =
        Pr[(B (a, st) >>= c).run fun x => pure (H x)] := by
      rw [blindCcaRealLoop, run_bind]
      exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun r => by cases r <;> simp [c]))
    have hh : Pr[hitAECcaLoop H f a k B 0 log st] =
        Pr[evalFlag H a k false (B (a, st)) fun _ => pure false] := by
      rw [hitAECcaLoop, evalFlag, map_eq_pure_bind]
      exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun ⟨_, hit⟩ => by cases hit <;> rfl))
    rw [saltedAECcaRealLoop, h0, hh]
    exact abs_plant_step_le H f a k c c _ fun resp => by cases resp <;> simp [c]
  | r' + 1, log, st => by
    let h : SaltedAEQuery N n State ⊕ Bool → ProbComp Bool
      | .inr _ => pure false
      | .inl (.enc m st') => ($ᵗ N) >>= fun r =>
          let ct : SaltedAECiphertext N n := ⟨r, m + f (.inl r), f (.inr (r, m + f (.inl r)))⟩
          hitAECcaLoop H f a k B r' (ct :: log) (some (st', .inl ct))
      | .inl (.dec ct st') =>
          (open scoped Classical in
          if ct ∈ log then hitAECcaLoop H f a k B r' log (some (st', .inr none))
          else if f (.inr (ct.nonce, ct.body)) = ct.tag then
            hitAECcaLoop H f a k B r' log (some (st', .inr (some (ct.body + f (.inl ct.nonce)))))
          else hitAECcaLoop H f a k B r' log (some (st', .inr none)))
    have ha : saltedAECcaRealLoop a k B (r' + 1) log st = B (a, st) >>= ccaRealStep a k B r' log :=
      congrArg (B (a, st) >>= ·) (funext fun resp => by
        cases resp with
        | inr _ => rfl
        | inl qry => cases qry <;> rfl)
    have hb : Pr[blindCcaRealLoop H f a B (r' + 1) log st] =
        Pr[(B (a, st) >>= ccaBlindStep H f a B r' log).run fun x => pure (H x)] := by
      rw [blindCcaRealLoop, run_bind]
      exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun resp => by
        cases resp with
        | inr _ => simp [ccaBlindStep]
        | inl qry => cases qry <;> simp [ccaBlindStep]))
    rw [ha, hb]
    refine abs_plant_step_le H f a k _ _ h fun resp => ?_
    cases resp with
    | inr _ => simp [ccaRealStep, ccaBlindStep, h]
    | inl qry => cases qry with
      | dec ct st' =>
        dsimp only [ccaRealStep, ccaBlindStep, h]
        split_ifs <;> simpa [plantOracle, *] using
          abs_saltedAECcaRealLoop_plant_sub_blind_le H f a k B r' log _
      | enc m st' =>
        simp only [ccaRealStep, ccaBlindStep, h, plantOracle, run_bind, run_sample,
          run_query, and_self, ↓reduceIte, pure_bind]
        simp only [ProbComp.probability_bind, ProbComp.eval_uniform,
          Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul, ← mul_sub,
          abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card N : ℝ)⁻¹),
          ← Finset.sum_sub_distrib]
        exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun r _ =>
            abs_saltedAECcaRealLoop_plant_sub_blind_le H f a k B r' _ _)) (by positivity)

private theorem eval_true_eq_one_of_prob_eq_one {p : ProbComp Bool} (h : Pr[p] = 1) :
    ProbComp.eval p true = 1 :=
  (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm.trans (by rw [h, ENNReal.ofReal_one])

private theorem blindIntCtxtRawLoop_true [Fintype N] [Nonempty N]
    (H : SaltedAEDomain Salt K N n → BitString n) (f : SaltedAEInput N n → BitString n)
    (a : Salt) (B : SaltedAEOnline Salt K N State n) :
    ∀ (r : ℕ) (log : List (SaltedAECiphertext N n)) (st : Option (State × SaltedAEReply N n)),
      Pr[saltedAEBlindIntCtxtRawLoop H f a B r log st true] = 1
  | 0, _, _ => by simp [saltedAEBlindIntCtxtRawLoop]
  | r' + 1, log, st => by
    rw [saltedAEBlindIntCtxtRawLoop, ProbComp.eval_bind,
      Probability.PMF.bind_apply_of_forall (b := true) (c := 1)]
    · simp
    · intro resp
      cases resp with
      | inr _ => simp [ProbComp.eval_pure]
      | inl qry => cases qry with
        | dec _ _ =>
          simpa [Bool.true_or] using
            eval_true_eq_one_of_prob_eq_one (blindIntCtxtRawLoop_true H f a B r' log _)
        | enc _ _ =>
          rw [ProbComp.eval_bind, Probability.PMF.bind_apply_of_forall (b := true) (c := 1)]
          intro _
          exact eval_true_eq_one_of_prob_eq_one (blindIntCtxtRawLoop_true H f a B r' _ _)

private theorem abs_blindCcaReal_sub_nullDec_le [Fintype N] [Nonempty N]
    (H : SaltedAEDomain Salt K N n → BitString n) (f : SaltedAEInput N n → BitString n)
    (a : Salt) (B : SaltedAEOnline Salt K N State n) :
    ∀ (r : ℕ) (log : List (SaltedAECiphertext N n)) (st : Option (State × SaltedAEReply N n)),
      |Pr[blindCcaRealLoop H f a B r log st] -
        Pr[(blindCcaNullDecLoop H a B r st).run fun x => pure (f x)]| ≤
        Pr[saltedAEBlindIntCtxtRawLoop H f a B r log st false]
  | 0, log, st => by
    have heq : Pr[blindCcaRealLoop H f a B 0 log st] =
        Pr[(blindCcaNullDecLoop H a B 0 st).run fun x => pure (f x)] := by
      rw [blindCcaRealLoop, blindCcaNullDecLoop, run_bind, run_sample]
      exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun resp => by cases resp <;> simp))
    rw [heq, sub_self, abs_zero]
    positivity
  | r' + 1, log, st => by
    rw [blindCcaRealLoop, blindCcaNullDecLoop, saltedAEBlindIntCtxtRawLoop, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_bind, ProbComp.eval_bind,
      ← Game.coe_succProbability ((ProbComp.eval _).bind _),
      ← Game.coe_succProbability ((ProbComp.eval _).bind _), ← Game.coe_advantage,
      ← Game.coe_succProbability ((ProbComp.eval _).bind _)]
    refine NNReal.coe_le_coe.mpr
      (Game.advantage_bind_le_succProbability_bind _ _ _ _ fun resp => ?_)
    have of_abs {p1 p2 p3 : ProbComp Bool} (h : |Pr[p1] - Pr[p2]| ≤ Pr[p3]) :
        ProbComp.eval p1 true ≤ ProbComp.eval p2 true + ProbComp.eval p3 true ∧
          ProbComp.eval p2 true ≤ ProbComp.eval p1 true + ProbComp.eval p3 true := by
      have h12 := abs_sub_le_iff.mp h
      constructor
      · ennreal_to_real
        linarith [h12.1]
      · ennreal_to_real
        linarith [h12.2]
    cases resp with
    | inr _ => simp
    | inl qry => cases qry with
      | enc m st' =>
        refine of_abs ?_
        simp only [run_bind, run_sample, run_query, pure_bind]
        simp only [ProbComp.probability_bind, ProbComp.eval_uniform,
          Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul, ← mul_sub,
          abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card N : ℝ)⁻¹),
          ← Finset.sum_sub_distrib]
        exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun r _ => abs_blindCcaReal_sub_nullDec_le H f a B r' _ _))
          (by positivity)
      | dec ct st' =>
        by_cases hmem : ct ∈ log
        · simpa [hmem] using of_abs (abs_blindCcaReal_sub_nullDec_le H f a B r' log _)
        · by_cases htag : f (.inr (ct.nonce, ct.body)) = ct.tag
          · simp only [hmem, htag, ↓reduceIte, not_false_eq_true, and_self, decide_true,
              Bool.false_or,
              eval_true_eq_one_of_prob_eq_one (blindIntCtxtRawLoop_true H f a B r' log _)]
            exact ⟨(PMF.coe_le_one _ _).trans le_add_self, (PMF.coe_le_one _ _).trans le_add_self⟩
          · simpa [hmem, htag] using of_abs (abs_blindCcaReal_sub_nullDec_le H f a B r' log _)

private theorem abs_cylinderAcc_blindEnc_used_le [Fintype N] [DecidableEq N]
    (J : Finset (SaltedAEInput N n)) (z : SaltedAEInput N n → BitString n)
    (p : ProbOracleComp (fun _ : SaltedAEInput N n => BitString n) Bool) (q0 : ProbComp Bool) :
    |cylinderAcc (uniformOracle (SaltedAEInput N n) (BitString n)) J z p -
      (1 / (2 ^ n : ℝ) ^ J.card) * Pr[q0]| ≤ 1 / (2 ^ n : ℝ) ^ J.card := by
  have h1 : cylinderAcc (uniformOracle (SaltedAEInput N n) (BitString n)) J z p ≤
      1 / (2 ^ n : ℝ) ^ J.card :=
    (cylinderAcc_le_cylinder (uniformOracle (SaltedAEInput N n) (BitString n)) J z p).trans_eq (by
      rw [uniformOracle_cylinder_toReal]
      simp [BitString])
  have h2 : (1 / (2 ^ n : ℝ) ^ J.card) * Pr[q0] ≤ 1 / (2 ^ n : ℝ) ^ J.card :=
    mul_le_of_le_one_right (by positivity) (Probability.PMF.toReal_apply_le_one _ _)
  exact abs_sub_le_iff.mpr
    ⟨by linarith [show 0 ≤ (1 / (2 ^ n : ℝ) ^ J.card) * Pr[q0] by positivity],
     by linarith [cylinderAcc_nonneg (uniformOracle (SaltedAEInput N n) (BitString n)) J z p]⟩

private theorem abs_cylinderAcc_query_unif_le [Fintype N] [DecidableEq N]
    (e : BitString n ≃ BitString n) (J : Finset (SaltedAEInput N n))
    (z : SaltedAEInput N n → BitString n) {x : SaltedAEInput N n} (hx : x ∉ J)
    (p : BitString n → ProbOracleComp (fun _ : SaltedAEInput N n => BitString n) Bool)
    (q : BitString n → ProbComp Bool) {B : ℝ}
    (h : ∀ u, |cylinderAcc (uniformOracle (SaltedAEInput N n) (BitString n)) (insert x J)
        (Function.update z x u) (p u) - (1 / (2 ^ n : ℝ) ^ (J.card + 1)) * Pr[q (e u)]| ≤
        B / (2 ^ n : ℝ) ^ (J.card + 1)) :
    |cylinderAcc (uniformOracle (SaltedAEInput N n) (BitString n)) J z
        (ProbOracleComp.query x >>= p) -
      (1 / (2 ^ n : ℝ) ^ J.card) * Pr[($ᵗ BitString n) >>= q]| ≤ B / (2 ^ n : ℝ) ^ J.card := by
  have hcard : (Fintype.card (BitString n) : ℝ) = (2 ^ n : ℝ) := by simp [BitString]
  change |cylinderAcc _ J z (OracleComp.query (Sum.inr x) >>= p) - _| ≤ _
  rw [cylinderAcc_split_coord _ z hx, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, hcard,
    ← Equiv.sum_comp e (fun c => Pr[q c]), Finset.sum_div, Finset.mul_sum,
    show ∑ u, (1 / (2 ^ n : ℝ) ^ J.card) * (Pr[q (e u)] / (2 ^ n : ℝ)) =
      ∑ u, (1 / (2 ^ n : ℝ) ^ (J.card + 1)) * Pr[q (e u)] from
      Finset.sum_congr rfl fun u _ => by
        rw [pow_succ, one_div, one_div, div_eq_mul_inv, mul_inv]
        ring, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul Finset.univ _ _ fun u _ => h u).trans_eq ?_)
  rw [Finset.card_univ, nsmul_eq_mul, hcard, pow_succ]
  field_simp [(by positivity : (0 : ℝ) < (2 ^ n : ℝ)).ne']

private theorem abs_cylinderAcc_pure_bool [Fintype N] [DecidableEq N]
    (J : Finset (SaltedAEInput N n)) (z : SaltedAEInput N n → BitString n) (b : Bool) :
    |cylinderAcc (uniformOracle (SaltedAEInput N n) (BitString n)) J z (pure b) -
      (1 / (2 ^ n : ℝ) ^ J.card) * Pr[pure b]| = 0 := by
  cases b <;> simp only [cylinderAcc_pure_false, cylinderAcc_pure_true,
    uniformOracle_cylinder_toReal, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, one_div, ProbComp.eval_pure, PMF.pure_apply,
    Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero, ENNReal.toReal_one, mul_zero,
    mul_one, sub_self, abs_zero]

private theorem abs_cylinderAcc_blindNullDec_sub_ideal_le [Fintype N] [Nonempty N] [DecidableEq N]
    (H : SaltedAEDomain Salt K N n → BitString n) (a : Salt) (B : SaltedAEOnline Salt K N State n) :
    ∀ (r : ℕ) (used : Finset N) (st : Option (State × SaltedAEReply N n))
      (J : Finset (SaltedAEInput N n)) (z : SaltedAEInput N n → BitString n),
      (∀ x ∈ J, Sum.elim id Prod.fst x ∈ used) →
      |cylinderAcc (uniformOracle (SaltedAEInput N n) (BitString n)) J z
          (blindCcaNullDecLoop H a B r st) - (1 / (2 ^ n : ℝ) ^ J.card) *
            Pr[(saltedAECcaIdealLoop a B r st).run fun x => pure (H x)]| ≤
        ((used.card * r + r.choose 2 : ℕ) : ℝ) / ((Fintype.card N : ℝ) * (2 ^ n : ℝ) ^ J.card)
  | 0, _, st, J, z, _ => by
    rw [blindCcaNullDecLoop, saltedAECcaIdealLoop, run_bind]
    refine (abs_cylinderAcc_sample_sub_le _ J z _ _ _ fun resp => ?_).trans (by positivity)
    cases resp with
    | inl _ => simp [cylinderAcc_pure_false]
    | inr b => simpa [run_pure] using (abs_cylinderAcc_pure_bool J z b).le
  | r' + 1, used, st, J, z, hinv => by
    rw [blindCcaNullDecLoop, saltedAECcaIdealLoop, run_bind]
    refine abs_cylinderAcc_sample_sub_le _ J z _ _ _ fun resp => ?_
    cases resp with
    | inr b => simpa [run_pure] using (abs_cylinderAcc_pure_bool J z b).trans_le (by positivity)
    | inl qry => cases qry with
      | dec _ _ =>
        exact (abs_cylinderAcc_blindNullDec_sub_ideal_le H a B r' used _ J z hinv).trans
          (by gcongr <;> exact Nat.le_succ r')
      | enc m st' =>
        let B0 : ℝ := (((used.card + 1) * r' + r'.choose 2 : ℕ) : ℝ) / (Fintype.card N : ℝ)
        rw [cylinderAcc_sample_unif_eq, run_bind, run_sample, ProbComp.probability_bind,
          ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div,
          div_eq_inv_mul (∑ _, _), mul_left_comm (1 / (2 ^ n : ℝ) ^ J.card),
          Finset.mul_sum (s := Finset.univ)
            (a := 1 / (2 ^ n : ℝ) ^ J.card), ← mul_sub, abs_mul, abs_of_nonneg (by positivity),
          ← Finset.sum_sub_distrib]
        have hite : ∑ r : N, ((if r ∈ used then (1 : ℝ) else B0) / (2 ^ n : ℝ) ^ J.card) ≤
            (used.card : ℝ) / (2 ^ n : ℝ) ^ J.card +
              (Fintype.card N : ℝ) * (B0 / (2 ^ n : ℝ) ^ J.card) := by
          rw [← Finset.sum_div, Fintype.sum_ite_mem_const, mul_one, add_div, mul_div_assoc]
          gcongr
          exact sub_le_self _ (Nat.cast_nonneg (α := ℝ) used.card)
        refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum fun r _ => ?_).trans hite) (by positivity)).trans_eq ?_
        · by_cases hr : r ∈ used
          · rw [ite_eq_left hr]
            apply abs_cylinderAcc_blindEnc_used_le
          · rw [ite_eq_right hr, run_bind, run_sample]
            have h1J : Sum.inl r ∉ J := fun h => hr (by simpa using hinv _ h)
            refine abs_cylinderAcc_query_unif_le (.addLeft m) J z h1J _ _ (B := B0) fun pad => ?_
            have h2J : Sum.inr (r, m + pad) ∉ insert (.inl r) J := fun h =>
              (Finset.mem_insert.mp h).elim (by simp) fun hm => hr (by simpa using hinv _ hm)
            rw [← Finset.card_insert_of_notMem h1J, run_bind, run_sample]
            refine abs_cylinderAcc_query_unif_le (.refl _) _ _ h2J _ _ (B := B0) fun t => ?_
            simpa [Finset.card_insert_of_notMem h1J, Finset.card_insert_of_notMem h2J,
              Finset.card_insert_of_notMem hr, B0, div_div, mul_comm (Fintype.card N : ℝ)] using
              abs_cylinderAcc_blindNullDec_sub_ideal_le H a B r' (insert r used)
                (some (st', .inl ⟨r, m + pad, t⟩))
                (insert (.inr (r, m + pad)) (insert (.inl r) J))
                (Function.update (Function.update z (.inl r) pad) (.inr (r, m + pad)) t)
                fun x hx => (Finset.mem_insert.mp hx).elim (fun h => by simp [h]) fun hx1 =>
                  (Finset.mem_insert.mp hx1).elim (fun h => by simp [h]) fun h =>
                    Finset.mem_insert_of_mem (hinv _ h)
        · have hchoose : used.card + ((used.card + 1) * r' + r'.choose 2) =
              used.card * (r' + 1) + (r' + 1).choose 2 := by
            nlinarith [Nat.choose_succ_succ r' 1, Nat.choose_one_right r']
          dsimp only [B0]
          simp only [← hchoose, Nat.cast_add, Nat.cast_mul]
          field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := N)),
            pow_ne_zero n (two_ne_zero : (2 : ℝ) ≠ 0)]

private theorem blindIndCpa_avg_le [Fintype N] [Nonempty N] [DecidableEq N]
    (H : SaltedAEDomain Salt K N n → BitString n) (a : Salt)
    (B : SaltedAEOnline Salt K N State n) (q : ℕ) :
    |(∑ f : SaltedAEInput N n → BitString n,
        (uniformOracle (SaltedAEInput N n) (BitString n) f).toReal *
          Pr[(blindCcaNullDecLoop H a B q none).run fun x => pure (f x)]) -
      Pr[(saltedAECcaIdealLoop a B q none).run fun x => pure (H x)]| ≤
      ((q.choose 2 : ℕ) : ℝ) / (Fintype.card N : ℝ) := by
  simpa only [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
    Finset.card_empty, zero_mul, zero_add, pow_zero, div_one, one_mul, mul_one] using
    abs_cylinderAcc_blindNullDec_sub_ideal_le H a B q ∅ none ∅ (fun _ => fun _ => false)
      (fun _ hx => absurd hx (Finset.notMem_empty _))

private theorem blindCcaRealLoop_embed_eq [Fintype N] [Nonempty N]
    (B : Salt × Option (State × SaltedAECiphertext N n) →
      ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n)
        ((BitString n × State) ⊕ Bool))
    (H : SaltedAEDomain Salt K N n → BitString n) (f : SaltedAEInput N n → BitString n) (a : Salt) :
    ∀ (r : ℕ) (log : List (SaltedAECiphertext N n)) (st : Option (State × SaltedAEReply N n)),
      Pr[blindCcaRealLoop H f a (embedSaltedAECpaOnline B) r log st] =
        Pr[(blindCcaNullDecLoop H a (embedSaltedAECpaOnline B) r st).run fun x => pure (f x)]
  | 0, _, _ => by
    rw [blindCcaRealLoop, blindCcaNullDecLoop, run_bind, run_sample]
    exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun resp => by cases resp <;> simp))
  | r' + 1, log, st => by
    rw [blindCcaRealLoop, blindCcaNullDecLoop, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_bind]
    refine congrArg (fun ν : PMF Bool => (ν true).toReal)
      (Probability.PMF.bind_congr_on_support _ _ _ fun resp hsup => ?_)
    have of_prob_eq {p1 p2 : ProbComp Bool} (h : Pr[p1] = Pr[p2]) :
        ProbComp.eval p1 = ProbComp.eval p2 := by
      have ht : ProbComp.eval p1 true = ProbComp.eval p2 true :=
        (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp h
      have hf : ProbComp.eval p1 false = ProbComp.eval p2 false := by
        have h1 := (ProbComp.eval p1).tsum_coe
        have h2 := (ProbComp.eval p2).tsum_coe
        rw [tsum_bool] at h1 h2
        exact (ENNReal.add_left_inj (PMF.apply_ne_top (ProbComp.eval p1) true)).mp
          (ht ▸ h1.trans h2.symm)
      ext b
      cases b <;> assumption
    cases resp with
    | inr _ => simp
    | inl qry => cases qry with
      | enc _ _ =>
        refine of_prob_eq ?_
        simp only [run_bind, run_sample, run_query, pure_bind]
        simp only [ProbComp.probability_bind, ProbComp.eval_uniform,
          Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
        congr 1
        exact Finset.sum_congr rfl fun r _ => blindCcaRealLoop_embed_eq B H f a r' _ _
      | dec _ _ =>
        simp only [embedSaltedAECpaOnline, run_bind, ProbComp.eval_bind,
          PMF.mem_support_bind_iff] at hsup
        obtain ⟨r0, _, hr0⟩ := hsup
        cases r0 <;> simp [ProbComp.eval_pure] at hr0

private theorem bfrom_saltedAECca_eq_avg [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype (SaltedAEDomain Salt K N n → BitString n)]
    {P q : ℕ} (O : BitFixingOracle (SaltedAEDomain Salt K N n) (BitString n) P)
    (B : SaltedAEOnline Salt K N State n) :
    (Game.advantage (bfromGame O (saltedAECcaRealExp q) B)
      (bfromGame O (saltedAECcaIdealExp q) B) : ℝ) =
      |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H, (O.toPMF H).toReal *
          (Pr[(saltedAECcaRealLoop a k B q [] none).run fun x => pure (H x)] -
            Pr[(saltedAECcaIdealLoop a B q none).run fun x => pure (H x)])| := by
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    bfromGame, bfromGame, evalAgainstOracle, evalAgainstOracle,
    Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal]
  have hr : ∑ H, (O.toPMF H).toReal * Pr[(saltedAECcaRealExp q B).run fun x => pure (H x)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H, (O.toPMF H).toReal *
          Pr[(saltedAECcaRealLoop a k B q [] none).run fun x => pure (H x)] := by
    simp_rw [saltedAECcaRealExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have hi : ∑ H, (O.toPMF H).toReal * Pr[(saltedAECcaIdealExp q B).run fun x => pure (H x)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H, (O.toPMF H).toReal *
          Pr[(saltedAECcaIdealLoop a B q none).run fun x => pure (H x)] := by
    have h1 : ∑ H, (O.toPMF H).toReal * Pr[(saltedAECcaIdealExp q B).run fun x => pure (H x)] =
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H, (O.toPMF H).toReal *
          Pr[(saltedAECcaIdealLoop a B q none).run fun x => pure (H x)] := by
      simp_rw [saltedAECcaIdealExp, run_bind, run_sample, ProbComp.probability_bind,
        ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div,
        div_eq_inv_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hK.ne']
  rw [hr, hi, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 2
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm

end BlindCca

/-! ### Main `IND$-CPA` and `IND-CCA` Security Theorems -/

/-- **BF-ROM Salted AE `IND$-CPA` Bound.** -/
public theorem bfrom_saltedAE_indCpa_le {Salt K N State : Type} {n P q T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype N] [Nonempty N] [DecidableEq N]
    (O : BitFixingOracle (SaltedAEDomain Salt K N n) (BitString n) P)
    (B : Salt × Option (State × SaltedAECiphertext N n) →
      ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n)
        ((BitString n × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedAECpaRealExp q) B)
      (bfromGame O (saltedAECpaIdealExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q.choose 2 : ℕ) : ℝ) / (Fintype.card N : ℝ) := by
  let : Fintype (SaltedAEDomain Salt K N n → BitString n) := Pi.instFintype
  let Be := embedSaltedAECpaOnline B
  have hBe : ∀ c, (Be c).IsQueryBounded T := isQueryBounded_embedSaltedAECpaOnline hB
  change (Game.advantage (bfromGame O (saltedAECcaRealExp q) Be)
    (bfromGame O (saltedAECcaIdealExp q) Be) : ℝ) ≤ _
  rw [bfrom_saltedAECca_eq_avg O Be]
  exact bfrom_slice_avg_le O
    (fun a k H => Pr[(saltedAECcaRealLoop a k Be q [] none).run fun x => pure (H x)])
    (fun a H f => Pr[(blindCcaNullDecLoop H a Be q none).run fun x => pure (f x)])
    (fun a k H f => Pr[hitAECcaLoop H f a k Be q [] none])
    (fun a H => Pr[(saltedAECcaIdealLoop a Be q none).run fun x => pure (H x)])
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun a k H f => by
      rw [← blindCcaRealLoop_embed_eq B H f a q [] none]
      exact abs_saltedAECcaRealLoop_plant_sub_blind_le H f a k Be q [] none)
    (fun a H f => sum_hitAECcaLoop_le H f a hBe q [] none)
    (fun a H => blindIndCpa_avg_le H a Be q)

/-- **AI-ROM Salted AE `IND$-CPA` Bound.** -/
public theorem airom_saltedAE_indCpa_le {Salt K N State : Type} {n S q T P : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype N] [Nonempty N]
    (A : AIROMAdversary (SaltedAEDomain Salt K N n) (BitString n) S
      (Salt × Option (State × SaltedAECiphertext N n)) ((BitString n × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedAECpaRealGame q A) (saltedAECpaIdealGame q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q.choose 2 : ℕ) : ℝ) / (Fintype.card N : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  classical
  have h := airom_to_bfrom_distinguish_of_le (saltedAECpaRealExp q) (saltedAECpaIdealExp q)
    (fun _ hB => isQueryBounded_saltedAECcaRealExp (isQueryBounded_embedSaltedAECpaOnline hB))
    (fun _ hB => isQueryBounded_saltedAECcaIdealExp (isQueryBounded_embedSaltedAECpaOnline hB))
    A hA hP hslack (fun O σ => bfrom_saltedAE_indCpa_le O (A.online σ) (hA.online_bounded σ))
  unfold saltedAECpaRealGame saltedAECpaIdealGame
  refine (le_of_eq (congrArg NNReal.toReal (congrArg₂ Game.advantage ?_ ?_))).trans h
  · exact airomGame_congr_decEq _ _ _ _
  · exact airomGame_congr_decEq _ _ _ _

/-- **BF-ROM Salted AE `IND-CCA` Bound.** Bridges blind `IND-CCA` to blind `IND$-CPA` via blind
`INT-CTXT`. -/
public theorem bfrom_saltedAE_indCca_le {Salt K N State : Type} {n P q T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype N] [Nonempty N] [DecidableEq N]
    (O : BitFixingOracle (SaltedAEDomain Salt K N n) (BitString n) P)
    (B : SaltedAEOnline Salt K N State n) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedAECcaRealExp q) B)
      (bfromGame O (saltedAECcaIdealExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q : ℝ) / (2 ^ n : ℝ) + ((q.choose 2 : ℕ) : ℝ) / (Fintype.card N : ℝ) := by
  let : Fintype (SaltedAEDomain Salt K N n → BitString n) := Pi.instFintype
  rw [bfrom_saltedAECca_eq_avg O B]
  refine (bfrom_slice_avg_le O
    (fun a k H => Pr[(saltedAECcaRealLoop a k B q [] none).run fun x => pure (H x)])
    (fun a H f => Pr[blindCcaRealLoop H f a B q [] none])
    (fun a k H f => Pr[hitAECcaLoop H f a k B q [] none])
    (fun a H => Pr[(saltedAECcaIdealLoop a B q none).run fun x => pure (H x)])
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun a k H f => abs_saltedAECcaRealLoop_plant_sub_blind_le H f a k B q [] none)
    (fun a H f => sum_hitAECcaLoop_le H f a hB q [] none)
    (fun a H => (abs_sub_le _ (∑ f, (uniformOracle _ _ f).toReal *
      Pr[(blindCcaNullDecLoop H a B q none).run fun x => pure (f x)]) _).trans <|
      add_le_add (by
        rw [← Finset.sum_sub_distrib]
        exact (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun f _ => by
          rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left
            (abs_blindCcaReal_sub_nullDec_le H f a B q [] none) ENNReal.toReal_nonneg).trans
          (saltedAE_blindIntCtxt_avg_le H a B q)) (blindIndCpa_avg_le H a B q))).trans_eq (by ring)

/-- **AI-ROM Salted AE `IND-CCA` Bound.** -/
public theorem airom_saltedAE_indCca_le {Salt K N State : Type} {n S q T P : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype N] [Nonempty N]
    (A : SaltedAEAdversary Salt K N State n S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedAECcaRealGame q A) (saltedAECcaIdealGame q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q : ℝ) / (2 ^ n : ℝ) + ((q.choose 2 : ℕ) : ℝ) / (Fintype.card N : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  classical
  have h := airom_to_bfrom_distinguish_of_le (saltedAECcaRealExp q) (saltedAECcaIdealExp q)
    (fun _ hB => isQueryBounded_saltedAECcaRealExp hB)
    (fun _ hB => isQueryBounded_saltedAECcaIdealExp hB)
    A hA hP hslack (fun O σ => bfrom_saltedAE_indCca_le O (A.online σ) (hA.online_bounded σ))
  unfold saltedAECcaRealGame saltedAECcaIdealGame
  refine (le_of_eq (congrArg NNReal.toReal (congrArg₂ Game.advantage ?_ ?_))).trans h
  · exact airomGame_congr_decEq _ _ _ _
  · exact airomGame_congr_decEq _ _ _ _

/-- **Asymptotic `AI-ROM` Salted AE `IND-CCA` Security.** -/
public theorem negligible_airom_saltedAE_indCca
    {Salt K N State : ℕ → Type} {len S q T : ℕ → ℕ}
    [∀ lam, Fintype (Salt lam)] [∀ lam, Nonempty (Salt lam)]
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    [∀ lam, Fintype (N lam)] [∀ lam, Nonempty (N lam)]
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : ∀ᶠ lam in Filter.atTop,
      S lam * 2 ^ lam ≤ Fintype.card (Salt lam) * Fintype.card (K lam))
    (hK : ∀ᶠ lam in Filter.atTop, 2 ^ lam ≤ Fintype.card (K lam))
    (hN : ∀ᶠ lam in Filter.atTop, 2 ^ lam ≤ Fintype.card (N lam))
    (hLen : ∀ᶠ lam in Filter.atTop, lam ≤ len lam)
    (A : ∀ lam, SaltedAEAdversary (Salt lam) (K lam) (N lam) (State lam) (len lam) (S lam))
    (hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded (T lam)) :
    Negligible (fun lam =>
      Game.advantage (saltedAECcaRealGame (q lam) (A lam))
        (saltedAECcaIdealGame (q lam) (A lam))) := by
  let poly : ℕ → ℕ := fun lam =>
    (lam + 2) * ((q lam + 1) * (T lam + 2)) + (q lam + 1) * T lam + q lam + q lam * q lam + 2
  have hpoly : PolynomiallyBounded poly := by fun_prop
  have hle : ∀ᶠ lam in Filter.atTop,
      (Game.advantage (saltedAECcaRealGame (q lam) (A lam))
        (saltedAECcaIdealGame (q lam) (A lam)) : ℝ) ≤
        (poly lam : ℝ) / (2 : ℝ) ^ (lam / 2) + ((2 : ℝ) ^ (lam + 1))⁻¹ := by
    filter_upwards [hSK, hK, hN, hLen, hA] with lam hSKn hKn hNn hLenn hAn
    set Q : ℕ := (q lam + 1) * (T lam + 2)
    set sl : ℕ := S lam + (lam + 1)
    set P : ℕ := sl * Q * 2 ^ (lam / 2)
    have hQ : 1 ≤ Q := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hb := airom_saltedAE_indCca_le (q := q lam) (P := P) (slack := ((lam + 1 : ℕ) : ℝ))
      (A lam) hAn (Nat.mul_pos (Nat.mul_pos (Nat.add_pos_right _ (Nat.succ_pos _)) hQ)
        (Nat.pow_pos two_pos)) (by positivity)
    have hdiv (a : ℝ) (c : ℕ) (ha : 0 ≤ a) (hc : 2 ^ lam ≤ c) : a / c ≤ a / (2 : ℝ) ^ (lam / 2) :=
      (div_le_div_of_nonneg_left ha (by positivity) (by exact_mod_cast hc)).trans
        (div_le_div_of_nonneg_left ha (by positivity)
          (pow_le_pow_right₀ one_le_two (Nat.div_le_self lam 2)))
    have ht1 : (P : ℝ) / ((Fintype.card (Salt lam) : ℝ) * (Fintype.card (K lam) : ℝ)) ≤
        (((lam + 2) * Q : ℕ) : ℝ) / (2 : ℝ) ^ (lam / 2) := by
      have := hKn.trans (Nat.le_mul_of_pos_left _ (Fintype.card_pos (α := Salt lam)))
      have hSK_nat : (S lam + (lam + 1)) * 2 ^ lam ≤
          (lam + 2) * (Fintype.card (Salt lam) * Fintype.card (K lam)) := by nlinarith
      have h2m : 2 ^ (lam / 2) * 2 ^ (lam / 2) ≤ 2 ^ lam :=
        (pow_add 2 _ _).symm ▸ Nat.pow_le_pow_right two_pos (by omega)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast ((Nat.mul_le_mul_left Q (Nat.mul_le_mul_left sl h2m)).trans
        (Nat.mul_le_mul_left Q hSK_nat)).trans_eq' (by
          dsimp [P]
          ring) |>.trans_eq (by ring)
    have ht2 := hdiv (((q lam + 1) * T lam : ℕ) : ℝ) _ (Nat.cast_nonneg _) hKn
    have ht3 : (q lam : ℝ) / (2 ^ len lam : ℝ) ≤ (q lam : ℝ) / (2 : ℝ) ^ (lam / 2) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        hdiv (q lam : ℝ) (2 ^ len lam) (Nat.cast_nonneg _) (Nat.pow_le_pow_right two_pos hLenn)
    have ht4 := (div_le_div_of_nonneg_right (by exact_mod_cast (Nat.choose_two_right (q lam) ▸
        (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) :
        ((q lam).choose 2 : ℝ) ≤ ((q lam * q lam : ℕ) : ℝ))
      (Nat.cast_nonneg _)).trans (hdiv _ _ (Nat.cast_nonneg _) hNn)
    have ht5 : 2 * Real.log 2 * ((S lam : ℝ) + ((lam + 1 : ℕ) : ℝ)) * (Q : ℝ) / (P : ℝ) ≤
        2 / (2 : ℝ) ^ (lam / 2) := by
      have hpos : (0 : ℝ) < (sl : ℝ) * (Q : ℝ) :=
        by exact_mod_cast Nat.mul_pos (Nat.add_pos_right (S lam) (Nat.succ_pos lam)) hQ
      rw [show (S lam : ℝ) + ((lam + 1 : ℕ) : ℝ) = (sl : ℝ) by simp [sl],
        show (P : ℝ) = (sl : ℝ) * (Q : ℝ) * (2 : ℝ) ^ (lam / 2) by simp [P]]
      have hle1 : 2 * Real.log 2 * (sl : ℝ) * (Q : ℝ) ≤ 2 * (sl : ℝ) * (Q : ℝ) :=
        by nlinarith [Real.log_le_sub_one_of_pos two_pos]
      exact (div_le_div_of_nonneg_right hle1 (by positivity)).trans_eq
        (by field_simp [left_ne_zero_of_mul hpos.ne', right_ne_zero_of_mul hpos.ne'])
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hrhs : (((lam + 2) * Q : ℕ) : ℝ) / (2 : ℝ) ^ (lam / 2) +
        (((q lam + 1) * T lam : ℕ) : ℝ) / (2 : ℝ) ^ (lam / 2) + (q lam : ℝ) / (2 : ℝ) ^ (lam / 2) +
        ((q lam * q lam : ℕ) : ℝ) / (2 : ℝ) ^ (lam / 2) + 2 / (2 : ℝ) ^ (lam / 2) =
        (poly lam : ℝ) / (2 : ℝ) ^ (lam / 2) := by
      simp only [poly, Q]
      push_cast
      ring
    linarith
  negligible eventually hle

end Cslib.Crypto.AIROM
