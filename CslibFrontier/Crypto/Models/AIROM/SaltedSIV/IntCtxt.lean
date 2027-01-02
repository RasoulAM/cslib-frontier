/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSIV.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSIV.Planting
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Deterministic SIV INT-CTXT Authenticity in `BF-ROM` and `AI-ROM`

This module proves concrete and asymptotic ciphertext-integrity (INT-CTXT) forgery upper bounds
for salted deterministic SIV in the bit-fixing and auxiliary-input random oracle models.

## Main results

* `Cslib.Crypto.AIROM.SaltedSIV.bfrom_saltedSivIntCtxt_le`: concrete `(P, T)`-`BF-ROM` bound
  `P / (|Salt| * |K|) + (q + 1) * T / |K| + 1 / 2 ^ ivLen` (valid for all `P, q, T : Nat`).
* `Cslib.Crypto.AIROM.SaltedSIV.airom_saltedSivIntCtxt_le`: concrete `(S, T)`-`AI-ROM` bound
  valid for all `1 <= P` and arbitrary `slack : Real`.
* `Cslib.Crypto.AIROM.SaltedSIV.airom_saltedSivIntCtxt_le_two`: specialization in the regime
  `(S + slack) * (q + 1) * (T + 2) <= P` (including `P = 0` when `S = 0, slack <= 0`).
* `Cslib.Crypto.AIROM.SaltedSIV.negligible_airom_saltedSivIntCtxt`: asymptotic `Negligible`
  authenticity under `Filter.Eventually` parameter bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedSIV

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Blind Simulation and Lazy Forgery Bound -/

private noncomputable def blindIntCtxtLoop {Salt K AD State : Type} {ivLen msgLen : ℕ}
    [DecidableEq AD] (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen)
    (f0 : AD × BitString msgLen → BitString ivLen) (f1 : BitString ivLen → BitString msgLen)
    (a : Salt)
    (B : Salt × Option (State × SivCiphertext ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivIntCtxtAction AD ivLen msgLen State)) :
    ℕ → List (AD × SivCiphertext ivLen msgLen) → Option (State × SivCiphertext ivLen msgLen) →
      ProbComp Bool
  | r, log, st => do
    let resp ← (B (a, st)).run fun x => pure (H x)
    match resp with
    | .forge ad ct =>
      return decide ((ad, ct) ∉ log ∧ (sivDecPair f0 f1 ad ct).isSome)
    | .enc ad m st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let ct := sivEncPair f0 f1 ad m
        blindIntCtxtLoop H f0 f1 a B r' ((ad, ct) :: log) (some (st', ct))

private noncomputable def hitIntCtxtLoop {Salt K AD State : Type} {ivLen msgLen : ℕ}
    [DecidableEq Salt] [DecidableEq K]
    (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen)
    (f : ((AD × BitString msgLen) ⊕ BitString ivLen) → SivCiphertext ivLen msgLen)
    (a : Salt) (k : K)
    (B : Salt × Option (State × SivCiphertext ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivIntCtxtAction AD ivLen msgLen State)) :
    ℕ → Option (State × SivCiphertext ivLen msgLen) → ProbComp Bool
  | r, st =>
    evalFlag H a k false (B (a, st)) fun resp =>
      match resp with
      | .forge _ _ => pure false
      | .enc ad m st' =>
        match r with
        | 0 => pure false
        | r' + 1 =>
          let iv := (f (Sum.inl (ad, m))).1
          hitIntCtxtLoop H f a k B r' (some (st', (iv, m + (f (Sum.inr iv)).2)))

private theorem abs_saltedSivIntCtxtLoop_plant_sub_blind_le {Salt K AD State : Type}
    {ivLen msgLen : ℕ} [DecidableEq Salt] [DecidableEq K] [DecidableEq AD]
    (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen)
    (f : ((AD × BitString msgLen) ⊕ BitString ivLen) → SivCiphertext ivLen msgLen)
    (a : Salt) (k : K)
    (B : Salt × Option (State × SivCiphertext ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivIntCtxtAction AD ivLen msgLen State)) :
    ∀ (r : ℕ) (log : List (AD × SivCiphertext ivLen msgLen))
      (st : Option (State × SivCiphertext ivLen msgLen)),
      |Pr[(saltedSivIntCtxtLoop a k B r log st).run fun x => pure (plantOracle a k H f x)] -
        Pr[blindIntCtxtLoop H (fun x => (f (.inl x)).1) (fun iv => (f (.inr iv)).2) a B r log st]| ≤
        Pr[hitIntCtxtLoop H f a k B r st]
  | r, log, st => by
    let f0 : AD × BitString msgLen → BitString ivLen := fun x => (f (.inl x)).1
    let f1 : BitString ivLen → BitString msgLen := fun iv => (f (.inr iv)).2
    let c1 : SivIntCtxtAction AD ivLen msgLen State →
        ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
          Bool
      | .forge ad ct => sivDecM a k ad ct >>= fun dec =>
          pure (decide ((ad, ct) ∉ log ∧ dec.isSome))
      | .enc ad m st' => match r with
        | 0 => pure false
        | r' + 1 => sivEncM a k ad m >>= fun ct =>
            saltedSivIntCtxtLoop a k B r' ((ad, ct) :: log) (some (st', ct))
    let c2 : SivIntCtxtAction AD ivLen msgLen State →
        ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
          Bool
      | .forge ad ct => ProbOracleComp.sample
          (pure (decide ((ad, ct) ∉ log ∧ (sivDecPair f0 f1 ad ct).isSome)))
      | .enc ad m st' => match r with
        | 0 => pure false
        | r' + 1 => ProbOracleComp.sample
            (blindIntCtxtLoop H f0 f1 a B r' ((ad, sivEncPair f0 f1 ad m) :: log)
              (some (st', sivEncPair f0 f1 ad m)))
    have hblind : Pr[blindIntCtxtLoop H f0 f1 a B r log st] =
        Pr[(B (a, st) >>= c2).run fun x => pure (H x)] := by
      rw [blindIntCtxtLoop, run_bind]
      refine congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun resp => ?_))
      cases resp <;> cases r <;> simp [c2, run_sample, run_pure]
    rw [saltedSivIntCtxtLoop, hblind, hitIntCtxtLoop]
    refine abs_plant_step_le H f a k c1 c2 _ fun resp => ?_
    cases resp with
    | forge ad ct => simp [c1, c2, run_sivDecM, sivDec, sivDecPair,
        sivH0_plantOracle, sivH1_plantOracle, f0, f1]
    | enc ad m st' =>
      cases r with
      | zero => simp [c1, c2, run_pure]
      | succ r' =>
        have hih := abs_saltedSivIntCtxtLoop_plant_sub_blind_le H f a k B r'
          ((ad, sivEncPair f0 f1 ad m) :: log) (some (st', sivEncPair f0 f1 ad m))
        simpa [c1, c2, run_bind, run_sivEncM, run_sample, sivEnc, sivEncPair, f0, f1] using hih

private theorem sum_hitIntCtxtLoop_le {Salt K AD State : Type} {ivLen msgLen T : ℕ}
    [Fintype K] [DecidableEq Salt] [DecidableEq K]
    (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen)
    (f : ((AD × BitString msgLen) ⊕ BitString ivLen) → SivCiphertext ivLen msgLen) (a : Salt)
    {B : Salt × Option (State × SivCiphertext ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivIntCtxtAction AD ivLen msgLen State)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × SivCiphertext ivLen msgLen)),
      ∑ k : K, Pr[hitIntCtxtLoop H f a k B r st] ≤ (((r + 1) * T : ℕ) : ℝ)
  | 0, st => by
    unfold hitIntCtxtLoop
    refine (sum_evalFlag_le H a (hB (a, st)) _ (C := 0) fun resp => ?_).trans_eq (by simp)
    cases resp <;> simp
  | r' + 1, st => by
    unfold hitIntCtxtLoop
    refine (sum_evalFlag_le H a (hB (a, st)) _ (C := (((r' + 1) * T : ℕ) : ℝ))
      fun resp => ?_).trans_eq (by
        push_cast
        ring)
    cases resp with
    | forge _ _ =>
      simp only [ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero, Finset.sum_const_zero]
      positivity
    | enc ad m st' =>
      exact sum_hitIntCtxtLoop_le H f a hB r'
        (some (st', ((f (.inl (ad, m))).1, m + (f (.inr (f (.inl (ad, m))).1)).2)))

private theorem prob_blindIntCtxtLoop_le {Salt K AD State : Type} {ivLen msgLen P0 P1 : ℕ}
    [Fintype AD] [DecidableEq AD]
    (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen) (a : Salt)
    (B : Salt × Option (State × SivCiphertext ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivIntCtxtAction AD ivLen msgLen State)) :
    ∀ (r : ℕ) (O0 : BitFixingOracle (AD × BitString msgLen) (BitString ivLen) P0)
      (O1 : BitFixingOracle (BitString ivLen) (BitString msgLen) P1)
      (log : List (AD × SivCiphertext ivLen msgLen))
      (st : Option (State × SivCiphertext ivLen msgLen)),
      SivCacheInv O0 O1 log →
      ∑ f0, (O0.toPMF f0).toReal * ∑ f1, (O1.toPMF f1).toReal *
        Pr[blindIntCtxtLoop H f0 f1 a B r log st] ≤ 1 / (2 : ℝ) ^ ivLen
  | r, O0, O1, log, st, hinv => by
    have hsum (g : (AD × BitString msgLen → BitString ivLen) →
        (BitString ivLen → BitString msgLen) → ℝ) :
        ∑ f0, (O0.toPMF f0).toReal * ∑ f1, (O1.toPMF f1).toReal * g f0 f1 =
          ∑ p : _ × _, ((O0.toPMF p.1).toReal * (O1.toPMF p.2).toReal) * g p.1 p.2 := by
      simp_rw [Finset.mul_sum, ← mul_assoc]
      exact (Fintype.sum_prod_type' _).symm
    unfold blindIntCtxtLoop
    rw [hsum]
    refine sum_run_pure_bind_le H (B (a, st)) _ _ fun resp => ?_
    rw [Fintype.sum_prod_type]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    cases resp with
    | forge ad ct =>
      by_cases hlog : (ad, ct) ∈ log
      · simp only [hlog, not_true_eq_false, false_and, decide_false, ProbComp.eval_pure,
          PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero, mul_zero,
          Finset.sum_const_zero]
        positivity
      · have heq (f0 f1) :
            Pr[(pure (decide ((ad, ct) ∉ log ∧ (sivDecPair f0 f1 ad ct).isSome)) :
              ProbComp Bool)] = if (sivDecPair f0 f1 ad ct).isSome then (1 : ℝ) else 0 := by
          simp only [hlog, not_false_eq_true, true_and, ProbComp.eval_pure, PMF.pure_apply]
          cases (sivDecPair f0 f1 ad ct).isSome <;> simp
        simp_rw [heq]
        exact sivDec_hit_prob_le O0 O1 log hinv ad ct hlog
    | enc ad m st' =>
      cases r with
      | zero =>
        simp only [ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
          ENNReal.toReal_zero, mul_zero, Finset.sum_const_zero]
        positivity
      | succ r' =>
        dsimp only
        let g f0 f1 ct := Pr[blindIntCtxtLoop H f0 f1 a B r' ((ad, ct) :: log) (some (st', ct))]
        by_cases hm : (ad, m) ∈ O0.fixed
        · rw [sum_sivEnc_swap O0 O1 ad m (O0.vals (ad, m)) (O1.vals (O0.vals (ad, m)))
            (fun f0 hs0 => (O0.mem_support_toPMF_iff f0).mp hs0 (ad, m) hm)
            (fun f1 hs1 => (O1.mem_support_toPMF_iff f1).mp hs1 _ (hinv (ad, m) hm).1) g]
          exact prob_blindIntCtxtLoop_le H a B r' O0 O1 _ _ (hinv.cons_log _)
        · exact sum_sivEnc_expect_le O0 O1 ad m hm g
            (fun iv hiv => prob_blindIntCtxtLoop_le H a B r' _ _ _ _ (hinv.insert_enc_mem hm hiv))
            (fun iv pad hiv => prob_blindIntCtxtLoop_le H a B r' _ _ _ _
              (hinv.insert_enc_fresh hm hiv))

/-! ### Main `BF-ROM` and `AI-ROM` Authenticity Bounds -/

private theorem intCtxt_blind_le {Salt K AD State : Type} {ivLen msgLen q : ℕ}
    [Fintype AD] [DecidableEq AD]
    (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen) (a : Salt)
    (B : Salt × Option (State × SivCiphertext ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivIntCtxtAction AD ivLen msgLen State)) :
    |(∑ f : ((AD × BitString msgLen) ⊕ BitString ivLen) → SivCiphertext ivLen msgLen,
        (uniformOracle _ _ f).toReal *
          Pr[blindIntCtxtLoop H (fun x => (f (.inl x)).1) (fun iv => (f (.inr iv)).2)
            a B q [] none]) - 0| ≤ 1 / (2 : ℝ) ^ ivLen := by
  rw [sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
    sum_uniformOracle_sivSplit (g := fun f0 f1 => Pr[blindIntCtxtLoop H f0 f1 a B q [] none])]
  have h0 := prob_blindIntCtxtLoop_le H a B q
    (⟨∅, le_rfl, fun _ => fun _ => false⟩ : BitFixingOracle _ _ 0)
    (⟨∅, le_rfl, fun _ => fun _ => false⟩ : BitFixingOracle _ _ 0)
    [] none (by simp [SivCacheInv])
  simpa only [BitFixingOracle.toPMF_empty_eq_uniformOracle] using h0

/-- **BF-ROM Salted SIV INT-CTXT Bound.** Against any `P`-bit-fixing oracle `O`, every adaptive
`q`-encryption-query adversary making at most `T` random-oracle queries per round forges a fresh
`(ad, ct)` ciphertext with probability at most
`P / (|Salt| * |K|) + (q + 1) * T / |K| + 1 / 2 ^ ivLen`. Valid for all `P, q, T : Nat`. -/
public theorem bfrom_saltedSivIntCtxt_le {Salt K AD State : Type} {ivLen msgLen P q T : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype AD] [DecidableEq AD]
    (O : BitFixingOracle (SivDomain Salt K AD ivLen msgLen) (SivCiphertext ivLen msgLen) P)
    (B : Salt × Option (State × SivCiphertext ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivIntCtxtAction AD ivLen msgLen State))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    open scoped Classical in
    (Game.succProbability (bfromGame O (saltedSivIntCtxtExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        1 / (2 : ℝ) ^ ivLen := by
  classical
  have hsplit : (Game.succProbability (bfromGame O (saltedSivIntCtxtExp q) B) : ℝ) =
      |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H, (O.toPMF H).toReal *
          (Pr[(saltedSivIntCtxtLoop a k B q [] none).run fun x => pure (H x)] - 0)| := by
    rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg ENNReal.toReal_nonneg (by simp [ENNReal.toReal_nonneg]))))]
    simp only [sub_zero, Game.coe_succProbability, bfromGame_eq, evalAgainstOracle,
      Probability.PMF.bind_apply_toReal, saltedSivIntCtxtExp, run_bind, run_sample,
      ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun H _ => by ring)
  rw [hsplit]
  have hO := bfrom_slice_avg_le
    (Salt := Salt) (K := K) (X := (AD × BitString msgLen) ⊕ BitString ivLen)
    (R := SivCiphertext ivLen msgLen) O
    (realRun := fun a k H => Pr[(saltedSivIntCtxtLoop a k B q [] none).run fun x => pure (H x)])
    (blindRun := fun a H f =>
      Pr[blindIntCtxtLoop H (fun x => (f (.inl x)).1) (fun iv => (f (.inr iv)).2) a B q [] none])
    (hitRun := fun a k H f => Pr[hitIntCtxtLoop H f a k B q none])
    (idealRun := fun _ _ => 0)
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ => ⟨le_rfl, zero_le_one⟩)
    (fun a k H f => abs_saltedSivIntCtxtLoop_plant_sub_blind_le H f a k B q [] none)
    (fun a H f => sum_hitIntCtxtLoop_le H f a hB q none)
    (fun a H => intCtxt_blind_le H a B)
  refine le_trans (le_of_eq ?_) hO
  refine congrArg abs (congrArg _ (Finset.sum_congr rfl fun a _ =>
    congrArg _ (Finset.sum_congr rfl fun k _ =>
      Finset.sum_bij (fun H _ => H) (fun _ _ => by simp)
        (fun _ _ _ _ h => h) (fun H _ => ⟨H, by simp, rfl⟩) fun H _ => ?_)))
  exact congrArg (fun μ => (μ H).toReal * _) (toPMF_decEq_eq _ _ O)

/-- **AI-ROM Salted SIV INT-CTXT Bound.** Valid for all `1 <= P` and arbitrary `slack : Real`
(when `slack <= 0`, `1 <= 2 ^ (-slack)` closes the bound trivially). -/
public theorem airom_saltedSivIntCtxt_le {Salt K AD State : Type} {ivLen msgLen S q T P : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype AD] [DecidableEq AD]
    (A : AIROMAdversary (SivDomain Salt K AD ivLen msgLen) (SivCiphertext ivLen msgLen) S
      (Salt × Option (State × SivCiphertext ivLen msgLen))
      (SivIntCtxtAction AD ivLen msgLen State))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) (slack : ℝ) :
    (Game.succProbability (saltedSivIntCtxtGame q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            1 / (2 : ℝ) ^ ivLen) +
        (2 : ℝ) ^ (-slack) := by
  classical
  by_cases hslack : 0 < slack
  · exact airom_to_bfrom_search_of_le (saltedSivIntCtxtExp q)
      (fun _ hB => isQueryBounded_saltedSivIntCtxtExp hB) A hA hP hslack fun O σ => by
        simpa only [Game.coe_succProbability] using
          bfrom_saltedSivIntCtxt_le O (A.online σ) (hA.online_bounded σ)
  · have h1 : (Game.succProbability (saltedSivIntCtxtGame q A) : ℝ) ≤ 1 :=
      NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) :=
      Real.one_le_rpow (by norm_num) (by linarith)
    have hnn : 0 ≤ Real.exp (Real.log 2 * ((S : ℝ) + slack) *
        (((q + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ)) *
        ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
          (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + 1 / (2 : ℝ) ^ ivLen) := by positivity
    linarith

/-- **AI-ROM Salted SIV INT-CTXT Bound in the Standard Regime
`(S + slack) * (q + 1) * (T + 2) <= P`.** Holds for arbitrary `slack : Real` and handles `P = 0`
when `S = 0` and `slack <= 0`. -/
public theorem airom_saltedSivIntCtxt_le_two {Salt K AD State : Type} {ivLen msgLen S q T P : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype AD] [DecidableEq AD]
    (A : AIROMAdversary (SivDomain Salt K AD ivLen msgLen) (SivCiphertext ivLen msgLen) S
      (Salt × Option (State × SivCiphertext ivLen msgLen))
      (SivIntCtxtAction AD ivLen msgLen State))
    (hA : A.IsQueryBounded T) (slack : ℝ)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedSivIntCtxtGame q A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            1 / (2 : ℝ) ^ ivLen) +
        (2 : ℝ) ^ (-slack) := by
  by_cases hslack : 0 < slack
  · have hT_pos : (0 : ℝ) < (((q + 1) * (T + 2) : ℕ) : ℝ) := by positivity
    have hP_pos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hT_pos) hregime
    have hP : 1 ≤ P := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hP_pos
    have hexp_le :
        Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ)) ≤
          2 := by
      have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      calc Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ))
          ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr ((div_le_iff₀ hP_pos).mpr (by nlinarith))
        _ = 2 := Real.exp_log two_pos
    exact (airom_saltedSivIntCtxt_le A hA hP slack).trans
      (add_le_add (mul_le_mul_of_nonneg_right hexp_le (by positivity)) le_rfl)
  · have h1 : (Game.succProbability (saltedSivIntCtxtGame q A) : ℝ) ≤ 1 :=
      NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) := Real.one_le_rpow (by norm_num) (by linarith)
    linarith [show (0 : ℝ) ≤ 2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
      (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + 1 / (2 : ℝ) ^ ivLen) by positivity]

/-- **Asymptotic `AI-ROM` Salted SIV INT-CTXT Authenticity.** For polynomially bounded `(q, T)`
and any advice schedule `S` eventually satisfying `S n * 2 ^ n <= |Salt n| * |K n|` together with
`2 ^ n <= |K n|` and `n <= ivLen n` (in particular canonical `Salt n = K n = BitString n`,
`ivLen n = n` for any polynomially bounded `S`), every eventually `(S n, T n)`-`AI-ROM` adversary
family has negligible forgery probability. -/
public theorem negligible_airom_saltedSivIntCtxt
    {Salt K AD State : ℕ → Type} {ivLen msgLen : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    [∀ n, Fintype (AD n)] [∀ n, DecidableEq (AD n)]
    {S q T : ℕ → ℕ} (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : ∀ᶠ n in Filter.atTop, S n * 2 ^ n ≤ Fintype.card (Salt n) * Fintype.card (K n))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hIV : ∀ᶠ n in Filter.atTop, n ≤ ivLen n)
    (A : ∀ n, AIROMAdversary (SivDomain (Salt n) (K n) (AD n) (ivLen n) (msgLen n))
      (SivCiphertext (ivLen n) (msgLen n)) (S n)
      (Salt n × Option (State n × SivCiphertext (ivLen n) (msgLen n)))
      (SivIntCtxtAction (AD n) (ivLen n) (msgLen n) (State n)))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedSivIntCtxtGame (q n) (A n))) := by
  let poly : ℕ → ℕ := fun n => 2 * ((n + 3) * ((q n + 1) * (T n + 2)) + 1)
  have hpoly : PolynomiallyBounded poly :=
    (PolynomiallyBounded.const 2).mul
      (((PolynomiallyBounded.id.add (.const 3)).mul
        ((hq.add (.const 1)).mul (hT.add (.const 2)))).add (.const 1))
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (saltedSivIntCtxtGame (q n) (A n)) : ℝ) ≤
        (poly n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hSK, hK, hIV, hA] with n hSKn hKn hIVn hAn
    set tExp : ℕ := (q n + 1) * (T n + 2)
    set P : ℕ := (S n + (n + 1)) * tExp
    have hb := airom_saltedSivIntCtxt_le_two (q := q n) (P := P) (A n) hAn ((n + 1 : ℕ) : ℝ)
      (by
        dsimp only [P, tExp]
        cast_linarith)
    have hSK' : (S n : ℝ) * (2 : ℝ) ^ n ≤
        (Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ) := by exact_mod_cast hSKn
    have hK' : (2 : ℝ) ^ n ≤ (Fintype.card (K n) : ℝ) := by exact_mod_cast hKn
    have hSalt1 : (1 : ℝ) ≤ (Fintype.card (Salt n) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Salt n)
    have hIV' : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ ivLen n := pow_le_pow_right₀ (by norm_num) hIVn
    have ht1 : (P : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) ≤
        (((n + 2) * tExp : ℕ) : ℝ) / (2 : ℝ) ^ n := by
      have h1 : (S n * tExp : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) ≤
          (tExp : ℝ) / (2 : ℝ) ^ n := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) tExp]
      have h2 : (((n + 1 : ℕ) : ℝ) * tExp) /
          ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) ≤
          (((n + 1 : ℕ) : ℝ) * tExp) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      have hsplit : (P : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) =
          (S n * tExp : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) +
            (((n + 1 : ℕ) : ℝ) * tExp) /
              ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) := by
        dsimp only [P]
        push_cast
        ring
      have hsum : (tExp : ℝ) / (2 : ℝ) ^ n + (((n + 1 : ℕ) : ℝ) * tExp) / (2 : ℝ) ^ n =
          (((n + 2) * tExp : ℕ) : ℝ) / (2 : ℝ) ^ n := by
        push_cast
        ring
      linarith
    have ht2 : (((q n + 1) * T n : ℕ) : ℝ) / (Fintype.card (K n) : ℝ) ≤
        (tExp : ℝ) / (2 : ℝ) ^ n :=
      have hle_num : (((q n + 1) * T n : ℕ) : ℝ) ≤ (tExp : ℝ) := by
        dsimp only [tExp]
        exact_mod_cast Nat.mul_le_mul_left (q n + 1) (Nat.le_add_right (T n) 2)
      (div_le_div_of_nonneg_right hle_num (by positivity)).trans (by gcongr)
    have ht3 : 1 / (2 : ℝ) ^ ivLen n ≤ 1 / (2 : ℝ) ^ n := by gcongr
    have hrhs : 2 * ((((n + 2) * tExp : ℕ) : ℝ) / (2 : ℝ) ^ n +
        (tExp : ℝ) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n) =
        (poly n : ℝ) / (2 : ℝ) ^ n := by
      dsimp only [poly, tExp]
      push_cast
      ring
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    linarith
  negligible eventually hle

end Cslib.Crypto.AIROM.SaltedSIV
