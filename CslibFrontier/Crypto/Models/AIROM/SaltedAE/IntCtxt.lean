/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAE.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `INT-CTXT` Security of Salted Random-Oracle Encrypt-then-MAC AE

This module proves concrete `BF-ROM` and `AI-ROM` ciphertext-integrity (`INT-CTXT`) bounds and the
asymptotic `Negligible` corollary for the domain-separated salted random-oracle Encrypt-then-MAC
scheme defined in `CslibFrontier.Crypto.Models.AIROM.SaltedAE.Defs`.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedAE_intCtxt_le`: concrete `BF-ROM` `INT-CTXT` bound
  `P / (|Salt| * |K|) + q * T / |K| + q / 2 ^ n`.
* `Cslib.Crypto.AIROM.airom_saltedAE_intCtxt_le`: concrete `AI-ROM` `INT-CTXT` bound.
* `Cslib.Crypto.AIROM.negligible_airom_saltedAE_intCtxt`: asymptotic `AI-ROM` `INT-CTXT` security.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

private local instance (priority := low) instFintypeArrow {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] : Fintype (α → β) :=
  @Pi.instFintype α (fun _ => β) _ _ (fun _ => inferInstance)

section BlindIntCtxt

variable {Salt K N State : Type} {n : ℕ}

private noncomputable def hitAELoop [Fintype N] [Nonempty N] [DecidableEq Salt] [DecidableEq K]
    (H : SaltedAEDomain Salt K N n → BitString n) (f : SaltedAEInput N n → BitString n)
    (a : Salt) (k : K) (B : SaltedAEOnline Salt K N State n) :
    ℕ → Option (State × SaltedAEReply N n) → ProbComp Bool
  | 0, _ => pure false
  | r' + 1, st => do
    let (resp, hit) ← (ProbOracleComp.runState (B (a, st)) (flagKeyOracle H a k)).run false
    if hit then return true
    else match resp with
      | .inr _ => pure false
      | .inl (.enc m st') => do
        let r ← $ᵗ N
        hitAELoop H f a k B r' (some (st', .inl ⟨r, m + f (.inl r), f (.inr (r, m + f (.inl r)))⟩))
      | .inl (.dec _ st') => hitAELoop H f a k B r' (some (st', .inr none))

private noncomputable def hitAEStep [Fintype N] [Nonempty N] [DecidableEq Salt] [DecidableEq K]
    (H : SaltedAEDomain Salt K N n → BitString n) (f : SaltedAEInput N n → BitString n)
    (a : Salt) (k : K) (B : SaltedAEOnline Salt K N State n) (r' : ℕ) :
    SaltedAEQuery N n State ⊕ Bool → ProbComp Bool
  | .inr _ => pure false
  | .inl (.enc m st') => ($ᵗ N) >>= fun r =>
      hitAELoop H f a k B r'
        (some (st', .inl ⟨r, m + f (.inl r), f (.inr (r, m + f (.inl r)))⟩))
  | .inl (.dec _ st') => hitAELoop H f a k B r' (some (st', .inr none))

private theorem sum_hitAELoop_le [Fintype K] [Fintype N] [Nonempty N]
    [DecidableEq Salt] [DecidableEq K] {T : ℕ}
    (H : SaltedAEDomain Salt K N n → BitString n) (f : SaltedAEInput N n → BitString n)
    (a : Salt) {B : SaltedAEOnline Salt K N State n} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × SaltedAEReply N n)),
      ∑ k : K, Pr[hitAELoop H f a k B r st] ≤ ((r * T : ℕ) : ℝ)
  | 0, _ => by simp [hitAELoop]
  | r' + 1, st => by
    refine (sum_evalFlag_le H a (hB (a, st)) (fun k => hitAEStep H f a k B r')
      (C := ((r' * T : ℕ) : ℝ)) fun resp => ?_).trans_eq (by
        push_cast
        ring)
    cases resp with
    | inr _ =>
      simp only [hitAEStep, ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero, Finset.sum_const_zero]
      positivity
    | inl qry => cases qry with
      | dec _ _ => exact sum_hitAELoop_le H f a hB r' _
      | enc m st' =>
        simp_rw [hitAEStep, ProbComp.probability_bind, ProbComp.eval_uniform,
          Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
        rw [← Finset.mul_sum, Finset.sum_comm]
        exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ =>
          sum_hitAELoop_le H f a hB r' _) (by positivity)).trans_eq (by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero (α := N))])

/-- Blind `INT-CTXT` loop replacing the `(a, k)`-slice by an independent function `f`. -/
@[expose] public noncomputable def saltedAEBlindIntCtxtRawLoop
    [Fintype N] [Nonempty N]
    (H : SaltedAEDomain Salt K N n → BitString n) (f : SaltedAEInput N n → BitString n)
    (a : Salt) (B : SaltedAEOnline Salt K N State n) :
    ℕ → List (SaltedAECiphertext N n) → Option (State × SaltedAEReply N n) → Bool → ProbComp Bool
  | 0, _, _, won => pure won
  | r' + 1, log, st, won => do
    match ← (B (a, st)).run fun x => pure (H x) with
    | .inr _ => pure won
    | .inl (.enc m st') => do
      let r ← $ᵗ N
      let ct : SaltedAECiphertext N n := ⟨r, m + f (.inl r), f (.inr (r, m + f (.inl r)))⟩
      saltedAEBlindIntCtxtRawLoop H f a B r' (ct :: log) (some (st', .inl ct)) won
    | .inl (.dec ct st') =>
      saltedAEBlindIntCtxtRawLoop H f a B r' log (some (st', .inr none))
        (won ||
          (open scoped Classical in decide (ct ∉ log ∧ f (.inr (ct.nonce, ct.body)) = ct.tag)))

private noncomputable def intCtxtRealStep [Fintype N] [Nonempty N]
    (a : Salt) (k : K) (B : SaltedAEOnline Salt K N State n) (r' : ℕ)
    (log : List (SaltedAECiphertext N n)) (won : Bool) :
    SaltedAEQuery N n State ⊕ Bool →
      ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n) Bool
  | .inr _ => pure won
  | .inl (.enc m st') => do
      let r ← ProbOracleComp.sample ($ᵗ N)
      let pad ← ProbOracleComp.query (a, k, Sum.inl r)
      let t ← ProbOracleComp.query (a, k, Sum.inr (r, m + pad))
      saltedAEIntCtxtLoop a k B r' (⟨r, m + pad, t⟩ :: log) (some (st', .inl ⟨r, m + pad, t⟩)) won
  | .inl (.dec ct st') => do
      let t' ← ProbOracleComp.query (a, k, Sum.inr (ct.nonce, ct.body))
      saltedAEIntCtxtLoop a k B r' log (some (st', .inr none))
        (won || (open scoped Classical in decide (ct ∉ log ∧ t' = ct.tag)))

private noncomputable def intCtxtBlindStep [Fintype N] [Nonempty N]
    (H : SaltedAEDomain Salt K N n → BitString n) (f : SaltedAEInput N n → BitString n)
    (a : Salt) (B : SaltedAEOnline Salt K N State n) (r' : ℕ)
    (log : List (SaltedAECiphertext N n)) (won : Bool) :
    SaltedAEQuery N n State ⊕ Bool →
      ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n) Bool
  | .inr _ => pure won
  | .inl (.enc m st') => ProbOracleComp.sample <| ($ᵗ N) >>= fun r =>
      let ct : SaltedAECiphertext N n := ⟨r, m + f (.inl r), f (.inr (r, m + f (.inl r)))⟩
      saltedAEBlindIntCtxtRawLoop H f a B r' (ct :: log) (some (st', .inl ct)) won
  | .inl (.dec ct st') => ProbOracleComp.sample <|
      saltedAEBlindIntCtxtRawLoop H f a B r' log (some (st', .inr none))
        (won ||
          (open scoped Classical in decide (ct ∉ log ∧ f (.inr (ct.nonce, ct.body)) = ct.tag)))

private theorem abs_saltedAEIntCtxtLoop_plant_sub_blind_le
    [Fintype N] [Nonempty N] [DecidableEq Salt] [DecidableEq K]
    (H : SaltedAEDomain Salt K N n → BitString n) (f : SaltedAEInput N n → BitString n)
    (a : Salt) (k : K) (B : SaltedAEOnline Salt K N State n) :
    ∀ (r : ℕ) (log : List (SaltedAECiphertext N n))
      (st : Option (State × SaltedAEReply N n)) (won : Bool),
      |Pr[(saltedAEIntCtxtLoop a k B r log st won).run
            fun x => pure (plantOracle a k H f x)] -
        Pr[saltedAEBlindIntCtxtRawLoop H f a B r log st won]| ≤ Pr[hitAELoop H f a k B r st]
  | 0, _, _, won => by simp [saltedAEIntCtxtLoop, saltedAEBlindIntCtxtRawLoop, hitAELoop]
  | r' + 1, log, st, won => by
    have ha : saltedAEIntCtxtLoop a k B (r' + 1) log st won =
        B (a, st) >>= intCtxtRealStep a k B r' log won := by
      rw [saltedAEIntCtxtLoop]
      exact congrArg (B (a, st) >>= ·) (funext fun resp => by
        cases resp with
        | inr _ => rfl
        | inl qry => cases qry <;> rfl)
    have hb : Pr[saltedAEBlindIntCtxtRawLoop H f a B (r' + 1) log st won] =
        Pr[(B (a, st) >>= intCtxtBlindStep H f a B r' log won).run fun x => pure (H x)] := by
      rw [saltedAEBlindIntCtxtRawLoop, run_bind]
      refine congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun resp => ?_))
      cases resp with
      | inr _ => simp [intCtxtBlindStep]
      | inl qry => cases qry <;> simp [intCtxtBlindStep]
    rw [ha, hb]
    refine abs_plant_step_le H f a k _ _ (hitAEStep H f a k B r') fun resp => ?_
    cases resp with
    | inr _ => simp [intCtxtRealStep, intCtxtBlindStep, hitAEStep]
    | inl qry => cases qry with
      | dec ct st' =>
        simpa [intCtxtRealStep, intCtxtBlindStep, hitAEStep, plantOracle] using
          abs_saltedAEIntCtxtLoop_plant_sub_blind_le H f a k B r' log _ _
      | enc m st' =>
        simp only [intCtxtRealStep, intCtxtBlindStep, hitAEStep, plantOracle, run_bind,
          run_sample, run_query, and_self, ↓reduceIte, pure_bind]
        simp only [ProbComp.probability_bind, ProbComp.eval_uniform,
          Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul, ← mul_sub,
          abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card N : ℝ)⁻¹),
          ← Finset.sum_sub_distrib]
        exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun r _ =>
            abs_saltedAEIntCtxtLoop_plant_sub_blind_le H f a k B r' _ _ won)) (by positivity)

private noncomputable def blindTagIntCtxtLoop [Fintype N] [Nonempty N] [DecidableEq N]
    (H : SaltedAEDomain Salt K N n → BitString n) (fPad : N → BitString n)
    (a : Salt) (B : SaltedAEOnline Salt K N State n) :
    ℕ → List (SaltedAECiphertext N n) → Option (State × SaltedAEReply N n) →
      ProbOracleComp (fun _ : N × BitString n => BitString n) Bool
  | 0, _, _ => pure false
  | r' + 1, log, st => do
    match ← ProbOracleComp.sample ((B (a, st)).run fun x => pure (H x)) with
    | .inr _ => pure false
    | .inl (.enc m st') => do
      let r ← ProbOracleComp.sample ($ᵗ N)
      let t ← ProbOracleComp.query (r, m + fPad r)
      blindTagIntCtxtLoop H fPad a B r' (⟨r, m + fPad r, t⟩ :: log)
        (some (st', .inl ⟨r, m + fPad r, t⟩))
    | .inl (.dec ct st') =>
      (ProbOracleComp.query (ct.nonce, ct.body) >>= fun t' =>
        pure (decide (ct ∉ log ∧ t' = ct.tag))) >>= fun b₁ =>
          blindTagIntCtxtLoop H fPad a B r' log (some (st', .inr none)) >>= fun b₂ =>
            pure (b₁ || b₂)

private theorem blindIntCtxtRawLoop_le_tagLoop [Fintype N] [Nonempty N] [DecidableEq N]
    (H : SaltedAEDomain Salt K N n → BitString n) (fPad : N → BitString n)
    (fTag : N × BitString n → BitString n) (a : Salt) (B : SaltedAEOnline Salt K N State n) :
    ∀ (r : ℕ) (log : List (SaltedAECiphertext N n))
      (st : Option (State × SaltedAEReply N n)) (won : Bool),
      Pr[saltedAEBlindIntCtxtRawLoop H (Sum.elim fPad fTag) a B r log st won] ≤
        (if won then (1 : ℝ) else 0) +
          Pr[(blindTagIntCtxtLoop H fPad a B r log st).run fun x => pure (fTag x)]
  | 0, _, _, won => by cases won <;> simp [saltedAEBlindIntCtxtRawLoop, blindTagIntCtxtLoop]
  | r' + 1, log, st, true => by
    simp only [↓reduceIte]
    linarith [Probability.PMF.toReal_apply_le_one
        (ProbComp.eval
          (saltedAEBlindIntCtxtRawLoop H (Sum.elim fPad fTag) a B (r' + 1) log st true))
        true,
      ENNReal.toReal_nonneg (a := ProbComp.eval
        ((blindTagIntCtxtLoop H fPad a B (r' + 1) log st).run fun x => pure (fTag x)) true)]
  | r' + 1, log, st, false => by
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [saltedAEBlindIntCtxtRawLoop, blindTagIntCtxtLoop, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_bind]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (Probability.PMF.bind_apply_mono_on_support _ true fun resp _ =>
        (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_)
    cases resp with
    | inr _ => simp
    | inl qry => cases qry with
      | enc m st' =>
        simp only [Sum.elim_inl, Sum.elim_inr, run_bind, run_sample, run_query, pure_bind]
        simp_rw [ProbComp.probability_bind, ProbComp.eval_uniform,
          Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => by
          simpa using blindIntCtxtRawLoop_le_tagLoop H fPad fTag a B r' _ _ false) (by positivity)
      | dec ct st' =>
        simp only [Sum.elim_inr, Bool.false_or, run_bind, run_query, pure_bind, bind_assoc]
        by_cases hb : ct ∉ log ∧ fTag (ct.nonce, ct.body) = ct.tag
        · simp only [hb]
          have h1 : Pr[saltedAEBlindIntCtxtRawLoop H (Sum.elim fPad fTag) a B r' log
              (some (st', .inr none)) true] ≤ 1 := Probability.PMF.toReal_apply_le_one _ _
          have h2 : Pr[(blindTagIntCtxtLoop H fPad a B r' log (some (st', .inr none))).run
              (fun x => pure (fTag x)) >>= fun _ => pure true] = 1 := by
            rw [ProbComp.eval_bind,
              Probability.PMF.bind_apply_of_forall (b := true) (c := 1) _ fun _ => by
                simp [ProbComp.eval_pure]]
            simp
          exact h1.trans_eq h2.symm
        · simpa [hb] using blindIntCtxtRawLoop_le_tagLoop H fPad fTag a B r' log _ false

private theorem cylinderAcc_tagDec_head_le [Fintype N] [DecidableEq N]
    (log : List (SaltedAECiphertext N n)) (J : Finset (N × BitString n))
    (z : N × BitString n → BitString n) (ct : SaltedAECiphertext N n)
    (hinv : ∀ p ∈ J, (⟨p.1, p.2, z p⟩ : SaltedAECiphertext N n) ∈ log) :
    cylinderAcc (uniformOracle (N × BitString n) (BitString n)) J z
      (ProbOracleComp.query (ct.nonce, ct.body) >>= fun t' =>
        pure (decide (ct ∉ log ∧ t' = ct.tag))) ≤
      (1 / (2 ^ n : ℝ)) * (1 / (2 ^ n : ℝ) ^ J.card) := by
  have hcardR : (Fintype.card (BitString n) : ℝ) = (2 ^ n : ℝ) := by simp [BitString]
  change cylinderAcc _ _ _ (OracleComp.query (Sum.inr (ct.nonce, ct.body)) >>= _) ≤ _
  by_cases hp : (ct.nonce, ct.body) ∈ J
  · rw [cylinderAcc_query_inr_mem _ z hp]
    have hf : ¬ (ct ∉ log ∧ z (ct.nonce, ct.body) = ct.tag) := fun ⟨hn, he⟩ =>
      hn (by simpa [he] using hinv _ hp)
    simp [hf, cylinderAcc_pure_false]
  · rw [cylinderAcc_split_coord _ z hp, Finset.sum_eq_single_of_mem ct.tag (Finset.mem_univ _)]
    · by_cases hnot : ct ∉ log
      · simp only [hnot, not_false_eq_true, true_and, decide_true, cylinderAcc_pure_true,
          uniformOracle_cylinder_toReal, hcardR, Finset.card_insert_of_notMem hp, pow_succ]
        rw [div_mul_div_comm, one_mul, mul_comm ((2 ^ n : ℝ) ^ J.card)]
      · simp [hnot, cylinderAcc_pure_false]
    · intro y _ hne
      simp [hne, cylinderAcc_pure_false]

private theorem cylinderAcc_tagEnc_step_le [Fintype N] [DecidableEq N]
    {r' : ℕ} {log : List (SaltedAECiphertext N n)} {m : BitString n} {st' : State}
    {fPad : N → BitString n} {J : Finset (N × BitString n)} {z : N × BitString n → BitString n}
    {cont : List (SaltedAECiphertext N n) → Option (State × SaltedAEReply N n) →
      ProbOracleComp (fun _ : N × BitString n => BitString n) Bool}
    (hinv : ∀ p ∈ J, (⟨p.1, p.2, z p⟩ : SaltedAECiphertext N n) ∈ log)
    (ih : ∀ l s J1 z1, (∀ p ∈ J1, (⟨p.1, p.2, z1 p⟩ : SaltedAECiphertext N n) ∈ l) →
      cylinderAcc (uniformOracle (N × BitString n) (BitString n)) J1 z1 (cont l s) ≤
        ((r' : ℝ) / (2 ^ n : ℝ)) * (1 / (2 ^ n : ℝ) ^ J1.card)) (r : N) :
    cylinderAcc (uniformOracle (N × BitString n) (BitString n)) J z
      (ProbOracleComp.query (r, m + fPad r) >>= fun t =>
        cont (⟨r, m + fPad r, t⟩ :: log) (some (st', .inl ⟨r, m + fPad r, t⟩))) ≤
      (((r' + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)) * (1 / (2 ^ n : ℝ) ^ J.card) := by
  have hcardR : (Fintype.card (BitString n) : ℝ) = (2 ^ n : ℝ) := by simp [BitString]
  have hRpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  let p : N × BitString n := (r, m + fPad r)
  change cylinderAcc _ _ _ (OracleComp.query (Sum.inr p) >>= _) ≤ _
  by_cases hp : p ∈ J
  · rw [cylinderAcc_query_inr_mem _ z hp]
    exact (ih _ _ J z fun q hq => List.mem_cons_of_mem _ (hinv q hq)).trans (by
      gcongr
      exact_mod_cast Nat.le_succ r')
  · rw [cylinderAcc_split_coord _ z hp]
    refine (Finset.sum_le_sum (g := fun _ =>
        ((r' : ℝ) / (2 ^ n : ℝ)) * (1 / (2 ^ n : ℝ) ^ (J.card + 1))) fun t _ => ?_).trans ?_
    · have hs := ih (⟨r, m + fPad r, t⟩ :: log) (some (st', .inl ⟨r, m + fPad r, t⟩))
        (insert p J) (Function.update z p t) fun q hq => by
          rcases Finset.mem_insert.mp hq with rfl | hqJ
          · simp [p]
          · rw [Function.update_of_ne (ne_of_mem_of_not_mem hqJ hp)]
            exact List.mem_cons_of_mem _ (hinv q hqJ)
      rwa [Finset.card_insert_of_notMem hp] at hs
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardR, pow_succ,
        show (2 ^ n : ℝ) * (((r' : ℝ) / (2 ^ n : ℝ)) *
          (1 / ((2 ^ n : ℝ) ^ J.card * (2 ^ n : ℝ)))) =
          ((r' : ℝ) / (2 ^ n : ℝ)) * (1 / (2 ^ n : ℝ) ^ J.card) by field_simp [hRpos.ne']]
      gcongr
      exact_mod_cast Nat.le_succ r'

private theorem cylinderAcc_blindTagIntCtxtLoop_le [Fintype N] [Nonempty N] [DecidableEq N]
    (H : SaltedAEDomain Salt K N n → BitString n) (fPad : N → BitString n)
    (a : Salt) (B : SaltedAEOnline Salt K N State n) :
    ∀ (r : ℕ) (log : List (SaltedAECiphertext N n)) (st : Option (State × SaltedAEReply N n))
      (J : Finset (N × BitString n)) (z : N × BitString n → BitString n),
      (∀ p ∈ J, (⟨p.1, p.2, z p⟩ : SaltedAECiphertext N n) ∈ log) →
      cylinderAcc (uniformOracle (N × BitString n) (BitString n)) J z
        (blindTagIntCtxtLoop H fPad a B r log st) ≤
        ((r : ℝ) / (2 ^ n : ℝ)) * (1 / (2 ^ n : ℝ) ^ J.card)
  | 0, _, _, _, _, _ => by simp [blindTagIntCtxtLoop, cylinderAcc_pure_false]
  | r' + 1, log, st, J, z, hinv => by
    unfold blindTagIntCtxtLoop
    refine cylinderAcc_sample_le _ _ _ _ _ fun resp => ?_
    cases resp with
    | inr _ =>
      rw [cylinderAcc_pure_false]
      positivity
    | inl qry => cases qry with
      | enc m st' =>
        rw [cylinderAcc_sample_unif_eq]
        have hNne : (Fintype.card N : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := N)
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ =>
          cylinderAcc_tagEnc_step_le hinv (cylinderAcc_blindTagIntCtxtLoop_le H fPad a B r') r)
          (by positivity)).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hNne]
      | dec ct st' =>
        refine (cylinderAcc_or_le (uniformOracle (N × BitString n) (BitString n)) J z
          _ _).trans ?_
        linarith [cylinderAcc_tagDec_head_le log J z ct hinv,
          cylinderAcc_blindTagIntCtxtLoop_le H fPad a B r' log (some (st', .inr none)) J z hinv,
          show (1 / (2 ^ n : ℝ)) * (1 / (2 ^ n : ℝ) ^ J.card) +
            ((r' : ℝ) / (2 ^ n : ℝ)) * (1 / (2 ^ n : ℝ) ^ J.card) =
            (((r' + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)) * (1 / (2 ^ n : ℝ) ^ J.card) by
            push_cast
            ring]

/-- Average blind `INT-CTXT` win probability over a uniform `(a, k)`-slice is at most
`q / 2 ^ n`. -/
public theorem saltedAE_blindIntCtxt_avg_le [Fintype N] [Nonempty N] [DecidableEq N]
    (H : SaltedAEDomain Salt K N n → BitString n) (a : Salt)
    (B : SaltedAEOnline Salt K N State n) (q : ℕ) :
    ∑ f : SaltedAEInput N n → BitString n,
      (uniformOracle (SaltedAEInput N n) (BitString n) f).toReal *
        Pr[saltedAEBlindIntCtxtRawLoop H f a B q [] none false] ≤ (q : ℝ) / (2 ^ n : ℝ) := by
  let e := Equiv.sumArrowEquivProdArrow N (N × BitString n) (BitString n)
  have hsplit : ∑ f : SaltedAEInput N n → BitString n,
      (uniformOracle (SaltedAEInput N n) (BitString n) f).toReal *
        Pr[saltedAEBlindIntCtxtRawLoop H f a B q [] none false] =
      ∑ fPad : N → BitString n, (uniformOracle N (BitString n) fPad).toReal *
        ∑ fTag : N × BitString n → BitString n,
          (uniformOracle (N × BitString n) (BitString n) fTag).toReal *
            Pr[saltedAEBlindIntCtxtRawLoop H (Sum.elim fPad fTag) a B q [] none false] := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun fPad _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun fTag _ => ?_
    simp only [uniformOracle, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      Fintype.card_fun, Fintype.card_sum, pow_add, Nat.cast_mul, Nat.cast_pow, ENNReal.toReal_mul]
    rw [mul_inv, mul_assoc]
    rfl
  rw [hsplit]
  refine (Finset.sum_le_sum fun fPad _ => mul_le_mul_of_nonneg_left ?_
    ENNReal.toReal_nonneg).trans_eq (by
      rw [← Finset.sum_mul, Probability.PMF.sum_toReal (uniformOracle N (BitString n)), one_mul])
  refine (Finset.sum_le_sum fun fTag _ => mul_le_mul_of_nonneg_left
    (by simpa using blindIntCtxtRawLoop_le_tagLoop H fPad fTag a B q [] none false)
    ENNReal.toReal_nonneg).trans ?_
  simpa only [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
    Finset.card_empty, pow_zero, div_one, mul_one] using
    cylinderAcc_blindTagIntCtxtLoop_le H fPad a B q [] none ∅ (fun _ => fun _ => false)
      (fun _ hp => absurd hp (Finset.notMem_empty _))

end BlindIntCtxt

/-! ### Main `INT-CTXT` Security Theorems -/

/-- **BF-ROM Salted AE `INT-CTXT` Bound.** Against any `P`-bit-fixing oracle `O`, every adaptive
`q`-query adversary making at most `T` random-oracle queries per round wins `saltedAEIntCtxtExp q`
with probability at most `P / (|Salt| * |K|) + q * T / |K| + q / 2 ^ n`. -/
public theorem bfrom_saltedAE_intCtxt_le {Salt K N State : Type} {n P q T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype N] [Nonempty N] [DecidableEq N]
    (O : BitFixingOracle (SaltedAEDomain Salt K N n) (BitString n) P)
    (B : SaltedAEOnline Salt K N State n) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedAEIntCtxtExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        ((q * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + (q : ℝ) / (2 ^ n : ℝ) := by
  let : Fintype (SaltedAEDomain Salt K N n → BitString n) := Pi.instFintype
  have hsplit : (Game.succProbability (bfromGame O (saltedAEIntCtxtExp q) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H : SaltedAEDomain Salt K N n → BitString n, (O.toPMF H).toReal *
          (Pr[(saltedAEIntCtxtLoop a k B q [] none false).run fun x => pure (H x)] - 0) := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    simp_rw [sub_zero, saltedAEIntCtxtExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  rw [hsplit]
  exact (le_abs_self _).trans <| bfrom_slice_avg_le O
    (fun a k H => Pr[(saltedAEIntCtxtLoop a k B q [] none false).run fun x => pure (H x)])
    (fun a H f => Pr[saltedAEBlindIntCtxtRawLoop H f a B q [] none false])
    (fun a k H f => Pr[hitAELoop H f a k B q none])
    (fun _ _ => 0)
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ => ⟨le_rfl, zero_le_one⟩)
    (fun a k H f => abs_saltedAEIntCtxtLoop_plant_sub_blind_le H f a k B q [] none false)
    (fun a H f => sum_hitAELoop_le H f a hB q none)
    (fun a H => by
      simpa only [sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)] using
        saltedAE_blindIntCtxt_avg_le H a B q)

/-- **AI-ROM Salted AE `INT-CTXT` Bound.** Valid unconditionally for all real `slack`. -/
public theorem airom_saltedAE_intCtxt_le {Salt K N State : Type} {n S q T P : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype N] [Nonempty N]
    (A : SaltedAEAdversary Salt K N State n S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} :
    (Game.succProbability (saltedAEIntCtxtGame q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((q * (T + 2) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            ((q * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + (q : ℝ) / (2 ^ n : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  by_cases hslack : 0 < slack
  · classical
    exact airom_to_bfrom_search_of_le (saltedAEIntCtxtExp q)
      (fun _ hB => isQueryBounded_saltedAEIntCtxtExp hB) A hA hP hslack fun O σ => by
        simpa only [Game.coe_succProbability] using
          bfrom_saltedAE_intCtxt_le O (A.online σ) (hA.online_bounded σ)
  · have h1 : (Game.succProbability (saltedAEIntCtxtGame q A) : ℝ) ≤ 1 :=
      NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) := Real.one_le_rpow one_le_two (by linarith)
    have hnn : 0 ≤ Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((q * (T + 2) : ℕ) : ℝ) / (P : ℝ)) *
        ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
          ((q * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + (q : ℝ) / (2 ^ n : ℝ)) := by positivity
    linarith

/-- **Asymptotic `AI-ROM` Salted AE `INT-CTXT` Security.** -/
public theorem negligible_airom_saltedAE_intCtxt
    {Salt K N State : ℕ → Type} {len S q T : ℕ → ℕ}
    [∀ lam, Fintype (Salt lam)] [∀ lam, Nonempty (Salt lam)]
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    [∀ lam, Fintype (N lam)] [∀ lam, Nonempty (N lam)]
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : ∀ᶠ lam in Filter.atTop,
      S lam * 2 ^ lam ≤ Fintype.card (Salt lam) * Fintype.card (K lam))
    (hK : ∀ᶠ lam in Filter.atTop, 2 ^ lam ≤ Fintype.card (K lam))
    (hLen : ∀ᶠ lam in Filter.atTop, lam ≤ len lam)
    (A : ∀ lam, SaltedAEAdversary (Salt lam) (K lam) (N lam) (State lam) (len lam) (S lam))
    (hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded (T lam)) :
    Negligible (fun lam => Game.succProbability (saltedAEIntCtxtGame (q lam) (A lam))) := by
  let poly : ℕ → ℕ := fun lam =>
    2 * ((lam + 2) * (q lam * (T lam + 2)) + q lam * T lam + q lam)
  have hpoly : PolynomiallyBounded poly := by fun_prop
  have hle : ∀ᶠ lam in Filter.atTop,
      (Game.succProbability (saltedAEIntCtxtGame (q lam) (A lam)) : ℝ) ≤
        (poly lam : ℝ) / (2 : ℝ) ^ lam + ((2 : ℝ) ^ (lam + 1))⁻¹ := by
    filter_upwards [hSK, hK, hLen, hA] with lam hSKn hKn hLenn hAn
    by_cases hq0 : q lam = 0
    · rw [hq0, show Game.succProbability (saltedAEIntCtxtGame 0 (A lam)) = 0 by
        simp [saltedAEIntCtxtGame, airomGame, saltedAEIntCtxtExp, saltedAEIntCtxtLoop,
          Game.succProbability]]
      simp only [NNReal.coe_zero]
      positivity
    · set P : ℕ := (S lam + (lam + 1)) * (q lam * (T lam + 2))
      have hP_pos : 1 ≤ P := Nat.mul_pos (Nat.add_pos_right _ (Nat.succ_pos _))
        (Nat.mul_pos (Nat.pos_of_ne_zero hq0) (Nat.succ_pos _))
      have hb := airom_saltedAE_intCtxt_le (q := q lam) (P := P) (slack := ((lam + 1 : ℕ) : ℝ))
        (A lam) hAn hP_pos
      have hexp : Real.exp (Real.log 2 * ((S lam : ℝ) + ((lam + 1 : ℕ) : ℝ)) *
          ((q lam * (T lam + 2) : ℕ) : ℝ) / (P : ℝ)) ≤ 2 :=
        (Real.exp_le_exp.mpr <| (div_le_iff₀ (by exact_mod_cast hP_pos)).mpr <|
          le_of_eq (by
            dsimp [P]
            push_cast
            ring)).trans_eq (Real.exp_log two_pos)
      have hpow_le : 2 ^ lam ≤ Fintype.card (Salt lam) * Fintype.card (K lam) :=
        hKn.trans (Nat.le_mul_of_pos_left _ Fintype.card_pos)
      have hSK_nat : (S lam + (lam + 1)) * 2 ^ lam ≤
          (lam + 2) * (Fintype.card (Salt lam) * Fintype.card (K lam)) := by nlinarith
      have ht1 : (P : ℝ) / ((Fintype.card (Salt lam) : ℝ) * (Fintype.card (K lam) : ℝ)) ≤
          (((lam + 2) * (q lam * (T lam + 2)) : ℕ) : ℝ) / (2 : ℝ) ^ lam := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact_mod_cast (Nat.mul_le_mul_left (q lam * (T lam + 2)) hSK_nat).trans_eq' (by
          dsimp [P]
          ring) |>.trans_eq (by ring)
      have ht2 : ((q lam * T lam : ℕ) : ℝ) / (Fintype.card (K lam) : ℝ) ≤
          ((q lam * T lam : ℕ) : ℝ) / (2 : ℝ) ^ lam :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by exact_mod_cast hKn)
      have ht3 : (q lam : ℝ) / (2 ^ len lam : ℝ) ≤ (q lam : ℝ) / (2 : ℝ) ^ lam :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
          (by exact_mod_cast Nat.pow_le_pow_right two_pos hLenn)
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
      refine hb.trans ?_
      have hrhs : 2 * ((((lam + 2) * (q lam * (T lam + 2)) : ℕ) : ℝ) / (2 : ℝ) ^ lam +
          ((q lam * T lam : ℕ) : ℝ) / (2 : ℝ) ^ lam + (q lam : ℝ) / (2 : ℝ) ^ lam) =
          (poly lam : ℝ) / (2 : ℝ) ^ lam := by
        dsimp [poly]
        push_cast
        ring
      have hnn : 0 ≤ (P : ℝ) / ((Fintype.card (Salt lam) : ℝ) * (Fintype.card (K lam) : ℝ)) +
          ((q lam * T lam : ℕ) : ℝ) / (Fintype.card (K lam) : ℝ) +
          (q lam : ℝ) / (2 ^ len lam : ℝ) := by positivity
      nlinarith
  negligible eventually hle

end Cslib.Crypto.AIROM
