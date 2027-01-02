/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption.Experiments
import CslibFrontier.Crypto.Models.AIROM.CylinderDist
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Blind Information-Theoretic Bounds for Salted Dual-DH Signcryption

This module establishes the information-theoretic core of the outsider `INT-CTXT`, `IND$-CPA`, and
`IND-CCA` bounds once the static+ephemeral `(a, pkS, pkR, skR)` slice is replaced by an independent
uniform function `f : G x SigncryptOp n -> BitString n`:

* Blind `INT-CTXT` forgery bound `qOps / 2 ^ n` (`signcrypt_blindIntCtxt_avg_le`).
* Exact equality between blind `IND-CCA` and blind null-decryption for signcrypt-only
  (`IND$-CPA`) adversaries (`signcryptBlindCca_embedCpa_eq`).
* Blind null-decryption to ideal ephemeral-collision bound `qOps.choose 2 / q`
  (`signcrypt_blindNullDec_avg_le`) under injectivity of `e |-> e * g`.
* Combined blind `IND-CCA` to ideal bound `qOps / 2 ^ n + qOps.choose 2 / q`
  (`signcrypt_blindCca_avg_le`).

All cylinder calculations reuse `CslibFrontier.Crypto.Models.AIROM.SaltedSlice` and
`CslibFrontier.Crypto.Models.AIROM.CylinderDist`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Blind `INT-CTXT` Bound (`qOps / 2 ^ n`) -/

section BlindIntCtxt

variable {Salt G State : Type} {q n : ℕ}
  [AddCommGroup G] [Module (ZMod q) G] [NeZero q]

private def sliceOpEquiv (G : Type) (n : ℕ) : G ⊕ (G × BitString n) ≃ G × SigncryptOp n where
  toFun
    | .inl eph => (eph, .pad)
    | .inr (eph, b) => (eph, .tag b)
  invFun
    | (eph, .pad) => .inl eph
    | (eph, .tag b) => .inr (eph, b)
  left_inv
    | .inl _ => rfl
    | .inr (_, _) => rfl
  right_inv
    | (_, .pad) => rfl
    | (_, .tag _) => rfl

private theorem blindIntCtxtProg_true [DecidableEq G]
    (g : G) (H : SigncryptDomain Salt G n → BitString n) (f : G × SigncryptOp n → BitString n)
    (a : Salt) (pkS pkR : G) (B : SigncryptOnline Salt G State n) :
    ∀ (r : ℕ) (log : List (SigncryptCiphertext G n)) (st : Option (State × SigncryptReply G n)),
      Pr[(signcryptBlindIntCtxtProg (q := q) g a pkS pkR f B r log st true).run
        fun x => pure (H x)] = 1
  | 0, _, _ => by simp [signcryptBlindIntCtxtProg]
  | r' + 1, log, st => by
    rw [signcryptBlindIntCtxtProg, run_bind, ProbComp.eval_bind,
      Probability.PMF.bind_apply_of_forall (b := true) (c := 1)]
    · simp
    · intro resp
      cases resp with
      | inr _ => simp [ProbComp.eval_pure]
      | inl qry => cases qry with
        | unsigncrypt _ _ =>
          simpa [Bool.true_or] using
            eval_true_eq_one_of_prob_eq_one (blindIntCtxtProg_true g H f a pkS pkR B r' log _)
        | signcrypt _ _ =>
          rw [run_bind, run_sample, ProbComp.eval_bind,
            Probability.PMF.bind_apply_of_forall (b := true) (c := 1)]
          intro _
          exact eval_true_eq_one_of_prob_eq_one (blindIntCtxtProg_true g H f a pkS pkR B r' _ _)

private noncomputable def blindTagIntCtxtLoop [DecidableEq G]
    (g : G) (H : SigncryptDomain Salt G n → BitString n) (fPad : G → BitString n)
    (a : Salt) (pkS pkR : G) (B : SigncryptOnline Salt G State n) :
    ℕ → List (SigncryptCiphertext G n) → Option (State × SigncryptReply G n) →
      ProbOracleComp (fun _ : G × BitString n => BitString n) Bool
  | 0, _, _ => pure false
  | r' + 1, log, st => do
    match ← ProbOracleComp.sample ((B ⟨a, pkS, pkR, st⟩).run fun x => pure (H x)) with
    | .inr _ => pure false
    | .inl (.signcrypt m st') =>
      let e ← ProbOracleComp.sample ($ᵗ ZMod q)
      let eph := e • g
      let c := m + fPad eph
      let t ← ProbOracleComp.query (eph, c)
      blindTagIntCtxtLoop g H fPad a pkS pkR B r' (⟨eph, c, t⟩ :: log)
        (some (st', .inl ⟨eph, c, t⟩))
    | .inl (.unsigncrypt ct st') =>
      (ProbOracleComp.query (ct.ephPK, ct.body) >>= fun t' =>
        pure (decide (ct ∉ log ∧ t' = ct.tag))) >>= fun b₁ =>
          blindTagIntCtxtLoop g H fPad a pkS pkR B r' log (some (st', .inr none)) >>= fun b₂ =>
            pure (b₁ || b₂)

private theorem blindIntCtxtProg_le_tagLoop [DecidableEq G]
    (g : G) (H : SigncryptDomain Salt G n → BitString n) (fPad : G → BitString n)
    (fTag : G × BitString n → BitString n) (a : Salt) (pkS pkR : G)
    (B : SigncryptOnline Salt G State n) :
    ∀ (r : ℕ) (log : List (SigncryptCiphertext G n)) (st : Option (State × SigncryptReply G n)),
      Pr[(signcryptBlindIntCtxtProg (q := q) g a pkS pkR
            (Sum.elim fPad fTag ∘ (sliceOpEquiv G n).symm) B r log st false).run
            fun x => pure (H x)] ≤
        Pr[(blindTagIntCtxtLoop (q := q) g H fPad a pkS pkR B r log st).run
          fun x => pure (fTag x)]
  | 0, _, _ => by simp [signcryptBlindIntCtxtProg, blindTagIntCtxtLoop]
  | r' + 1, log, st => by
    let f := Sum.elim fPad fTag ∘ (sliceOpEquiv G n).symm
    rw [signcryptBlindIntCtxtProg, blindTagIntCtxtLoop, run_bind, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_bind]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (Probability.PMF.bind_apply_mono_on_support _ true fun resp _ =>
        (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_)
    cases resp with
    | inr _ => simp
    | inl qry => cases qry with
      | signcrypt _ _ =>
        simp only [run_bind, run_sample, run_query, pure_bind, ProbComp.probability_bind,
          ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div,
          div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ =>
          blindIntCtxtProg_le_tagLoop g H fPad fTag a pkS pkR B r' _ _) (by positivity)
      | unsigncrypt ct st' =>
        simp only [Bool.false_or, run_bind, run_query, pure_bind, bind_assoc]
        have hf : (Sum.elim fPad fTag ∘ (sliceOpEquiv G n).symm) (ct.ephPK, .tag ct.body) =
            fTag (ct.ephPK, ct.body) := rfl
        rw [hf]
        by_cases hb : ct ∉ log ∧ fTag (ct.ephPK, ct.body) = ct.tag
        · rw [decide_eq_true hb, blindIntCtxtProg_true]
          simp only [Bool.true_or, ProbComp.eval_bind, run_pure, ProbComp.eval_pure, PMF.bind_apply,
            tsum_bool, PMF.pure_apply, ↓reduceIte, mul_one]
          rw [← tsum_bool, PMF.tsum_coe, ENNReal.toReal_one]
        · rw [decide_eq_false hb]
          simpa only [Bool.false_or, run_pure, bind_pure] using
            blindIntCtxtProg_le_tagLoop g H fPad fTag a pkS pkR B r' log _

private theorem cylinderAcc_blindTagIntCtxtLoop_le [Fintype G] [DecidableEq G]
    (g : G) (H : SigncryptDomain Salt G n → BitString n) (fPad : G → BitString n)
    (a : Salt) (pkS pkR : G) (B : SigncryptOnline Salt G State n) :
    ∀ (r : ℕ) (log : List (SigncryptCiphertext G n)) (st : Option (State × SigncryptReply G n))
      (J : Finset (G × BitString n)) (z : G × BitString n → BitString n),
      (∀ p ∈ J, (⟨p.1, p.2, z p⟩ : SigncryptCiphertext G n) ∈ log) →
      cylinderAcc (uniformOracle (G × BitString n) (BitString n)) J z
        (blindTagIntCtxtLoop (q := q) g H fPad a pkS pkR B r log st) ≤
        ((r : ℝ) / (2 ^ n : ℝ)) * (1 / (2 ^ n : ℝ) ^ J.card)
  | 0, _, _, _, _, _ => by simp [blindTagIntCtxtLoop, cylinderAcc_pure_false]
  | r' + 1, log, st, J, z, hinv => by
    have hcardR : (Fintype.card (BitString n) : ℝ) = (2 ^ n : ℝ) := by simp [BitString]
    unfold blindTagIntCtxtLoop
    refine cylinderAcc_sample_le _ _ _ _ _ fun resp => ?_
    cases resp with
    | inr _ => exact (cylinderAcc_pure_false ..).trans_le (by positivity)
    | inl qry => cases qry with
      | signcrypt m st' =>
        rw [cylinderAcc_sample_unif_eq]
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_)
          (by positivity)).trans_eq (by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero)])
        let p : G × BitString n := (e • g, m + fPad (e • g))
        have hmono : ((r' : ℝ) / (2 ^ n : ℝ)) * (1 / (2 ^ n : ℝ) ^ J.card) ≤
            (((r' + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)) * (1 / (2 ^ n : ℝ) ^ J.card) := by
          gcongr
          exact_mod_cast r'.le_succ
        refine (cylinderAcc_query_le_of_step J z p _ (fun _ => ?_) (fun hp t => ?_)).trans
          (by simpa only [hcardR] using hmono)
        · simpa only [hcardR] using cylinderAcc_blindTagIntCtxtLoop_le g H fPad a pkS pkR B
            r' _ _ J z fun x hx => List.mem_cons_of_mem _ (hinv x hx)
        · have hs := cylinderAcc_blindTagIntCtxtLoop_le g H fPad a pkS pkR B r'
              (⟨p.1, p.2, t⟩ :: log) (some (st', .inl ⟨p.1, p.2, t⟩))
              (insert p J) (Function.update z p t) fun x hx =>
                (Finset.mem_insert.mp hx).elim (fun h => by simp [h]) fun hxJ => by
                  rw [Function.update_of_ne (ne_of_mem_of_not_mem hxJ hp)]
                  exact List.mem_cons_of_mem _ (hinv x hxJ)
          simpa only [Finset.card_insert_of_notMem hp, hcardR] using hs
      | unsigncrypt ct st' =>
        refine (cylinderAcc_or_le _ J z _ _).trans ?_
        have hhead : cylinderAcc (uniformOracle (G × BitString n) (BitString n)) J z
            (ProbOracleComp.query (ct.ephPK, ct.body) >>= fun t' =>
              pure (decide (ct ∉ log ∧ t' = ct.tag))) ≤
            (1 / (2 ^ n : ℝ)) * (1 / (2 ^ n : ℝ) ^ J.card) := by
          simpa only [hcardR] using cylinderAcc_tagVerify_le
            (fun p t => (⟨p.1, p.2, t⟩ : SigncryptCiphertext G n)) log J z
            (ct.ephPK, ct.body) ct.tag hinv
        refine (add_le_add hhead (cylinderAcc_blindTagIntCtxtLoop_le g H fPad a pkS pkR B r' log
          (some (st', .inr none)) J z hinv)).trans_eq ?_
        rw [Nat.cast_add, Nat.cast_one]
        ring

/-- **Blind `INT-CTXT` Average Bound.** Averaged over an independent uniform slice `f`, the blind
`INT-CTXT` loop accepts with probability at most `qOps / 2 ^ n`. -/
public theorem signcrypt_blindIntCtxt_avg_le [Fintype G] [DecidableEq G]
    (g : G) (H : SigncryptDomain Salt G n → BitString n) (a : Salt) (pkS pkR : G)
    (B : SigncryptOnline Salt G State n) (qOps : ℕ) :
    ∑ f : G × SigncryptOp n → BitString n,
      (uniformOracle (G × SigncryptOp n) (BitString n) f).toReal *
        Pr[(signcryptBlindIntCtxtProg (q := q) g a pkS pkR f B qOps [] none false).run
          fun x => pure (H x)] ≤ (qOps : ℝ) / (2 ^ n : ℝ) := by
  let e := Equiv.arrowCongr (sliceOpEquiv G n) (Equiv.refl (BitString n))
  have hw (f : G ⊕ (G × BitString n) → BitString n) :
      (uniformOracle (G × SigncryptOp n) (BitString n) (e f)).toReal =
        (uniformOracle (G ⊕ (G × BitString n)) (BitString n) f).toReal := by
    simp only [uniformOracle, PMF.uniformOfFintype_apply, Fintype.card_congr e]
  rw [← e.sum_comp]
  simp_rw [hw]
  rw [sum_uniformOracle_sumElim (A := G) (B := G × BitString n) (R := BitString n) fun f =>
    Pr[(signcryptBlindIntCtxtProg (q := q) g a pkS pkR (e f) B qOps [] none false).run
      fun x => pure (H x)]]
  refine (Finset.sum_le_sum fun fPad _ => mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum fun fTag _ => mul_le_mul_of_nonneg_left
      (blindIntCtxtProg_le_tagLoop g H fPad fTag a pkS pkR B qOps [] none)
      ENNReal.toReal_nonneg).trans ?_) ENNReal.toReal_nonneg).trans_eq (by
      rw [← Finset.sum_mul, Probability.PMF.sum_toReal (uniformOracle G (BitString n)), one_mul])
  simpa only [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
    Finset.card_empty, pow_zero, div_one, mul_one] using
    cylinderAcc_blindTagIntCtxtLoop_le g H fPad a pkS pkR B qOps [] none ∅ (fun _ _ => false)
      (fun _ hp => absurd hp (Finset.notMem_empty _))

end BlindIntCtxt

/-! ### Blind `IND-CCA` to Blind Null-Decryption and Ideal Ephemeral-Collision Bounds -/

section BlindCca

variable {Salt G State : Type} {q n : ℕ}
  [AddCommGroup G] [Module (ZMod q) G] [NeZero q]

/-- Intermediate blind `IND-CCA` loop answering `signcrypt` via oracle `f` and returning `none`
on all `unsigncrypt` queries. -/
@[expose] public noncomputable def signcryptBlindNullDecLoop
    (g : G) (H : SigncryptDomain Salt G n → BitString n) (a : Salt) (pkS pkR : G)
    (B : SigncryptOnline Salt G State n) :
    ℕ → Option (State × SigncryptReply G n) →
      ProbOracleComp (fun _ : G × SigncryptOp n => BitString n) Bool
  | 0, st => do
    match ← ProbOracleComp.sample ((B ⟨a, pkS, pkR, st⟩).run fun x => pure (H x)) with
    | .inr b => pure b
    | .inl _ => pure false
  | r' + 1, st => do
    match ← ProbOracleComp.sample ((B ⟨a, pkS, pkR, st⟩).run fun x => pure (H x)) with
    | .inr b => pure b
    | .inl (.signcrypt m st') =>
      let e ← ProbOracleComp.sample ($ᵗ ZMod q)
      let eph := e • g
      let pad ← ProbOracleComp.query (eph, .pad)
      let t ← ProbOracleComp.query (eph, .tag (m + pad))
      signcryptBlindNullDecLoop g H a pkS pkR B r' (some (st', .inl ⟨eph, m + pad, t⟩))
    | .inl (.unsigncrypt _ st') =>
      signcryptBlindNullDecLoop g H a pkS pkR B r' (some (st', .inr none))

private theorem abs_signcryptBlindCca_sub_nullDec_le [DecidableEq G]
    (g : G) (H : SigncryptDomain Salt G n → BitString n) (f : G × SigncryptOp n → BitString n)
    (a : Salt) (pkS pkR : G) (B : SigncryptOnline Salt G State n) :
    ∀ (r : ℕ) (log : List (SigncryptCiphertext G n)) (st : Option (State × SigncryptReply G n)),
      |Pr[(signcryptBlindCcaProg (q := q) g a pkS pkR f B r log st).run fun x => pure (H x)] -
        Pr[(signcryptBlindNullDecLoop (q := q) g H a pkS pkR B r st).run fun x => pure (f x)]| ≤
        Pr[(signcryptBlindIntCtxtProg (q := q) g a pkS pkR f B r log st false).run
          fun x => pure (H x)]
  | 0, log, st => by
    have heq : Pr[(signcryptBlindCcaProg (q := q) g a pkS pkR f B 0 log st).run
          fun x => pure (H x)] =
        Pr[(signcryptBlindNullDecLoop (q := q) g H a pkS pkR B 0 st).run fun x => pure (f x)] := by
      rw [signcryptBlindCcaProg, signcryptBlindNullDecLoop, run_bind, run_bind, run_sample]
      refine congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun resp => ?_))
      cases resp with
      | inl _ => simp
      | inr _ => simp
    rw [heq, sub_self, abs_zero]
    positivity
  | r' + 1, log, st => by
    rw [signcryptBlindCcaProg, signcryptBlindNullDecLoop, signcryptBlindIntCtxtProg,
      run_bind, run_bind, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_bind,
      ProbComp.eval_bind, ← Game.coe_succProbability ((ProbComp.eval _).bind _),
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
      | signcrypt m st' =>
        refine of_abs ?_
        simp only [run_bind, run_sample, run_query, pure_bind]
        simp only [ProbComp.probability_bind, ProbComp.eval_uniform,
          Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul, ← mul_sub,
          abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card (ZMod q) : ℝ)⁻¹),
          ← Finset.sum_sub_distrib]
        exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun e _ => abs_signcryptBlindCca_sub_nullDec_le g H f a pkS pkR B
            r' _ _)) (by positivity)
      | unsigncrypt ct st' =>
        dsimp only
        by_cases hmem : ct ∈ log
        · simpa [hmem] using
            of_abs (abs_signcryptBlindCca_sub_nullDec_le g H f a pkS pkR B r' log _)
        · by_cases htag : f (ct.ephPK, .tag ct.body) = ct.tag
          · simp only [hmem, htag, ↓reduceIte, not_false_eq_true, and_self, decide_true,
              Bool.false_or,
              eval_true_eq_one_of_prob_eq_one (blindIntCtxtProg_true g H f a pkS pkR B r' log _)]
            exact ⟨(PMF.coe_le_one _ _).trans le_add_self, (PMF.coe_le_one _ _).trans le_add_self⟩
          · simpa [hmem, htag] using
              of_abs (abs_signcryptBlindCca_sub_nullDec_le g H f a pkS pkR B r' log _)

/-- For signcrypt-only (`IND$-CPA`) adversaries embedded via `embedSigncryptCpaOnline`, blind
`IND-CCA` coincides identically with blind null-decryption (no decryption queries ever occur). -/
public theorem signcryptBlindCca_embedCpa_eq [DecidableEq G]
    (g : G) (B : Salt × G × G × Option (State × SigncryptCiphertext G n) →
      ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n)
        ((BitString n × State) ⊕ Bool))
    (H : SigncryptDomain Salt G n → BitString n) (f : G × SigncryptOp n → BitString n)
    (a : Salt) (pkS pkR : G) :
    ∀ (r : ℕ) (log : List (SigncryptCiphertext G n)) (st : Option (State × SigncryptReply G n)),
      Pr[(signcryptBlindCcaProg (q := q) g a pkS pkR f (embedSigncryptCpaOnline B) r log st).run
          fun x => pure (H x)] =
        Pr[(signcryptBlindNullDecLoop (q := q) g H a pkS pkR (embedSigncryptCpaOnline B) r st).run
          fun x => pure (f x)]
  | 0, _, _ => by
    rw [signcryptBlindCcaProg, signcryptBlindNullDecLoop, run_bind, run_bind, run_sample]
    refine congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun resp => ?_))
    cases resp with
    | inl _ => simp
    | inr _ => simp
  | r' + 1, log, st => by
    rw [signcryptBlindCcaProg, signcryptBlindNullDecLoop, run_bind, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_bind]
    refine congrArg (fun ν : PMF Bool => (ν true).toReal)
      (Probability.PMF.bind_congr_on_support _ _ _ fun resp hsup => ?_)
    have of_prob_eq {p1 p2 : ProbComp Bool} (h : Pr[p1] = Pr[p2]) :
        ProbComp.eval p1 = ProbComp.eval p2 :=
      Probability.PMF.ext_bool
        ((ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp h)
    cases resp with
    | inr _ => simp
    | inl qry => cases qry with
      | signcrypt _ _ =>
        refine of_prob_eq ?_
        simp only [run_bind, run_sample, run_query, pure_bind]
        simp only [ProbComp.probability_bind, ProbComp.eval_uniform,
          Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
        congr 1
        exact Finset.sum_congr rfl fun e _ => signcryptBlindCca_embedCpa_eq g B H f a pkS pkR r' _ _
      | unsigncrypt _ _ =>
        simp only [embedSigncryptCpaOnline, run_bind, ProbComp.eval_bind,
          PMF.mem_support_bind_iff] at hsup
        obtain ⟨r0, _, hr0⟩ := hsup
        cases r0 with
        | inl _ => simp [ProbComp.eval_pure] at hr0
        | inr _ => simp [ProbComp.eval_pure] at hr0

private theorem abs_cylinderAcc_blindNullDec_sub_ideal_le [Fintype G] [DecidableEq G]
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    (H : SigncryptDomain Salt G n → BitString n) (a : Salt) (pkS pkR : G)
    (B : SigncryptOnline Salt G State n) :
    ∀ (r : ℕ) (used : Finset (ZMod q)) (st : Option (State × SigncryptReply G n))
      (J : Finset (G × SigncryptOp n)) (z : G × SigncryptOp n → BitString n),
      (∀ x ∈ J, ∃ e₀ ∈ used, x.1 = e₀ • g) →
      |cylinderAcc (uniformOracle (G × SigncryptOp n) (BitString n)) J z
          (signcryptBlindNullDecLoop (q := q) g H a pkS pkR B r st) -
        (1 / (2 ^ n : ℝ) ^ J.card) *
          Pr[(signcryptCcaIdealLoop (q := q) g a pkS pkR B r st).run fun x => pure (H x)]| ≤
        ((used.card * r + r.choose 2 : ℕ) : ℝ) / ((q : ℝ) * (2 ^ n : ℝ) ^ J.card)
  | 0, _, _, J, z, _ => by
    rw [signcryptBlindNullDecLoop, signcryptCcaIdealLoop, run_bind]
    refine (abs_cylinderAcc_sample_sub_le _ J z _ _ _ fun resp => ?_).trans (by positivity)
    cases resp with
    | inl _ => simp [cylinderAcc_pure_false]
    | inr b =>
      simpa only [run_pure, BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
        (abs_cylinderAcc_pure_bool J z b).le
  | r' + 1, used, _, J, z, hinv => by
    have hqcard : (Fintype.card (ZMod q) : ℝ) = (q : ℝ) := by simp [ZMod.card]
    have hcardR : (Fintype.card (BitString n) : ℝ) = (2 ^ n : ℝ) := by simp [BitString]
    rw [signcryptBlindNullDecLoop, signcryptCcaIdealLoop, run_bind]
    refine abs_cylinderAcc_sample_sub_le _ J z _ _ _ fun resp => ?_
    cases resp with
    | inr b =>
      simpa only [run_pure, hcardR] using (abs_cylinderAcc_pure_bool J z b).trans_le (by positivity)
    | inl qry => cases qry with
      | unsigncrypt _ _ =>
        exact (abs_cylinderAcc_blindNullDec_sub_ideal_le hgen H a pkS pkR B r' used _ J z
          hinv).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.add_le_add
            (Nat.mul_le_mul_left _ r'.le_succ) (Nat.choose_le_choose 2 r'.le_succ))) (by
              positivity))
      | signcrypt m st' =>
        rw [run_bind, run_sample, ← hcardR, ← hqcard]
        refine abs_cylinderAcc_unifSample_collision_le J z used r' _ _ fun e he => ?_
        rw [run_bind, run_sample]
        have hnot (op : SigncryptOp n) : (e • g, op) ∉ J := fun hm =>
          match hinv _ hm with | ⟨e₀, he₀, heq⟩ => he (hgen heq ▸ he₀)
        refine abs_cylinderAcc_query_unif_le (.addLeft m) J z (hnot .pad) _ _ fun pad => ?_
        have h2J : (e • g, SigncryptOp.tag (m + pad)) ∉ insert (e • g, .pad) J := fun hm =>
          (Finset.mem_insert.mp hm).elim (by simp) (hnot _)
        rw [← Finset.card_insert_of_notMem (hnot .pad), run_bind, run_sample]
        refine abs_cylinderAcc_query_unif_le (.refl _) _ _ h2J _ _ fun t => ?_
        simpa only [hcardR, hqcard, Equiv.coe_addLeft, Function.comp_apply, Equiv.coe_refl, id_eq,
          Finset.card_insert_of_notMem (hnot .pad), Finset.card_insert_of_notMem h2J,
          Finset.card_insert_of_notMem he, div_div, mul_comm (q : ℝ)] using
          abs_cylinderAcc_blindNullDec_sub_ideal_le hgen H a pkS pkR B r' (insert e used)
            (some (st', .inl ⟨e • g, m + pad, t⟩))
            (insert (e • g, .tag (m + pad)) (insert (e • g, .pad) J))
            (Function.update (Function.update z (e • g, .pad) pad) (e • g, .tag (m + pad)) t)
            fun x hx => (Finset.mem_insert.mp hx).elim
              (fun h => ⟨e, Finset.mem_insert_self _ _, congrArg Prod.fst h⟩) fun hx1 =>
              (Finset.mem_insert.mp hx1).elim
                (fun h => ⟨e, Finset.mem_insert_self _ _, congrArg Prod.fst h⟩) fun hm =>
                match hinv _ hm with | ⟨e₀, he₀, heq⟩ => ⟨e₀, Finset.mem_insert_of_mem he₀, heq⟩

/-- **Blind Null-Decryption to Ideal Ephemeral-Collision Bound (`qOps.choose 2 / q`).** -/
public theorem signcrypt_blindNullDec_avg_le [Fintype G] [DecidableEq G]
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    (H : SigncryptDomain Salt G n → BitString n) (a : Salt) (pkS pkR : G)
    (B : SigncryptOnline Salt G State n) (qOps : ℕ) :
    |(∑ f : G × SigncryptOp n → BitString n,
        (uniformOracle (G × SigncryptOp n) (BitString n) f).toReal *
          Pr[(signcryptBlindNullDecLoop (q := q) g H a pkS pkR B qOps none).run
            fun x => pure (f x)]) -
      Pr[(signcryptCcaIdealLoop (q := q) g a pkS pkR B qOps none).run fun x => pure (H x)]| ≤
      ((qOps.choose 2 : ℕ) : ℝ) / (q : ℝ) := by
  simpa only [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
    Finset.card_empty, zero_mul, zero_add, pow_zero, div_one, one_mul, mul_one] using
    abs_cylinderAcc_blindNullDec_sub_ideal_le hgen H a pkS pkR B qOps ∅ none ∅
      (fun _ => fun _ => false) (fun _ hx => absurd hx (Finset.notMem_empty _))

/-- **Blind `IND-CCA` to Ideal Combined Bound (`qOps / 2 ^ n + qOps.choose 2 / q`).** -/
public theorem signcrypt_blindCca_avg_le [Fintype G] [DecidableEq G]
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    (H : SigncryptDomain Salt G n → BitString n) (a : Salt) (pkS pkR : G)
    (B : SigncryptOnline Salt G State n) (qOps : ℕ) :
    |(∑ f : G × SigncryptOp n → BitString n,
        (uniformOracle (G × SigncryptOp n) (BitString n) f).toReal *
          Pr[(signcryptBlindCcaProg (q := q) g a pkS pkR f B qOps [] none).run
            fun x => pure (H x)]) -
      Pr[(signcryptCcaIdealLoop (q := q) g a pkS pkR B qOps none).run fun x => pure (H x)]| ≤
      (qOps : ℝ) / (2 ^ n : ℝ) + ((qOps.choose 2 : ℕ) : ℝ) / (q : ℝ) := by
  refine (abs_sub_le _ (∑ f, (uniformOracle (G × SigncryptOp n) (BitString n) f).toReal *
    Pr[(signcryptBlindNullDecLoop (q := q) g H a pkS pkR B qOps none).run
      fun x => pure (f x)]) _).trans (add_le_add ?_
        (signcrypt_blindNullDec_avg_le hgen H a pkS pkR B qOps))
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun f _ => ?_).trans
    (signcrypt_blindIntCtxt_avg_le (q := q) g H a pkS pkR B qOps)
  rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left
    (abs_signcryptBlindCca_sub_nullDec_le g H f a pkS pkR B qOps [] none) ENNReal.toReal_nonneg

end BlindCca

end Cslib.Crypto.AIROM
