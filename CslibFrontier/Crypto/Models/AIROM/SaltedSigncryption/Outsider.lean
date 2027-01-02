/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption.Experiments
import CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption.Blind
import CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption.Planting
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Outsider `INT-CTXT`, `IND$-CPA`, `IND-CCA`, and `IND$-CCA` Security in `BF-ROM`

Combines slice planting (`Planting`) with blind information-theoretic bounds (`Blind`) to prove
unconditional `(P, T)`-`BF-ROM` bounds against adaptive outsider adversaries knowing
`(salt, pkS, pkR)`: `INT-CTXT` (`bfrom_signcrypt_intCtxt_le_hit`, `_le_cdh`), `IND$-CPA`
(`bfrom_signcrypt_indCpa_le_hit`, `_le_cdh`), `IND-CCA` (`bfrom_signcrypt_indCca_le_hit`,
`_le_cdh`), and uniform-ciphertext `IND$-CCA` (`bfrom_signcrypt_indCcaUniform_le_hit`, `_le_cdh`).
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Planted-Real to Blind Loop Identities and Outsider Slice-Planting Core -/

section OutsiderHelpers

variable {Salt G State : Type} {q n : ℕ}
  [AddCommGroup G] [Module (ZMod q) G] [NeZero q]

private theorem run_signcryptIntCtxtLoop_extend_eq_blind [DecidableEq G]
    (g : G) (H : SigncryptDomain Salt G n → BitString n) (f : G × SigncryptOp n → BitString n)
    (a : Salt) (skS skR : ZMod q) (B : SigncryptOnline Salt G State n) :
    ∀ (r : ℕ) (log : List (SigncryptCiphertext G n)) (st : Option (State × SigncryptReply G n))
      (won : Bool),
      (signcryptIntCtxtLoop g a skS skR B r log st won).run
          (fun x => pure (Function.extend (signcryptSliceEmb a (skS • g) (skR • g) skR) f H x)) =
        (signcryptBlindIntCtxtProg (q := q) g a (skS • g) (skR • g) f B r log st won).run
          fun x => pure (Function.extend (signcryptSliceEmb a (skS • g) (skR • g) skR) f H x)
  | 0, _, _, _ => rfl
  | r' + 1, log, st, won => by
    have hinj := signcryptSliceEmb_injective (Salt := Salt) (n := n) a (skS • g) (skR • g) skR
    rw [signcryptIntCtxtLoop, signcryptBlindIntCtxtProg, run_bind, run_bind]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp with
    | inr _ => rfl
    | inl qry => cases qry with
      | signcrypt m st' =>
        simp only [run_bind, run_sample, run_query, pure_bind]
        refine congrArg (_ >>= ·) (funext fun e => ?_)
        have hpad : Function.extend (signcryptSliceEmb a (skS • g) (skR • g) skR) f H
            ⟨a, skS • g, skR • g, e • g, skS • (skR • g), e • (skR • g), .pad⟩ =
            f (e • g, .pad) := by
          rw [smul_comm skS skR g, smul_comm e skR g]
          exact hinj.extend_apply f H (e • g, .pad)
        have htag (c : BitString n) :
            Function.extend (signcryptSliceEmb a (skS • g) (skR • g) skR) f H
              ⟨a, skS • g, skR • g, e • g, skS • (skR • g), e • (skR • g), .tag c⟩ =
              f (e • g, .tag c) := by
          rw [smul_comm skS skR g, smul_comm e skR g]
          exact hinj.extend_apply f H (e • g, .tag c)
        rw [hpad, htag]
        exact run_signcryptIntCtxtLoop_extend_eq_blind g H f a skS skR B r' _ _ won
      | unsigncrypt ct st' =>
        simp only [run_bind, run_query, pure_bind]
        have htag : Function.extend (signcryptSliceEmb a (skS • g) (skR • g) skR) f H
            ⟨a, skS • g, skR • g, ct.ephPK, skR • (skS • g), skR • ct.ephPK, .tag ct.body⟩ =
            f (ct.ephPK, .tag ct.body) :=
          hinj.extend_apply f H (ct.ephPK, .tag ct.body)
        rw [htag]
        exact run_signcryptIntCtxtLoop_extend_eq_blind g H f a skS skR B r' log _ _

private theorem run_signcryptCcaRealLoop_extend_eq_blind [DecidableEq G]
    (g : G) (H : SigncryptDomain Salt G n → BitString n) (f : G × SigncryptOp n → BitString n)
    (a : Salt) (skS skR : ZMod q) (B : SigncryptOnline Salt G State n) :
    ∀ (r : ℕ) (log : List (SigncryptCiphertext G n)) (st : Option (State × SigncryptReply G n)),
      (signcryptCcaRealLoop g a skS skR B r log st).run
          (fun x => pure (Function.extend (signcryptSliceEmb a (skS • g) (skR • g) skR) f H x)) =
        (signcryptBlindCcaProg (q := q) g a (skS • g) (skR • g) f B r log st).run
          fun x => pure (Function.extend (signcryptSliceEmb a (skS • g) (skR • g) skR) f H x)
  | 0, _, _ => rfl
  | r' + 1, log, st => by
    have hinj := signcryptSliceEmb_injective (Salt := Salt) (n := n) a (skS • g) (skR • g) skR
    rw [signcryptCcaRealLoop, signcryptBlindCcaProg, run_bind, run_bind]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp with
    | inr _ => rfl
    | inl qry => cases qry with
      | signcrypt m st' =>
        simp only [run_bind, run_sample, run_query, pure_bind]
        refine congrArg (_ >>= ·) (funext fun e => ?_)
        have hpad : Function.extend (signcryptSliceEmb a (skS • g) (skR • g) skR) f H
            ⟨a, skS • g, skR • g, e • g, skS • (skR • g), e • (skR • g), .pad⟩ =
            f (e • g, .pad) := by
          rw [smul_comm skS skR g, smul_comm e skR g]
          exact hinj.extend_apply f H (e • g, .pad)
        have htag (c : BitString n) :
            Function.extend (signcryptSliceEmb a (skS • g) (skR • g) skR) f H
              ⟨a, skS • g, skR • g, e • g, skS • (skR • g), e • (skR • g), .tag c⟩ =
              f (e • g, .tag c) := by
          rw [smul_comm skS skR g, smul_comm e skR g]
          exact hinj.extend_apply f H (e • g, .tag c)
        rw [hpad, htag]
        exact run_signcryptCcaRealLoop_extend_eq_blind g H f a skS skR B r' _ _
      | unsigncrypt ct st' =>
        dsimp only
        by_cases hmem : ct ∈ log
        · simp only [hmem, ↓reduceIte]
          exact run_signcryptCcaRealLoop_extend_eq_blind g H f a skS skR B r' log _
        · simp only [hmem, ↓reduceIte, run_bind, run_query, pure_bind]
          have htag : Function.extend (signcryptSliceEmb a (skS • g) (skR • g) skR) f H
              ⟨a, skS • g, skR • g, ct.ephPK, skR • (skS • g), skR • ct.ephPK, .tag ct.body⟩ =
              f (ct.ephPK, .tag ct.body) :=
            hinj.extend_apply f H (ct.ephPK, .tag ct.body)
          have hpad : Function.extend (signcryptSliceEmb a (skS • g) (skR • g) skR) f H
              ⟨a, skS • g, skR • g, ct.ephPK, skR • (skS • g), skR • ct.ephPK, .pad⟩ =
              f (ct.ephPK, .pad) :=
            hinj.extend_apply f H (ct.ephPK, .pad)
          rw [htag]
          by_cases hok : f (ct.ephPK, .tag ct.body) = ct.tag
          · simp only [hok, ↓reduceIte, run_bind, run_query, pure_bind, hpad]
            exact run_signcryptCcaRealLoop_extend_eq_blind g H f a skS skR B r' log _
          · simp only [hok, ↓reduceIte]
            exact run_signcryptCcaRealLoop_extend_eq_blind g H f a skS skR B r' log _

omit [AddCommGroup G] [Module (ZMod q) G] in
private theorem bfrom_outsider_exp_expand [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype G] [DecidableEq G] {P : ℕ}
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P)
    (body : Salt → ZMod q → ZMod q →
      ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool) :
    (Game.succProbability (evalAgainstOracle O.toPMF (do
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        let skS ← ProbOracleComp.sample ($ᵗ ZMod q)
        let skR ← ProbOracleComp.sample ($ᵗ ZMod q)
        body a skS skR)) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (q : ℝ)⁻¹ * ∑ skS : ZMod q,
        (q : ℝ)⁻¹ * ∑ skR : ZMod q,
          ∑ H, (O.toPMF H).toReal * Pr[(body a skS skR).run fun x => pure (H x)] := by
  have hqcard : (Fintype.card (ZMod q) : ℝ) = (q : ℝ) := by simp [ZMod.card]
  rw [Game.coe_succProbability, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, hqcard, div_eq_inv_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans <|
    Finset.sum_congr rfl fun skS _ => Finset.sum_comm.trans <|
    Finset.sum_congr rfl fun skR _ => Finset.sum_congr rfl fun H _ => by ring

omit [AddCommGroup G] [Module (ZMod q) G] in
private theorem bfrom_outsider_hit_expand [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype G] [DecidableEq G] {P : ℕ}
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P)
    (body : Salt → ZMod q → ZMod q → (G × SigncryptOp n → BitString n) →
      ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool) :
    (Game.succProbability (evalAgainstOracle O.toPMF (do
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        let skS ← ProbOracleComp.sample ($ᵗ ZMod q)
        let skR ← ProbOracleComp.sample ($ᵗ ZMod q)
        let f ← ProbOracleComp.sample ($ᵗ (G × SigncryptOp n → BitString n))
        body a skS skR f)) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (q : ℝ)⁻¹ * ∑ skS : ZMod q,
        (q : ℝ)⁻¹ * ∑ skR : ZMod q,
          ∑ H, (O.toPMF H).toReal * ∑ f : G × SigncryptOp n → BitString n,
            (uniformOracle (G × SigncryptOp n) (BitString n) f).toReal *
              Pr[(body a skS skR f).run fun x => pure (H x)] := by
  rw [bfrom_outsider_exp_expand (q := q)]
  simp_rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform]
  rfl

omit [NeZero q] in
private theorem bfrom_outsider_pt_le [Fintype Salt] [DecidableEq Salt]
    [Fintype G] [DecidableEq G] {P : ℕ}
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P) (g : G)
    (realRun idealRun : Salt → ZMod q → ZMod q → (SigncryptDomain Salt G n → BitString n) → ℝ)
    (blindRun hitRun : Salt → ZMod q → ZMod q → (SigncryptDomain Salt G n → BitString n) →
      (G × SigncryptOp n → BitString n) → ℝ)
    {err : ℝ} (herr : 0 ≤ err)
    (hreal : ∀ a skS skR H, 0 ≤ realRun a skS skR H ∧ realRun a skS skR H ≤ 1)
    (hideal : ∀ a skS skR H, 0 ≤ idealRun a skS skR H ∧ idealRun a skS skR H ≤ 1)
    (hstep : ∀ a skS skR H f,
      |realRun a skS skR
          (Function.extend (signcryptSliceEmb a (skS • g) (skR • g) skR) f H) -
        blindRun a skS skR H f| ≤ hitRun a skS skR H f)
    (hblind : ∀ a skS skR H,
      |(∑ f : G × SigncryptOp n → BitString n,
          (uniformOracle (G × SigncryptOp n) (BitString n) f).toReal * blindRun a skS skR H f) -
        idealRun a skS skR H| ≤ err)
    (a : Salt) (skS skR : ZMod q) :
    let badImg := O.fixed.image fun d => (d.salt, d.senderPK, d.receiverPK)
    |∑ H, (O.toPMF H).toReal * (realRun a skS skR H - idealRun a skS skR H)| ≤
      (if (a, skS • g, skR • g) ∈ badImg then (1 : ℝ) else 0) +
        (∑ H, (O.toPMF H).toReal * ∑ f : G × SigncryptOp n → BitString n,
          (uniformOracle (G × SigncryptOp n) (BitString n) f).toReal * hitRun a skS skR H f) +
        err := by
  intro badImg
  by_cases hb : (a, skS • g, skR • g) ∈ badImg
  · rw [ite_eq_left hb]
    have h1 : |∑ H, (O.toPMF H).toReal * (realRun a skS skR H - idealRun a skS skR H)| ≤ 1 :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun H _ => by
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg
          (abs_sub_le_iff.mpr ⟨by linarith [(hreal a skS skR H).2, (hideal a skS skR H).1],
            by linarith [(hreal a skS skR H).1, (hideal a skS skR H).2]⟩)).trans_eq
        (Probability.PMF.sum_toReal O.toPMF)
    have hnn : 0 ≤ ∑ H, (O.toPMF H).toReal * ∑ f : G × SigncryptOp n → BitString n,
        (uniformOracle (G × SigncryptOp n) (BitString n) f).toReal * hitRun a skS skR H f :=
      Finset.sum_nonneg fun H _ => mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun f _ => mul_nonneg ENNReal.toReal_nonneg
          ((abs_nonneg _).trans (hstep a skS skR H f)))
    linarith
  · rw [ite_eq_right hb, zero_add]
    have hfree : ∀ p : G × SigncryptOp n, signcryptSliceEmb a (skS • g) (skR • g) skR p ∉
        O.fixed := fun p hp => hb (Finset.mem_image.mpr ⟨_, hp, rfl⟩)
    have hrew : ∑ H, (O.toPMF H).toReal * (realRun a skS skR H - idealRun a skS skR H) =
        ∑ H, (O.toPMF H).toReal *
          ((∑ f : G × SigncryptOp n → BitString n,
              (uniformOracle (G × SigncryptOp n) (BitString n) f).toReal *
                realRun a skS skR
                  (Function.extend (signcryptSliceEmb a (skS • g) (skR • g) skR) f H)) -
            idealRun a skS skR H) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib,
        sum_toReal_extend_eq O (signcryptSliceEmb_injective a (skS • g) (skR • g) skR)
          hfree (realRun a skS skR)]
    rw [hrew]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun H => (O.toPMF H).toReal *
        ((∑ f : G × SigncryptOp n → BitString n,
          (uniformOracle (G × SigncryptOp n) (BitString n) f).toReal * hitRun a skS skR H f) +
          err)) fun H _ => ?_).trans_eq ?_
    · rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      refine mul_le_mul_of_nonneg_left ((abs_sub_le _
        (∑ f : G × SigncryptOp n → BitString n,
          (uniformOracle (G × SigncryptOp n) (BitString n) f).toReal *
            blindRun a skS skR H f) _).trans (add_le_add ?_ (hblind a skS skR H)))
        ENNReal.toReal_nonneg
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun f _ => by
        rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hstep a skS skR H f) ENNReal.toReal_nonneg
    · simp_rw [mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, Probability.PMF.sum_toReal O.toPMF, one_mul]

private theorem bfrom_outsider_slice_avg_le [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype G] [DecidableEq G] {P : ℕ}
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P)
    {g : G} (hgen : P = 0 ∨ Function.Injective (fun x : ZMod q => x • g))
    (realRun idealRun : Salt → ZMod q → ZMod q → (SigncryptDomain Salt G n → BitString n) → ℝ)
    (blindRun hitRun : Salt → ZMod q → ZMod q → (SigncryptDomain Salt G n → BitString n) →
      (G × SigncryptOp n → BitString n) → ℝ)
    {err : ℝ} (herr : 0 ≤ err)
    (hreal : ∀ a skS skR H, 0 ≤ realRun a skS skR H ∧ realRun a skS skR H ≤ 1)
    (hideal : ∀ a skS skR H, 0 ≤ idealRun a skS skR H ∧ idealRun a skS skR H ≤ 1)
    (hstep : ∀ a skS skR H f,
      |realRun a skS skR
          (Function.extend (signcryptSliceEmb a (skS • g) (skR • g) skR) f H) -
        blindRun a skS skR H f| ≤ hitRun a skS skR H f)
    (hblind : ∀ a skS skR H,
      |(∑ f : G × SigncryptOp n → BitString n,
          (uniformOracle (G × SigncryptOp n) (BitString n) f).toReal * blindRun a skS skR H f) -
        idealRun a skS skR H| ≤ err) :
    |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (q : ℝ)⁻¹ * ∑ skS : ZMod q,
        (q : ℝ)⁻¹ * ∑ skR : ZMod q,
          ∑ H, (O.toPMF H).toReal * (realRun a skS skR H - idealRun a skS skR H)| ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        ((Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (q : ℝ)⁻¹ * ∑ skS : ZMod q,
          (q : ℝ)⁻¹ * ∑ skR : ZMod q,
            ∑ H, (O.toPMF H).toReal * ∑ f : G × SigncryptOp n → BitString n,
              (uniformOracle (G × SigncryptOp n) (BitString n) f).toReal *
                hitRun a skS skR H f) + err := by
  have hSpos : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
  let badImg := O.fixed.image fun d => (d.salt, d.senderPK, d.receiverPK)
  have hpull (F : Salt → ZMod q → ZMod q → ℝ) :
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (q : ℝ)⁻¹ * ∑ skS : ZMod q,
          (q : ℝ)⁻¹ * ∑ skR : ZMod q, F a skS skR =
        ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2)⁻¹ *
          ∑ a : Salt, ∑ skS : ZMod q, ∑ skR : ZMod q, F a skS skR := by
    simp_rw [← Finset.mul_sum]
    ring
  rw [hpull, hpull, abs_mul, abs_of_nonneg (by positivity)]
  have htri : |∑ a : Salt, ∑ skS : ZMod q, ∑ skR : ZMod q,
        ∑ H, (O.toPMF H).toReal * (realRun a skS skR H - idealRun a skS skR H)| ≤
      (∑ a : Salt, ∑ skS : ZMod q, ∑ skR : ZMod q,
        (if (a, skS • g, skR • g) ∈ badImg then (1 : ℝ) else 0)) +
      (∑ a : Salt, ∑ skS : ZMod q, ∑ skR : ZMod q,
        ∑ H, (O.toPMF H).toReal * ∑ f : G × SigncryptOp n → BitString n,
          (uniformOracle (G × SigncryptOp n) (BitString n) f).toReal * hitRun a skS skR H f) +
      ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) * err := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun a _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun skS _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun skR _ =>
        bfrom_outsider_pt_le O g realRun idealRun blindRun hitRun herr hreal hideal hstep hblind
          a skS skR).trans_eq ?_
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  refine (mul_le_mul_of_nonneg_left htri (by positivity)).trans ?_
  rw [mul_add, mul_add, inv_mul_cancel_left₀ (by positivity)]
  have hbad : ∑ a : Salt, ∑ skS : ZMod q, ∑ skR : ZMod q,
      (if (a, skS • g, skR • g) ∈ badImg then (1 : ℝ) else 0) ≤ (P : ℝ) := by
    rcases hgen with rfl | hinj
    · have hempty : O.fixed = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero O.card_le)
      simp [badImg, hempty]
    · exact (sum_triple_mem_image_le O.fixed (fun d => (d.salt, d.senderPK, d.receiverPK))
        hinj).trans (by exact_mod_cast O.card_le)
  have h1 : ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2)⁻¹ *
      ∑ a : Salt, ∑ skS : ZMod q, ∑ skR : ZMod q,
        (if (a, skS • g, skR • g) ∈ badImg then (1 : ℝ) else 0) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hbad (by positivity)
  linarith

private theorem outsider_avg_sub [Fintype Salt]
    {q : ℕ} [NeZero q] {α : Type} [Fintype α] (w : α → ℝ)
    (f₁ f₂ : Salt → ZMod q → ZMod q → α → ℝ) :
    ((Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (q : ℝ)⁻¹ * ∑ skS : ZMod q,
        (q : ℝ)⁻¹ * ∑ skR : ZMod q, ∑ H, w H * f₁ a skS skR H) -
      ((Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (q : ℝ)⁻¹ * ∑ skS : ZMod q,
        (q : ℝ)⁻¹ * ∑ skR : ZMod q, ∑ H, w H * f₂ a skS skR H) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (q : ℝ)⁻¹ * ∑ skS : ZMod q,
        (q : ℝ)⁻¹ * ∑ skR : ZMod q, ∑ H, w H * (f₁ a skS skR H - f₂ a skS skR H) := by
  simp only [← mul_sub, ← Finset.sum_sub_distrib]

omit [NeZero q] in
private theorem abs_blindProg_extend_sub_le [DecidableEq Salt] [DecidableEq G]
    (g : G) (H : SigncryptDomain Salt G n → BitString n) (f : G × SigncryptOp n → BitString n)
    (a : Salt) (skS skR : ZMod q)
    (prog : ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool) :
    |Pr[prog.run fun x => pure (Function.extend (signcryptSliceEmb a (skS • g) (skR • g) skR)
          f H x)] -
        Pr[prog.run fun x => pure (H x)]| ≤
      Pr[((simulateState (OracleComp.traceHandler ProbOracleComp.query
            (signcryptStatEmit a (skS • g) (skR • g))) prog).run [] >>=
          fun p => pure (decide ((skS * skR) • g ∈ p.2))).run fun x => pure (H x)] :=
  abs_run_sub_le_trace_mem
    (Function.extend (signcryptSliceEmb a (skS • g) (skR • g) skR) f H) H
    (signcryptStatEmit a (skS • g) (skR • g)) ((skS * skR) • g)
    (fun d _ hnot => Function.extend_apply' _ _ _ (signcryptSliceEmb_notMem_range fun h =>
      hnot (by
        have hdh : skR • (skS • g) = (skS * skR) • g := by rw [smul_smul, mul_comm]
        simp [signcryptStatEmit, h.1, h.2.1, h.2.2.1, h.2.2.2, hdh]))) prog

private theorem ccaIdealLoop_eq_uniformLoop_of_bijective [Fintype G]
    {g : G} (hbij : Function.Bijective (fun x : ZMod q => x • g))
    (H : SigncryptDomain Salt G n → BitString n) (a : Salt) (pkS pkR : G)
    (B : SigncryptOnline Salt G State n)
    (r : ℕ) (st : Option (State × SigncryptReply G n)) :
    let _ : Nonempty G := ⟨0⟩
    ProbComp.eval ((signcryptCcaIdealLoop (q := q) g a pkS pkR B r st).run fun x => pure (H x)) =
      ProbComp.eval ((signcryptCcaUniformLoop a pkS pkR B r st).run fun x => pure (H x)) := by
  intro _
  induction r generalizing st with
  | zero => rfl
  | succ r' ih =>
    rw [signcryptCcaIdealLoop, signcryptCcaUniformLoop, run_bind, run_bind,
      ProbComp.eval_bind, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | inr _ => rfl
    | inl qry => cases qry with
      | unsigncrypt _ _ => exact ih _
      | signcrypt _ st' =>
        simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
        have hm := Probability.PMF.uniformOfFintype_map_equiv (Equiv.ofBijective _ hbij)
        let k (eph : G) : Game := (PMF.uniformOfFintype (BitString n)).bind fun c =>
          (PMF.uniformOfFintype (BitString n)).bind fun t =>
            ProbComp.eval ((signcryptCcaUniformLoop a pkS pkR B r'
              (some (st', .inl ⟨eph, c, t⟩))).run fun x => pure (H x))
        have hrew : ((PMF.uniformOfFintype (ZMod q)).bind fun e =>
            (PMF.uniformOfFintype (BitString n)).bind fun c =>
              (PMF.uniformOfFintype (BitString n)).bind fun t =>
                ProbComp.eval ((signcryptCcaIdealLoop (q := q) g a pkS pkR B r'
                  (some (st', .inl ⟨e • g, c, t⟩))).run fun x => pure (H x))) =
            (PMF.uniformOfFintype (ZMod q)).bind fun e => k (e • g) :=
          congrArg (PMF.bind _) (funext fun e => congrArg (PMF.bind _) (funext fun c =>
            congrArg (PMF.bind _) (funext fun t => ih _)))
        rw [hrew]
        simpa only [k, PMF.bind_map, Function.comp_def, Equiv.ofBijective_apply] using
          congrArg (fun ν => ν.bind k) hm

end OutsiderHelpers

/-! ### Main Outsider `BF-ROM` and Pure-ROM Theorems -/

section MainOutsider

variable {Salt G State : Type} {q n P qOps T : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [NeZero q]

private theorem bfrom_signcrypt_intCtxt_le_hit_aux
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P)
    {g : G} (hgen : P = 0 ∨ Function.Injective (fun x : ZMod q => x • g))
    (B : SigncryptOnline Salt G State n) :
    (Game.succProbability (bfromGame O (signcryptIntCtxtExperiment q g qOps) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        (Game.succProbability (bfromGame O (signcryptIntCtxtHitExperiment q g qOps) B) : ℝ) +
        (qOps : ℝ) / (2 ^ n : ℝ) := by
  have hr := bfrom_outsider_exp_expand (q := q) O (fun a skS skR =>
    signcryptIntCtxtLoop g a skS skR B qOps [] none false)
  have hh := bfrom_outsider_hit_expand (q := q) O (fun a skS skR f =>
    (simulateState (OracleComp.traceHandler ProbOracleComp.query
      (signcryptStatEmit a (skS • g) (skR • g)))
      (signcryptBlindIntCtxtProg (q := q) g a (skS • g) (skR • g) f B qOps [] none
        false)).run [] >>= fun p => pure (decide ((skS * skR) • g ∈ p.2)))
  change (Game.succProbability (evalAgainstOracle O.toPMF _) : ℝ) ≤ _
  unfold signcryptIntCtxtExperiment
  rw [hr]
  have hsub : (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (q : ℝ)⁻¹ * ∑ skS : ZMod q,
        (q : ℝ)⁻¹ * ∑ skR : ZMod q, ∑ H, (O.toPMF H).toReal *
          Pr[(signcryptIntCtxtLoop g a skS skR B qOps [] none false).run fun x => pure (H x)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (q : ℝ)⁻¹ * ∑ skS : ZMod q,
        (q : ℝ)⁻¹ * ∑ skR : ZMod q, ∑ H, (O.toPMF H).toReal *
          (Pr[(signcryptIntCtxtLoop g a skS skR B qOps [] none false).run fun x => pure (H x)] -
            0) := by simp_rw [sub_zero]
  rw [hsub]
  refine (le_abs_self _).trans <| (bfrom_outsider_slice_avg_le (err := (qOps : ℝ) / (2 ^ n : ℝ))
    O hgen
    (fun a skS skR H => Pr[(signcryptIntCtxtLoop g a skS skR B qOps [] none false).run
      fun x => pure (H x)])
    (fun _ _ _ _ => 0)
    (fun a skS skR H f => Pr[(signcryptBlindIntCtxtProg (q := q) g a (skS • g) (skR • g) f
      B qOps [] none false).run fun x => pure (H x)])
    (fun a skS skR H f => Pr[((simulateState (OracleComp.traceHandler ProbOracleComp.query
      (signcryptStatEmit a (skS • g) (skR • g)))
      (signcryptBlindIntCtxtProg (q := q) g a (skS • g) (skR • g) f B qOps [] none false)).run []
        >>= fun p => pure (decide ((skS * skR) • g ∈ p.2))).run fun x => pure (H x)])
    (by positivity)
    (fun _ _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ _ _ => ⟨le_rfl, zero_le_one⟩)
    (fun a skS skR H f => by
      rw [run_signcryptIntCtxtLoop_extend_eq_blind]
      exact abs_blindProg_extend_sub_le g H f a skS skR _)
    (fun a skS skR H => by
      simpa only [sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)] using
        signcrypt_blindIntCtxt_avg_le (q := q) g H a (skS • g) (skR • g) B qOps)).trans_eq ?_
  rw [← hh]
  rfl

/-- **BF-ROM Outsider `INT-CTXT` Bound (hitting form).** Holds unconditionally for all `P : Nat`. -/
public theorem bfrom_signcrypt_intCtxt_le_hit
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P)
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    (B : SigncryptOnline Salt G State n) :
    (Game.succProbability (bfromGame O (signcryptIntCtxtExperiment q g qOps) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        (Game.succProbability (bfromGame O (signcryptIntCtxtHitExperiment q g qOps) B) : ℝ) +
        (qOps : ℝ) / (2 ^ n : ℝ) :=
  bfrom_signcrypt_intCtxt_le_hit_aux O (Or.inr hgen) B

/-- **Pure-ROM (`P = 0`) Outsider `INT-CTXT` Bound (hitting form).** Requires no generator
injectivity since `O.fixed = ∅`. -/
public theorem bfrom_signcrypt_intCtxt_le_hit_zero
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) 0)
    (g : G) (B : SigncryptOnline Salt G State n) :
    (Game.succProbability (bfromGame O (signcryptIntCtxtExperiment q g qOps) B) : ℝ) ≤
      (Game.succProbability (bfromGame O (signcryptIntCtxtHitExperiment q g qOps) B) : ℝ) +
        (qOps : ℝ) / (2 ^ n : ℝ) := by
  simpa only [Nat.cast_zero, zero_div, zero_add] using
    bfrom_signcrypt_intCtxt_le_hit_aux (qOps := qOps) O (Or.inl rfl) B

/-- **BF-ROM Outsider `INT-CTXT` Bound (single-guess CDH form).** -/
public theorem bfrom_signcrypt_intCtxt_le_cdh
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P)
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    {B : SigncryptOnline Salt G State n} (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (signcryptIntCtxtExperiment q g qOps) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        ((qOps * T : ℕ) : ℝ) *
          (Game.succProbability (bfromGame O (signcryptIntCtxtCdhExperiment q g qOps T) B) : ℝ) +
        (qOps : ℝ) / (2 ^ n : ℝ) := by
  have h1 := bfrom_signcrypt_intCtxt_le_hit (qOps := qOps) O hgen B
  have h2 := succProbability_signcryptIntCtxtHit_le_cdh (q := q) (qOps := qOps) O g hB
  linarith

/-- **BF-ROM Outsider `IND$-CPA` Bound (hitting form).** -/
public theorem bfrom_signcrypt_indCpa_le_hit
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P)
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    (B : Salt × G × G × Option (State × SigncryptCiphertext G n) →
      ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n)
        ((BitString n × State) ⊕ Bool)) :
    (Game.advantage (bfromGame O (signcryptCpaRealExperiment q g qOps) B)
      (bfromGame O (signcryptCpaIdealExperiment q g qOps) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        (Game.succProbability (bfromGame O (signcryptCpaHitExperiment q g qOps) B) : ℝ) +
        ((qOps.choose 2 : ℕ) : ℝ) / (q : ℝ) := by
  let Be := embedSigncryptCpaOnline B
  rw [Game.coe_advantage]
  have hr := bfrom_outsider_exp_expand (q := q) O (fun a skS skR =>
    signcryptCcaRealLoop g a skS skR Be qOps [] none)
  have hi := bfrom_outsider_exp_expand (q := q) O (fun a skS skR =>
    signcryptCcaIdealLoop (q := q) g a (skS • g) (skR • g) Be qOps none)
  have hh := bfrom_outsider_hit_expand (q := q) O (fun a skS skR f =>
    (simulateState (OracleComp.traceHandler ProbOracleComp.query
      (signcryptStatEmit a (skS • g) (skR • g)))
      (signcryptBlindCcaProg (q := q) g a (skS • g) (skR • g) f Be qOps [] none)).run []
      >>= fun p => pure (decide ((skS * skR) • g ∈ p.2)))
  change |(Game.succProbability (evalAgainstOracle O.toPMF _) : ℝ) -
      (Game.succProbability (evalAgainstOracle O.toPMF _) : ℝ)| ≤ _
  unfold signcryptCpaRealExperiment signcryptCpaIdealExperiment signcryptCcaRealExperiment
    signcryptCcaIdealExperiment
  rw [hr, hi, outsider_avg_sub]
  refine (bfrom_outsider_slice_avg_le (err := ((qOps.choose 2 : ℕ) : ℝ) / (q : ℝ)) O (Or.inr hgen)
    (fun a skS skR H => Pr[(signcryptCcaRealLoop g a skS skR Be qOps [] none).run
      fun x => pure (H x)])
    (fun a skS skR H => Pr[(signcryptCcaIdealLoop (q := q) g a (skS • g) (skR • g) Be qOps
      none).run fun x => pure (H x)])
    (fun a skS skR H f => Pr[(signcryptBlindCcaProg (q := q) g a (skS • g) (skR • g) f Be
      qOps [] none).run fun x => pure (H x)])
    (fun a skS skR H f => Pr[((simulateState (OracleComp.traceHandler ProbOracleComp.query
      (signcryptStatEmit a (skS • g) (skR • g)))
      (signcryptBlindCcaProg (q := q) g a (skS • g) (skR • g) f Be qOps [] none)).run []
        >>= fun p => pure (decide ((skS * skR) • g ∈ p.2))).run fun x => pure (H x)])
    (by positivity)
    (fun _ _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun a skS skR H f => by
      rw [run_signcryptCcaRealLoop_extend_eq_blind]
      exact abs_blindProg_extend_sub_le g H f a skS skR _)
    (fun a skS skR H => by
      simp_rw [Be, signcryptBlindCca_embedCpa_eq g B H _ a (skS • g) (skR • g) qOps [] none]
      exact signcrypt_blindNullDec_avg_le (q := q) hgen H a (skS • g) (skR • g) Be
        qOps)).trans_eq ?_
  rw [← hh]
  rfl

/-- **BF-ROM Outsider `IND$-CPA` Bound (single-guess CDH form).** -/
public theorem bfrom_signcrypt_indCpa_le_cdh
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P)
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    {B : Salt × G × G × Option (State × SigncryptCiphertext G n) →
      ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n)
        ((BitString n × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (signcryptCpaRealExperiment q g qOps) B)
      (bfromGame O (signcryptCpaIdealExperiment q g qOps) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        (((qOps + 1) * T : ℕ) : ℝ) *
          (Game.succProbability (bfromGame O (signcryptCpaCdhExperiment q g qOps T) B) : ℝ) +
        ((qOps.choose 2 : ℕ) : ℝ) / (q : ℝ) := by
  have h1 := bfrom_signcrypt_indCpa_le_hit (qOps := qOps) O hgen B
  have h2 := succProbability_signcryptCpaHit_le_cdh (q := q) (qOps := qOps) O g hB
  linarith

/-- **BF-ROM Outsider `IND-CCA` Bound (hitting form).** -/
public theorem bfrom_signcrypt_indCca_le_hit
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P)
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    (B : SigncryptOnline Salt G State n) :
    (Game.advantage (bfromGame O (signcryptCcaRealExperiment q g qOps) B)
      (bfromGame O (signcryptCcaIdealExperiment q g qOps) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        (Game.succProbability (bfromGame O (signcryptCcaHitExperiment q g qOps) B) : ℝ) +
        (qOps : ℝ) / (2 ^ n : ℝ) + ((qOps.choose 2 : ℕ) : ℝ) / (q : ℝ) := by
  rw [Game.coe_advantage]
  have hr := bfrom_outsider_exp_expand (q := q) O (fun a skS skR =>
    signcryptCcaRealLoop g a skS skR B qOps [] none)
  have hi := bfrom_outsider_exp_expand (q := q) O (fun a skS skR =>
    signcryptCcaIdealLoop (q := q) g a (skS • g) (skR • g) B qOps none)
  have hh := bfrom_outsider_hit_expand (q := q) O (fun a skS skR f =>
    (simulateState (OracleComp.traceHandler ProbOracleComp.query
      (signcryptStatEmit a (skS • g) (skR • g)))
      (signcryptBlindCcaProg (q := q) g a (skS • g) (skR • g) f B qOps [] none)).run []
      >>= fun p => pure (decide ((skS * skR) • g ∈ p.2)))
  change |(Game.succProbability (evalAgainstOracle O.toPMF _) : ℝ) -
      (Game.succProbability (evalAgainstOracle O.toPMF _) : ℝ)| ≤ _
  unfold signcryptCcaRealExperiment signcryptCcaIdealExperiment
  rw [hr, hi, outsider_avg_sub]
  refine (bfrom_outsider_slice_avg_le
    (err := (qOps : ℝ) / (2 ^ n : ℝ) + ((qOps.choose 2 : ℕ) : ℝ) / (q : ℝ)) O (Or.inr hgen)
    (fun a skS skR H => Pr[(signcryptCcaRealLoop g a skS skR B qOps [] none).run
      fun x => pure (H x)])
    (fun a skS skR H => Pr[(signcryptCcaIdealLoop (q := q) g a (skS • g) (skR • g) B qOps
      none).run fun x => pure (H x)])
    (fun a skS skR H f => Pr[(signcryptBlindCcaProg (q := q) g a (skS • g) (skR • g) f B
      qOps [] none).run fun x => pure (H x)])
    (fun a skS skR H f => Pr[((simulateState (OracleComp.traceHandler ProbOracleComp.query
      (signcryptStatEmit a (skS • g) (skR • g)))
      (signcryptBlindCcaProg (q := q) g a (skS • g) (skR • g) f B qOps [] none)).run []
        >>= fun p => pure (decide ((skS * skR) • g ∈ p.2))).run fun x => pure (H x)])
    (by positivity)
    (fun _ _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun a skS skR H f => by
      rw [run_signcryptCcaRealLoop_extend_eq_blind]
      exact abs_blindProg_extend_sub_le g H f a skS skR _)
    (fun a skS skR H => signcrypt_blindCca_avg_le (q := q) hgen H a (skS • g) (skR • g) B
      qOps)).trans_eq ?_
  rw [← hh, ← add_assoc]
  rfl

/-- **BF-ROM Outsider `IND-CCA` Bound (single-guess CDH form).** -/
public theorem bfrom_signcrypt_indCca_le_cdh
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P)
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    {B : SigncryptOnline Salt G State n} (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (signcryptCcaRealExperiment q g qOps) B)
      (bfromGame O (signcryptCcaIdealExperiment q g qOps) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        (((qOps + 1) * T : ℕ) : ℝ) *
          (Game.succProbability (bfromGame O (signcryptCcaCdhExperiment q g qOps T) B) : ℝ) +
        (qOps : ℝ) / (2 ^ n : ℝ) + ((qOps.choose 2 : ℕ) : ℝ) / (q : ℝ) := by
  have h1 := bfrom_signcrypt_indCca_le_hit (qOps := qOps) O hgen B
  have h2 := succProbability_signcryptCcaHit_le_cdh (q := q) (qOps := qOps) O g hB
  linarith

/-- When `e |-> e * g` is bijective, outsider ideal and uniform-ciphertext (`IND$-CCA`) experiments
induce identical `BF-ROM` games. -/
public theorem bfrom_signcrypt_ccaIdeal_eq_uniform_of_bijective
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P)
    {g : G} (hbij : Function.Bijective (fun x : ZMod q => x • g))
    (B : SigncryptOnline Salt G State n) :
    bfromGame O (signcryptCcaIdealExperiment q g qOps) B =
      bfromGame O (signcryptCcaUniformExperiment q g qOps) B := by
  have : Nonempty G := ⟨0⟩
  simp only [bfromGame, evalAgainstOracle, signcryptCcaIdealExperiment,
    signcryptCcaUniformExperiment, run_bind, run_sample, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  refine congrArg (PMF.bind O.toPMF) (funext fun H => congrArg (PMF.bind _) (funext fun a =>
    congrArg (PMF.bind _) (funext fun skS => congrArg (PMF.bind _) (funext fun skR => ?_))))
  exact ccaIdealLoop_eq_uniformLoop_of_bijective hbij H a (skS • g) (skR • g) B qOps none

/-- **BF-ROM Outsider `IND$-CCA` Uniform-Ciphertext Bound** (hitting form, bijective `e |-> e * g`).
-/
public theorem bfrom_signcrypt_indCcaUniform_le_hit
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P)
    {g : G} (hbij : Function.Bijective (fun x : ZMod q => x • g))
    (B : SigncryptOnline Salt G State n) :
    (Game.advantage (bfromGame O (signcryptCcaRealExperiment q g qOps) B)
      (bfromGame O (signcryptCcaUniformExperiment q g qOps) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        (Game.succProbability (bfromGame O (signcryptCcaHitExperiment q g qOps) B) : ℝ) +
        (qOps : ℝ) / (2 ^ n : ℝ) + ((qOps.choose 2 : ℕ) : ℝ) / (q : ℝ) := by
  rw [← bfrom_signcrypt_ccaIdeal_eq_uniform_of_bijective O hbij B]
  exact bfrom_signcrypt_indCca_le_hit O hbij.injective B

/-- **BF-ROM Outsider `IND$-CCA` Uniform-Ciphertext Bound** (single-guess CDH form). -/
public theorem bfrom_signcrypt_indCcaUniform_le_cdh
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P)
    {g : G} (hbij : Function.Bijective (fun x : ZMod q => x • g))
    {B : SigncryptOnline Salt G State n} (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (signcryptCcaRealExperiment q g qOps) B)
      (bfromGame O (signcryptCcaUniformExperiment q g qOps) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        (((qOps + 1) * T : ℕ) : ℝ) *
          (Game.succProbability (bfromGame O (signcryptCcaCdhExperiment q g qOps T) B) : ℝ) +
        (qOps : ℝ) / (2 ^ n : ℝ) + ((qOps.choose 2 : ℕ) : ℝ) / (q : ℝ) := by
  rw [← bfrom_signcrypt_ccaIdeal_eq_uniform_of_bijective O hbij B]
  exact bfrom_signcrypt_indCca_le_cdh O hbij.injective hB

end MainOutsider

end Cslib.Crypto.AIROM
