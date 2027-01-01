/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAE.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedAE.IntCtxt
public import CslibFrontier.Crypto.Models.AIROM.SaltedAE.IndCpa
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Random-Oracle Encrypt-then-MAC Authenticated Encryption in `BF-ROM` and `AI-ROM`

This umbrella module re-exports the domain-separated, nonce-randomized, salted random-oracle
Encrypt-then-MAC scheme and its `BF-ROM`, `AI-ROM`, and asymptotic `INT-CTXT`, `IND$-CPA`, and
`IND-CCA` security bounds from `CslibFrontier.Crypto.Models.AIROM.SaltedAE.{Defs,IntCtxt,IndCpa}`,
and proves that salting is necessary against large preprocessing advice via a zero-RO-query,
two-query table-lookup attack on the unsalted (`Salt = Unit`) scheme.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedAEInput`, `Cslib.Crypto.AIROM.SaltedAEDomain`,
  `Cslib.Crypto.AIROM.SaltedAECiphertext`, `Cslib.Crypto.AIROM.saltedAEEnc`,
  `Cslib.Crypto.AIROM.saltedAEDec`: domain-separated salted Encrypt-then-MAC scheme.
* `Cslib.Crypto.AIROM.SaltedAEQuery`, `Cslib.Crypto.AIROM.SaltedAEReply`,
  `Cslib.Crypto.AIROM.SaltedAEOnline`, `Cslib.Crypto.AIROM.SaltedAEAdversary`,
  `Cslib.Crypto.AIROM.embedSaltedAECpaOnline`: adaptive encryption/decryption interface and
  `enc`-only online embedding.
* `Cslib.Crypto.AIROM.saltedAEIntCtxtLoop`, `Cslib.Crypto.AIROM.saltedAEIntCtxtExp`,
  `Cslib.Crypto.AIROM.saltedAEIntCtxtGame`: adaptive `INT-CTXT` experiment and `AI-ROM` game.
* `Cslib.Crypto.AIROM.saltedAECcaRealLoop`, `Cslib.Crypto.AIROM.saltedAECcaIdealLoop`,
  `Cslib.Crypto.AIROM.saltedAECcaRealExp`, `Cslib.Crypto.AIROM.saltedAECcaIdealExp`,
  `Cslib.Crypto.AIROM.saltedAECcaRealGame`, `Cslib.Crypto.AIROM.saltedAECcaIdealGame`:
  real-vs-ideal `IND-CCA` experiments and `AI-ROM` games.
* `Cslib.Crypto.AIROM.saltedAECpaRealExp`, `Cslib.Crypto.AIROM.saltedAECpaIdealExp`,
  `Cslib.Crypto.AIROM.saltedAECpaRealGame`, `Cslib.Crypto.AIROM.saltedAECpaIdealGame`:
  real-vs-ideal `IND$-CPA` experiments and `AI-ROM` games.
* `Cslib.Crypto.AIROM.unsaltedAETableAdversary`: zero-RO-query preprocessing adversary against the
  unsalted (`Salt = Unit`) scheme.

## Main results

* `Cslib.Crypto.AIROM.saltedAE_dec_enc`: honest decryption always recovers the encrypted message.
* `Cslib.Crypto.AIROM.bfrom_saltedAE_intCtxt_le`: concrete `BF-ROM` `INT-CTXT` bound.
* `Cslib.Crypto.AIROM.airom_saltedAE_intCtxt_le`: concrete `AI-ROM` `INT-CTXT` bound.
* `Cslib.Crypto.AIROM.negligible_airom_saltedAE_intCtxt`: asymptotic `AI-ROM` `INT-CTXT` security.
* `Cslib.Crypto.AIROM.bfrom_saltedAE_indCpa_le`: concrete `BF-ROM` `IND$-CPA` bound.
* `Cslib.Crypto.AIROM.airom_saltedAE_indCpa_le`: concrete `AI-ROM` `IND$-CPA` bound.
* `Cslib.Crypto.AIROM.bfrom_saltedAE_indCca_le`: concrete `BF-ROM` `IND-CCA` bound.
* `Cslib.Crypto.AIROM.airom_saltedAE_indCca_le`: concrete `AI-ROM` `IND-CCA` bound.
* `Cslib.Crypto.AIROM.negligible_airom_saltedAE_indCca`: asymptotic `AI-ROM` `IND-CCA` security.
* `Cslib.Crypto.AIROM.succProbability_unsaltedAE_intCtxt_ge`: unsalted `INT-CTXT` table break.
* `Cslib.Crypto.AIROM.advantage_unsaltedAE_indCca_ge`: unsalted `IND-CCA` table break.
* `Cslib.Crypto.AIROM.salted_vs_unsalted_ae_separation`: concrete separation witness on
  `K = N = BitString 3`, `n = 5`, `S = 1280`, `q = 2`, `T = 0` (`>= 1/2` unsalted vs `< 1/4`
  salted with `Salt = BitString 30` for both `INT-CTXT` and `IND-CCA`).
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

private local instance (priority := low) instFintypeArrow {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] : Fintype (α → β) :=
  @Pi.instFintype α (fun _ => β) _ _ (fun _ => inferInstance)

/-! ### Unsalted Fixed-Advice Separation Witness -/

private theorem unsaltedAE_card_le {N : Type} {n S : ℕ} [Fintype N]
    (hS : Fintype.card N * n * 2 ^ n ≤ S) :
    open scoped Classical in Fintype.card (N × BitString n → BitString n) ≤ 2 ^ S := by
  classical
  have heq : Fintype.card (N × BitString n → BitString n) = 2 ^ (Fintype.card N * n * 2 ^ n) := by
    rw [Fintype.card_fun, Fintype.card_prod, BitString.card, ← pow_mul]
    congr 1
    ring
  rw [heq]
  exact Nat.pow_le_pow_right two_pos hS

private noncomputable def unsaltedAEEmb {N : Type} {n S : ℕ} [Fintype N]
    (hS : Fintype.card N * n * 2 ^ n ≤ S) :
    (N × BitString n → BitString n) ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [BitString.card]
    exact unsaltedAE_card_le hS))

private noncomputable def unsaltedAETable {K N : Type} {n : ℕ}
    (H : SaltedAEDomain Unit K N n → BitString n) : N × BitString n → BitString n :=
  open scoped Classical in
  fun rc =>
    Function.extend (fun k : K => H ((), k, .inl rc.1))
      (fun k => H ((), k, .inr (rc.1, rc.2 + (fun _ : Fin n => true))))
      (fun _ => fun _ : Fin n => false) rc.2

/-- Zero-RO-query, two-query (`enc`, then `dec`) preprocessing adversary against the unsalted
(`Salt = Unit`) Encrypt-then-MAC scheme. -/
public noncomputable def unsaltedAETableAdversary {K N : Type} {n S : ℕ} [Fintype N]
    (hS : Fintype.card N * n * 2 ^ n ≤ S) :
    SaltedAEAdversary Unit K N Bool n S where
  preprocess H := unsaltedAEEmb hS (unsaltedAETable H)
  online σ c := match c.2 with
    | none => pure (.inl (.enc (fun _ : Fin n => false) false))
    | some (false, .inl ct) => pure (.inl (.dec ⟨ct.nonce, ct.body + (fun _ : Fin n => true),
        Function.invFun (unsaltedAEEmb hS) σ (ct.nonce, ct.body)⟩ true))
    | some (true, .inr res) => pure (.inr res.isSome)
    | _ => pure (.inr false)

/-- `unsaltedAETableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem unsaltedAETableAdversary_isQueryBounded {K N : Type} {n S : ℕ} [Fintype N]
    (hS : Fintype.card N * n * 2 ^ n ≤ S) :
    (unsaltedAETableAdversary (K := K) (N := N) (n := n) hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedAETableAdversary]
    cases c.2 with
    | none => exact OracleComp.IsCostBounded.pure _ 0
    | some p =>
      cases p with
      | mk b r =>
        cases b <;> cases r <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem unsaltedAE_avg_table_hit_ge {K N : Type} {n : ℕ}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype (SaltedAEDomain Unit K N n → BitString n)] :
    ((2 ^ n : ℝ) / (Fintype.card K : ℝ)) * (1 - (1 - 1 / (2 ^ n : ℝ)) ^ Fintype.card K) ≤
      ∑ H : SaltedAEDomain Unit K N n → BitString n,
        (uniformOracle (SaltedAEDomain Unit K N n) (BitString n) H).toReal *
          ((Fintype.card N : ℝ)⁻¹ * ∑ r : N, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
            if H ((), k, .inr (r, H ((), k, .inl r) + (fun _ : Fin n => true))) =
                unsaltedAETable H (r, H ((), k, .inl r)) then (1 : ℝ) else 0) := by
  classical
  have hexp (r : N) : ∑ H : SaltedAEDomain Unit K N n → BitString n,
      (uniformOracle (SaltedAEDomain Unit K N n) (BitString n) H).toReal *
        ((Finset.univ.image fun k : K => H ((), k, .inl r)).card : ℝ) =
      (2 ^ n : ℝ) * (1 - (1 - 1 / (2 ^ n : ℝ)) ^ Fintype.card K) := by
    let e : K ↪ SaltedAEDomain Unit K N n :=
      ⟨fun k => ((), k, .inl r), fun _ _ h => by simpa using h⟩
    have h := expected_image_card_uniformOracle (R := BitString n) e
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat] at h
    convert h
  have hswap : ∑ H : SaltedAEDomain Unit K N n → BitString n,
      (uniformOracle (SaltedAEDomain Unit K N n) (BitString n) H).toReal *
        ((Fintype.card N : ℝ)⁻¹ * ∑ r : N, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
          if H ((), k, .inr (r, H ((), k, .inl r) + (fun _ : Fin n => true))) =
              unsaltedAETable H (r, H ((), k, .inl r)) then (1 : ℝ) else 0) =
      (Fintype.card N : ℝ)⁻¹ * ∑ r : N, (Fintype.card K : ℝ)⁻¹ *
        ∑ H : SaltedAEDomain Unit K N n → BitString n,
          (uniformOracle (SaltedAEDomain Unit K N n) (BitString n) H).toReal * ∑ k : K,
            if H ((), k, .inr (r, H ((), k, .inl r) + (fun _ : Fin n => true))) =
                unsaltedAETable H (r, H ((), k, .inl r)) then (1 : ℝ) else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun H _ =>
      Finset.sum_congr rfl fun k _ => by ring
  have hlhs : ((2 ^ n : ℝ) / (Fintype.card K : ℝ)) *
      (1 - (1 - 1 / (2 ^ n : ℝ)) ^ Fintype.card K) =
      (Fintype.card N : ℝ)⁻¹ * ∑ r : N, (Fintype.card K : ℝ)⁻¹ *
        ∑ H : SaltedAEDomain Unit K N n → BitString n,
          (uniformOracle (SaltedAEDomain Unit K N n) (BitString n) H).toReal *
            ((Finset.univ.image fun k : K => H ((), k, .inl r)).card : ℝ) := by
    simp_rw [hexp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [(by exact_mod_cast Fintype.card_pos (α := N) : (0 : ℝ) < Fintype.card N).ne',
      (by exact_mod_cast Fintype.card_pos (α := K) : (0 : ℝ) < Fintype.card K).ne']
  rw [hlhs, hswap]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ =>
      mul_le_mul_of_nonneg_left
        (image_card_le_sum_extend (fun k : K => H ((), k, .inl r))
          (fun k c => H ((), k, .inr (r, c + (fun _ : Fin n => true))))
          (fun _ _ => false))
        ENNReal.toReal_nonneg) (by positivity))
    (by positivity)

private theorem body_add_ones_ne {n : ℕ} (hn : 0 < n) (c : BitString n) :
    c + (fun _ : Fin n => true) ≠ c := fun h => by simpa using congrFun h ⟨0, hn⟩

/-- **Unsalted AE Fixed-Advice Break (`INT-CTXT`).** -/
public theorem succProbability_unsaltedAE_intCtxt_ge {K N : Type} {n S : ℕ} (hn : 0 < n)
    [Fintype K] [Nonempty K] [Fintype N] [Nonempty N]
    (hS : Fintype.card N * n * 2 ^ n ≤ S) :
    ((2 ^ n : ℝ) / (Fintype.card K : ℝ)) * (1 - (1 - 1 / (2 ^ n : ℝ)) ^ Fintype.card K) ≤
      (Game.succProbability (saltedAEIntCtxtGame (Salt := Unit) 2
        (unsaltedAETableAdversary (K := K) (N := N) (n := n) hS)) : ℝ) := by
  classical
  let d : DecidableEq (SaltedAEDomain Unit K N n) := inferInstance
  let : Fintype (SaltedAEDomain Unit K N n → BitString n) := Pi.instFintype
  have hwin (H : SaltedAEDomain Unit K N n → BitString n) :
      Pr[(saltedAEIntCtxtExp 2 ((unsaltedAETableAdversary (K := K) (N := N) (n := n) hS).online
        ((unsaltedAETableAdversary (K := K) (N := N) (n := n) hS).preprocess H))).run
        fun x => pure (H x)] =
        (Fintype.card N : ℝ)⁻¹ * ∑ r : N, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
          if H ((), k, .inr (r, H ((), k, .inl r) + (fun _ : Fin n => true))) =
              unsaltedAETable H (r, H ((), k, .inl r)) then (1 : ℝ) else 0 := by
    have hrun (k : K) :
        Pr[(saltedAEIntCtxtLoop () k
          ((unsaltedAETableAdversary (K := K) (N := N) (n := n) hS).online
            ((unsaltedAETableAdversary (K := K) (N := N) (n := n) hS).preprocess H)) 2 [] none
          false).run fun x => pure (H x)] =
          (Fintype.card N : ℝ)⁻¹ * ∑ r : N,
            if H ((), k, .inr (r, H ((), k, .inl r) + (fun _ : Fin n => true))) =
                unsaltedAETable H (r, H ((), k, .inl r)) then (1 : ℝ) else 0 := by
      rw [saltedAEIntCtxtLoop]
      simp only [unsaltedAETableAdversary, run_bind, pure_bind, run_sample, run_query,
        ProbComp.probability_bind, ProbComp.eval_uniform,
        Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
      congr 1
      refine Finset.sum_congr rfl fun (r : N) _ => ?_
      rw [Function.leftInverse_invFun (unsaltedAEEmb hS).injective (unsaltedAETable H)]
      have h0 : (fun _ : Fin n => false) = (0 : BitString n) := rfl
      have h1ne0 : (fun _ : Fin n => true : BitString n) ≠ 0 := fun he =>
        body_add_ones_ne hn 0 (by simpa using he)
      rw [saltedAEIntCtxtLoop]
      by_cases h : H ((), k, .inr (r, H ((), k, .inl r) + (fun _ : Fin n => true))) =
          unsaltedAETable H (r, H ((), k, .inl r)) <;>
        simp [h, h0, h1ne0, saltedAEIntCtxtLoop]
    unfold saltedAEIntCtxtExp
    simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one,
      inv_one, one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hrun,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [Game.coe_succProbability, saltedAEIntCtxtGame, airomGame_congr_decEq _ d, airomGame,
    Probability.PMF.bind_apply_toReal]
  simp_rw [hwin]
  exact unsaltedAE_avg_table_hit_ge (K := K) (N := N) (n := n)

private theorem unsaltedAE_ccaReal_win {K N : Type} {n S : ℕ} (hn : 0 < n)
    [Fintype K] [Nonempty K] [Fintype N] [Nonempty N]
    (hS : Fintype.card N * n * 2 ^ n ≤ S) (H : SaltedAEDomain Unit K N n → BitString n) :
    Pr[(saltedAECcaRealExp 2 ((unsaltedAETableAdversary (K := K) (N := N) (n := n) hS).online
      ((unsaltedAETableAdversary (K := K) (N := N) (n := n) hS).preprocess H))).run
      fun x => pure (H x)] =
      (Fintype.card N : ℝ)⁻¹ * ∑ r : N, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        if H ((), k, .inr (r, H ((), k, .inl r) + (fun _ : Fin n => true))) =
            unsaltedAETable H (r, H ((), k, .inl r)) then (1 : ℝ) else 0 := by
  classical
  have hrun (k : K) :
      Pr[(saltedAECcaRealLoop () k
        ((unsaltedAETableAdversary (K := K) (N := N) (n := n) hS).online
          ((unsaltedAETableAdversary (K := K) (N := N) (n := n) hS).preprocess H)) 2 [] none).run
        fun x => pure (H x)] =
        (Fintype.card N : ℝ)⁻¹ * ∑ r : N,
          if H ((), k, .inr (r, H ((), k, .inl r) + (fun _ : Fin n => true))) =
              unsaltedAETable H (r, H ((), k, .inl r)) then (1 : ℝ) else 0 := by
    rw [saltedAECcaRealLoop]
    simp only [unsaltedAETableAdversary, run_bind, pure_bind, run_sample, run_query,
      ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun (r : N) _ => ?_
    rw [Function.leftInverse_invFun (unsaltedAEEmb hS).injective (unsaltedAETable H)]
    have h0 : (fun _ : Fin n => false) = (0 : BitString n) := rfl
    have h1ne0 : (fun _ : Fin n => true : BitString n) ≠ 0 := fun he =>
      body_add_ones_ne hn 0 (by simpa using he)
    rw [saltedAECcaRealLoop]
    by_cases h : H ((), k, .inr (r, H ((), k, .inl r) + (fun _ : Fin n => true))) =
        unsaltedAETable H (r, H ((), k, .inl r)) <;>
      simp [h, h0, h1ne0, saltedAECcaRealLoop]
  unfold saltedAECcaRealExp
  simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
    one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hrun, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **Unsalted AE Fixed-Advice Break (`IND-CCA`).** -/
public theorem advantage_unsaltedAE_indCca_ge {K N : Type} {n S : ℕ} (hn : 0 < n)
    [Fintype K] [Nonempty K] [Fintype N] [Nonempty N]
    (hS : Fintype.card N * n * 2 ^ n ≤ S) :
    ((2 ^ n : ℝ) / (Fintype.card K : ℝ)) * (1 - (1 - 1 / (2 ^ n : ℝ)) ^ Fintype.card K) ≤
      (Game.advantage
        (saltedAECcaRealGame (Salt := Unit) 2
          (unsaltedAETableAdversary (K := K) (N := N) (n := n) hS))
        (saltedAECcaIdealGame (Salt := Unit) 2
          (unsaltedAETableAdversary (K := K) (N := N) (n := n) hS)) : ℝ) := by
  classical
  let d : DecidableEq (SaltedAEDomain Unit K N n) := inferInstance
  let : Fintype (SaltedAEDomain Unit K N n → BitString n) := Pi.instFintype
  have hideal : (Game.succProbability (saltedAECcaIdealGame (Salt := Unit) 2
      (unsaltedAETableAdversary (K := K) (N := N) (n := n) hS)) : ℝ) = 0 := by
    rw [Game.coe_succProbability, saltedAECcaIdealGame, airomGame_congr_decEq _ d,
      airomGame, Probability.PMF.bind_apply_toReal]
    refine Finset.sum_eq_zero fun H _ => mul_eq_zero_of_right _ ?_
    unfold saltedAECcaIdealExp saltedAECcaIdealLoop unsaltedAETableAdversary
    simp [saltedAECcaIdealLoop, run_bind, run_sample]
  rw [Game.coe_advantage, hideal, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _),
    Game.coe_succProbability, saltedAECcaRealGame, airomGame_congr_decEq _ d, airomGame,
    Probability.PMF.bind_apply_toReal]
  simp_rw [unsaltedAE_ccaReal_win hn hS]
  exact unsaltedAE_avg_table_hit_ge (K := K) (N := N) (n := n)

/-- **Salted vs. Unsalted AE Separation Witness.** On `K = N = BitString 3`, `n = 5`, `S = 1280`,
`q = 2`, and `T = 0`: unsalted (`Salt = Unit`) Encrypt-then-MAC is broken with `INT-CTXT`
probability and `IND-CCA` advantage at least `1 / 2`, whereas every `(1280, 0)`-`AI-ROM` adversary
against the salted scheme with `Salt = BitString 30` achieves both strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_ae_separation :
    (∃ (hS : Fintype.card (BitString 3) * 5 * 2 ^ 5 ≤ 1280),
      (unsaltedAETableAdversary (K := BitString 3) (N := BitString 3) (n := 5) hS).IsQueryBounded
        0 ∧
      (1 / 2 : ℝ) ≤ (Game.succProbability (saltedAEIntCtxtGame (Salt := Unit) 2
        (unsaltedAETableAdversary (K := BitString 3) (N := BitString 3) (n := 5) hS)) : ℝ) ∧
      (1 / 2 : ℝ) ≤ (Game.advantage
        (saltedAECcaRealGame (Salt := Unit) 2
          (unsaltedAETableAdversary (K := BitString 3) (N := BitString 3) (n := 5) hS))
        (saltedAECcaIdealGame (Salt := Unit) 2
          (unsaltedAETableAdversary (K := BitString 3) (N := BitString 3) (n := 5) hS)) : ℝ)) ∧
    (∀ {State : Type}
      (A : SaltedAEAdversary (BitString 30) (BitString 3) (BitString 3) State 5 1280),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedAEIntCtxtGame 2 A) : ℝ) < 1 / 4 ∧
      (Game.advantage (saltedAECcaRealGame 2 A) (saltedAECcaIdealGame 2 A) : ℝ) < 1 / 4) := by
  have hSalt : Fintype.card (BitString 30) = 2 ^ 30 := by rw [BitString.card]
  have hK : Fintype.card (BitString 3) = 8 := by norm_num [BitString.card]
  have h2pow : (2 : ℝ) ^ (-(8 : ℝ)) = 1 / 256 := by norm_num [Real.rpow_neg zero_le_two]
  have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans_eq (by norm_num)
  have h2_20 : (2 : ℝ) ^ 20 = 1024 ^ 2 := by
    rw [show (20 : ℕ) = 10 * 2 by norm_num, pow_mul, show (2 : ℝ) ^ 10 = 1024 by norm_num]
  have h2_30 : (2 : ℝ) ^ 30 = 1024 ^ 3 := by
    rw [show (30 : ℕ) = 10 * 3 by norm_num, pow_mul, show (2 : ℝ) ^ 10 = 1024 by norm_num]
  constructor
  · have hS : Fintype.card (BitString 3) * 5 * 2 ^ 5 ≤ 1280 := by norm_num [hK]
    have hnum : (1 / 2 : ℝ) ≤ (2 ^ 5 / 8 : ℝ) * (1 - (1 - 1 / 2 ^ 5) ^ 8) := by norm_num
    exact ⟨hS, unsaltedAETableAdversary_isQueryBounded hS,
      hnum.trans (by
        simpa [hK] using succProbability_unsaltedAE_intCtxt_ge
          (K := BitString 3) (N := BitString 3) (n := 5) (by norm_num) hS),
      hnum.trans (by
        simpa [hK] using advantage_unsaltedAE_indCca_ge
          (K := BitString 3) (N := BitString 3) (n := 5) (by norm_num) hS)⟩
  · intro State A hA
    constructor
    · have hb := airom_saltedAE_intCtxt_le (q := 2) (T := 0) (P := 5152) (slack := 8)
        A hA (by norm_num)
      have hexp : Real.exp (Real.log 2 * ((1280 : ℝ) + 8) * ((2 * (0 + 2) : ℕ) : ℝ) / 5152) ≤ 2 :=
        (Real.exp_le_exp.mpr <| (show Real.log 2 * ((1280 : ℝ) + 8) *
            ((2 * (0 + 2) : ℕ) : ℝ) / 5152 = Real.log 2 by
          push_cast
          ring).le).trans_eq (Real.exp_log two_pos)
      rw [hSalt, hK, h2pow] at hb
      have hnum : 2 * (((5152 : ℕ) : ℝ) / (((2 ^ 30 : ℕ) : ℝ) * ((8 : ℕ) : ℝ)) +
          ((2 * 0 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) / (2 ^ 5 : ℝ)) + 1 / 256 <
          1 / 4 := by
        norm_num [Nat.cast_pow, h2_30]
      have hstep := mul_le_mul_of_nonneg_right hexp
        (by positivity : 0 ≤ ((5152 : ℕ) : ℝ) / (((2 ^ 30 : ℕ) : ℝ) * ((8 : ℕ) : ℝ)) +
          ((2 * 0 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) / (2 ^ 5 : ℝ))
      linarith
    · have hb := airom_saltedAE_indCca_le (q := 2) (T := 0) (P := 2 ^ 20) (slack := 8)
        A hA (by norm_num) (by norm_num)
      rw [hSalt, hK, h2pow] at hb
      have hterm : 2 * Real.log 2 * ((1280 : ℝ) + 8) * (((2 + 1) * (0 + 2) : ℕ) : ℝ) /
          ((2 ^ 20 : ℕ) : ℝ) ≤ 2 * 1 * (1280 + 8) * 6 / (2 ^ 20 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hlog2
          (by positivity : (0 : ℝ) ≤ 2 * ((1280 : ℝ) + 8) * 6 / (2 ^ 20 : ℝ))
        cast_linarith
      have hnum : ((2 ^ 20 : ℕ) : ℝ) / (((2 ^ 30 : ℕ) : ℝ) * ((8 : ℕ) : ℝ)) +
          (((2 + 1) * 0 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) / (2 ^ 5 : ℝ) +
          ((Nat.choose 2 2 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) +
          2 * 1 * (1280 + 8) * 6 / (2 ^ 20 : ℝ) + 1 / 256 < 1 / 4 := by
        norm_num [Nat.cast_pow, h2_20, h2_30]
      linarith

/-! ### Non-vacuity witnesses -/

private example :
    letI : DecidableEq (BitString 10) := inferInstance
    letI : DecidableEq (BitString 4) := inferInstance
    (Game.succProbability (bfromGame
      ({ fixed := ∅, card_le := Nat.zero_le 2,
         vals := fun _ => (fun _ : Fin 6 => false : BitString 6) } :
        BitFixingOracle (SaltedAEDomain (BitString 10) (BitString 4) (BitString 4) 6)
          (BitString 6) 2)
      (saltedAEIntCtxtExp (State := Unit) 2) fun _ => pure (.inr false)) : ℝ) ≤ 1 / 16 := by
  have h10 : Fintype.card (BitString 10) = 1024 := by
    rw [BitString.card]
    norm_num
  have h4 : Fintype.card (BitString 4) = 16 := by
    rw [BitString.card]
    norm_num
  let O : BitFixingOracle (SaltedAEDomain (BitString 10) (BitString 4) (BitString 4) 6)
      (BitString 6) 2 :=
    { fixed := ∅, card_le := Nat.zero_le 2,
      vals := fun _ => (fun _ : Fin 6 => false : BitString 6) }
  have hb := bfrom_saltedAE_intCtxt_le (Salt := BitString 10) (K := BitString 4)
    (N := BitString 4) (State := Unit) (n := 6) (P := 2) (q := 2) (T := 0)
    O (fun _ => pure (.inr false)) (fun _ => .pure _ 0)
  rw [h10, h4] at hb
  refine hb.trans ?_
  norm_num

private example :
    letI : DecidableEq (BitString 10) := inferInstance
    letI : DecidableEq (BitString 4) := inferInstance
    (Game.advantage
      (bfromGame
        ({ fixed := ∅, card_le := Nat.zero_le 2,
           vals := fun _ => (fun _ : Fin 6 => false : BitString 6) } :
          BitFixingOracle (SaltedAEDomain (BitString 10) (BitString 4) (BitString 4) 6)
            (BitString 6) 2)
        (saltedAECcaRealExp (State := Unit) 2) fun _ => pure (.inr true))
      (bfromGame
        ({ fixed := ∅, card_le := Nat.zero_le 2,
           vals := fun _ => (fun _ : Fin 6 => false : BitString 6) } :
          BitFixingOracle (SaltedAEDomain (BitString 10) (BitString 4) (BitString 4) 6)
            (BitString 6) 2)
        (saltedAECcaIdealExp (State := Unit) 2) fun _ => pure (.inr true)) : ℝ) ≤ 1 / 8 := by
  have h10 : Fintype.card (BitString 10) = 1024 := by
    rw [BitString.card]
    norm_num
  have h4 : Fintype.card (BitString 4) = 16 := by
    rw [BitString.card]
    norm_num
  let O : BitFixingOracle (SaltedAEDomain (BitString 10) (BitString 4) (BitString 4) 6)
      (BitString 6) 2 :=
    { fixed := ∅, card_le := Nat.zero_le 2,
      vals := fun _ => (fun _ : Fin 6 => false : BitString 6) }
  have hb := bfrom_saltedAE_indCca_le (Salt := BitString 10) (K := BitString 4)
    (N := BitString 4) (State := Unit) (n := 6) (P := 2) (q := 2) (T := 0)
    O (fun _ => pure (.inr true)) (fun _ => .pure _ 0)
  rw [h10, h4] at hb
  refine hb.trans ?_
  norm_num

end Cslib.Crypto.AIROM
