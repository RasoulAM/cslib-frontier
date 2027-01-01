/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKEM.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedKEM.CPA
public import CslibFrontier.Crypto.Models.AIROM.SaltedKEM.CCA
public import CslibFrontier.Crypto.Models.AIROM.SaltedKEM.AIROM
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith

/-!
# Salted Random-Oracle KEM IND-CPA and Explicit-Rejection IND-CCA in `BF-ROM` and `AI-ROM`

This umbrella module re-exports the plain (IND-CPA / IND$-CPA) and key-confirmed explicit-
rejection (IND-CCA / IND$-CCA) salted random-oracle KEM schemes and their `BF-ROM`, pure-ROM,
`AI-ROM`, and asymptotic security reduction lifts from
`CslibFrontier.Crypto.Models.AIROM.SaltedKEM.{Defs,CPA,CCA,AIROM}`. The conditional `AI-ROM` and
asymptotic bounds are reduction steps conditioned on the proof-built OWF extraction experiments
(`AIROMAdversary` is computationally unbounded; standalone computational OWF security in `AI-ROM`
remains open).

It also provides:
* Zero-RO-query preprocessing table attacks against the unsalted (`Salt = Unit`) CPA and CCA KEMs
  whenever `|PK| * |X| <= S` (exact distinguishing advantage `1 / 2` in IND-CPA, IND$-CPA,
  IND-CCA, and IND$-CCA).
* A concrete salted-versus-unsalted separation witness (`= 1 / 2` unsalted vs. `< 1 / 4` salted
  in both IND-CPA and `q = 1` IND-CCA at `S = 8, T = 0`).
* Closed non-vacuity checks at `T = 0` and `T = 1` (both concrete `< 1` and asymptotic
  `Negligible`) and concrete decapsulation correctness examples.

## Main definitions

* `Cslib.Crypto.AIROM.unsaltedKEMCPATableAdversary`,
  `Cslib.Crypto.AIROM.unsaltedKEMCCATableAdversary`: zero-RO-query preprocessing adversaries
  storing the one-bit session-key table `(pk, c) |-> H ((), Sum.inl (pk, (f pk).symm c)) 0` in
  `S >= |PK| * |X|` bits.

## Main results

* `Cslib.Crypto.AIROM.isQueryBounded_unsaltedKEMCPATableAdversary`,
  `Cslib.Crypto.AIROM.isQueryBounded_unsaltedKEMCCATableAdversary`: both adversaries make zero
  online random-oracle queries.
* `Cslib.Crypto.AIROM.advantage_unsaltedKEMCPATableAdversary_realIdeal_eq`,
  `Cslib.Crypto.AIROM.advantage_unsaltedKEMCPATableAdversary_realUniform_eq`,
  `Cslib.Crypto.AIROM.advantage_unsaltedKEMCCATableAdversary_realIdeal_eq`,
  `Cslib.Crypto.AIROM.advantage_unsaltedKEMCCATableAdversary_realUniform_eq`: exact advantage
  `1 / 2` on `Salt = Unit`.
* `Cslib.Crypto.AIROM.salted_vs_unsalted_kem_separation`: concrete separation on `PK = Bool`,
  `X = BitString 2`, `kLen = 8`, `S = 8`, `T = 0`, `q = 1` (`1 / 2` unsalted vs. `< 1 / 4` for
  `Salt = BitString 20` in both IND-CPA and IND-CCA).
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal NNReal Probability

/-! ### Unsalted Zero-RO-Query Preprocessing Attacks -/

section UnsaltedAttack

variable {PK X : Type} {kLen S : ℕ}

private noncomputable def unsaltedKEMEmb [Fintype PK] [Fintype X]
    (hS : Fintype.card PK * Fintype.card X ≤ S) : (PK × X → Bool) ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    classical
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, BitString.card]
    exact Nat.pow_le_pow_right two_pos hS))

private def unsaltedKEMTable (f : PK → X ≃ X)
    (H : SaltedKEMDomain Unit PK X → BitString (kLen + 1)) : PK × X → Bool :=
  fun (pk, c) => H ((), Sum.inl (pk, (f pk).symm c)) 0

/-- Zero-RO-query preprocessing adversary against the unsalted (`Salt = Unit`) plain KEM using
`S >= |PK| * |X|` advice bits. -/
public noncomputable def unsaltedKEMCPATableAdversary [Fintype PK] [Fintype X]
    (f : PK → X ≃ X) (hS : Fintype.card PK * Fintype.card X ≤ S) :
    SaltedKEMCPAAdversary Unit PK X (kLen + 1) S where
  preprocess H := unsaltedKEMEmb hS (unsaltedKEMTable f H)
  online σ c := pure (c.key 0 == Function.invFun (unsaltedKEMEmb hS) σ (c.pk, c.ct))

/-- `unsaltedKEMCPATableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedKEMCPATableAdversary [Fintype PK] [Fintype X]
    (f : PK → X ≃ X) (hS : Fintype.card PK * Fintype.card X ≤ S) :
    (unsaltedKEMCPATableAdversary (kLen := kLen) f hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => OracleComp.IsCostBounded.pure _ 0

/-- Zero-RO-query preprocessing adversary against the unsalted (`Salt = Unit`) explicit-rejection
CCA KEM using `S >= |PK| * |X|` advice bits. -/
public noncomputable def unsaltedKEMCCATableAdversary {State : Type} [Fintype PK] [Fintype X]
    (f : PK → X ≃ X) (hS : Fintype.card PK * Fintype.card X ≤ S) :
    SaltedKEMCCAAdversary Unit PK X State (kLen + 1) S where
  preprocess H := unsaltedKEMEmb hS (unsaltedKEMTable f H)
  online σ c := pure (.inr (c.key 0 == Function.invFun (unsaltedKEMEmb hS) σ (c.pk, c.ct.head)))

/-- `unsaltedKEMCCATableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedKEMCCATableAdversary {State : Type}
    [Fintype PK] [Fintype X] (f : PK → X ≃ X) (hS : Fintype.card PK * Fintype.card X ≤ S) :
    (unsaltedKEMCCATableAdversary (State := State) (kLen := kLen) f hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => OracleComp.IsCostBounded.pure _ 0

private theorem succProb_unsalted_cpa_real
    [Fintype PK] [DecidableEq PK] [Fintype X] [Nonempty X] [DecidableEq X]
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (hS : Fintype.card PK * Fintype.card X ≤ S) :
    (Game.succProbability (saltedKEMCPARealGame pkGen f
      (unsaltedKEMCPATableAdversary (kLen := kLen) f hS)) : ℝ) = 1 := by
  have hgame : saltedKEMCPARealGame pkGen f
      (unsaltedKEMCPATableAdversary (kLen := kLen) f hS) = PMF.pure true := by
    simp only [saltedKEMCPARealGame, airomGame, saltedKEMCPARealExperiment,
      unsaltedKEMCPATableAdversary, run_bind, run_sample, run_query, run_pure, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    have hpt (H : SaltedKEMDomain Unit PK X → BitString (kLen + 1)) (pk : PK) (x : X) :
        (H ((), Sum.inl (pk, x)) 0 == Function.invFun (unsaltedKEMEmb hS)
          (unsaltedKEMEmb hS (unsaltedKEMTable f H)) (pk, f pk x)) = true := by
      rw [Function.leftInverse_invFun (unsaltedKEMEmb hS).injective]
      simp [unsaltedKEMTable]
    simp_rw [hpt, PMF.bind_const]
  simp [hgame, Game.coe_succProbability]

private theorem succProb_unsalted_cpa_ideal
    [Fintype PK] [DecidableEq PK] [Fintype X] [Nonempty X] [DecidableEq X]
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (hS : Fintype.card PK * Fintype.card X ≤ S) :
    (Game.succProbability (saltedKEMCPAIdealGame pkGen f
      (unsaltedKEMCPATableAdversary (kLen := kLen) f hS)) : ℝ) = 1 / 2 := by
  rw [Game.coe_succProbability, saltedKEMCPAIdealGame, airomGame, PMF.bind_apply]
  have hrun (H : SaltedKEMDomain Unit PK X → BitString (kLen + 1)) :
      ProbComp.eval ((saltedKEMCPAIdealExperiment pkGen f
        ((unsaltedKEMCPATableAdversary (kLen := kLen) f hS).online
          ((unsaltedKEMCPATableAdversary (kLen := kLen) f hS).preprocess H))).run
        fun q => pure (H q)) true = 2⁻¹ := by
    simp only [saltedKEMCPAIdealExperiment, unsaltedKEMCPATableAdversary, run_bind, run_sample,
      run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_apply]
    simp_rw [show ∀ (pk : PK) (x : X), (∑' u : BitString (kLen + 1),
        PMF.uniformOfFintype (BitString (kLen + 1)) u *
          PMF.pure (u 0 == Function.invFun (unsaltedKEMEmb hS)
            (unsaltedKEMEmb hS (unsaltedKEMTable f H)) (pk, f pk x)) true) = 2⁻¹ from
      fun _ _ => by
        rw [← PMF.bind_apply]
        exact pmf_uniform_first_bit_beq (mLen := kLen) _, ENNReal.tsum_mul_right, PMF.tsum_coe,
          one_mul]
  simp_rw [hrun, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  norm_num

/-- **Unsalted IND-CPA Constant-Advantage Break.** Exact advantage `1 / 2` with `S >= |PK| * |X|`
advice bits and zero online RO queries. -/
public theorem advantage_unsaltedKEMCPATableAdversary_realIdeal_eq
    [Fintype PK] [DecidableEq PK] [Fintype X] [Nonempty X] [DecidableEq X]
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (hS : Fintype.card PK * Fintype.card X ≤ S) :
    (Game.advantage
      (saltedKEMCPARealGame pkGen f (unsaltedKEMCPATableAdversary (kLen := kLen) f hS))
      (saltedKEMCPAIdealGame pkGen f (unsaltedKEMCPATableAdversary (kLen := kLen) f hS)) : ℝ) =
      1 / 2 := by
  rw [Game.coe_advantage, succProb_unsalted_cpa_real, succProb_unsalted_cpa_ideal]
  norm_num

/-- **Unsalted IND$-CPA Constant-Advantage Break.** Exact advantage `1 / 2` against uniform
`(ct, K)`. -/
public theorem advantage_unsaltedKEMCPATableAdversary_realUniform_eq
    [Fintype PK] [DecidableEq PK] [Fintype X] [Nonempty X] [DecidableEq X]
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (hS : Fintype.card PK * Fintype.card X ≤ S) :
    (Game.advantage
      (saltedKEMCPARealGame pkGen f (unsaltedKEMCPATableAdversary (kLen := kLen) f hS))
      (saltedKEMCPAUniformGame pkGen (unsaltedKEMCPATableAdversary (kLen := kLen) f hS)) : ℝ) =
      1 / 2 := by
  rw [← saltedKEMCPAIdealGame_eq_uniformGame pkGen f]
  exact advantage_unsaltedKEMCPATableAdversary_realIdeal_eq pkGen f hS

private theorem ccaRealLoop_unsaltedTable {State : Type} [Fintype PK] [Fintype X] [DecidableEq X]
    (f : PK → X ≃ X) (hS : Fintype.card PK * Fintype.card X ≤ S)
    (H : SaltedKEMDomain Unit PK X → BitString (kLen + 1)) (a : Unit) (pk : PK)
    (ctStar : SaltedKEMCCACiphertext X (kLen + 1)) (kStar : BitString (kLen + 1)) (q : ℕ) :
    (saltedKEMCCARealLoop f a pk ctStar kStar
      ((unsaltedKEMCCATableAdversary (State := State) (kLen := kLen) f hS).online
        ((unsaltedKEMCCATableAdversary (State := State) (kLen := kLen) f hS).preprocess H))
      q none).run (fun q' => pure (H q')) =
      pure (kStar 0 == Function.invFun (unsaltedKEMEmb hS)
        (unsaltedKEMEmb hS (unsaltedKEMTable f H)) (pk, ctStar.head)) := by
  cases q <;> simp [saltedKEMCCARealLoop, unsaltedKEMCCATableAdversary, run_pure]

private theorem succProb_unsalted_cca_real {State : Type}
    [Fintype PK] [DecidableEq PK] [Fintype X] [Nonempty X] [DecidableEq X]
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (q : ℕ)
    (hS : Fintype.card PK * Fintype.card X ≤ S) :
    (Game.succProbability (saltedKEMCCARealGame pkGen f q
      (unsaltedKEMCCATableAdversary (State := State) (kLen := kLen) f hS)) : ℝ) = 1 := by
  have hgame : saltedKEMCCARealGame pkGen f q
      (unsaltedKEMCCATableAdversary (State := State) (kLen := kLen) f hS) = PMF.pure true := by
    simp only [saltedKEMCCARealGame, airomGame, saltedKEMCCARealExperiment, run_bind, run_sample,
      run_query, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform]
    have hpt (H : SaltedKEMDomain Unit PK X → BitString (kLen + 1)) (pk : PK) (x : X) :
        ProbComp.eval ((saltedKEMCCARealLoop f () pk ⟨f pk x, H ((), Sum.inr (pk, x))⟩
          (H ((), Sum.inl (pk, x)))
          ((unsaltedKEMCCATableAdversary (State := State) (kLen := kLen) f hS).online
            ((unsaltedKEMCCATableAdversary (State := State) (kLen := kLen) f hS).preprocess H))
          q none).run fun q' => pure (H q')) = PMF.pure true := by
      rw [ccaRealLoop_unsaltedTable, ProbComp.eval_pure,
        Function.leftInverse_invFun (unsaltedKEMEmb hS).injective]
      simp [unsaltedKEMTable]
    simp_rw [hpt, PMF.bind_const]
  simp [hgame, Game.coe_succProbability]

private theorem succProb_unsalted_cca_ideal {State : Type}
    [Fintype PK] [DecidableEq PK] [Fintype X] [Nonempty X] [DecidableEq X]
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (q : ℕ)
    (hS : Fintype.card PK * Fintype.card X ≤ S) :
    (Game.succProbability (saltedKEMCCAIdealGame pkGen f q
      (unsaltedKEMCCATableAdversary (State := State) (kLen := kLen) f hS)) : ℝ) = 1 / 2 := by
  rw [Game.coe_succProbability, saltedKEMCCAIdealGame, airomGame, PMF.bind_apply]
  have hrun (H : SaltedKEMDomain Unit PK X → BitString (kLen + 1)) :
      ProbComp.eval ((saltedKEMCCAIdealExperiment pkGen f q
        ((unsaltedKEMCCATableAdversary (State := State) (kLen := kLen) f hS).online
          ((unsaltedKEMCCATableAdversary (State := State) (kLen := kLen) f hS).preprocess H))).run
        fun q' => pure (H q')) true = 2⁻¹ := by
    simp only [saltedKEMCCAIdealExperiment, run_bind, run_sample, run_query, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_uniform, ccaRealLoop_unsaltedTable, ProbComp.eval_pure,
      PMF.bind_apply]
    simp_rw [show ∀ (pk : PK) (x : X), (∑' u : BitString (kLen + 1),
        PMF.uniformOfFintype (BitString (kLen + 1)) u *
          PMF.pure (u 0 == Function.invFun (unsaltedKEMEmb hS)
            (unsaltedKEMEmb hS (unsaltedKEMTable f H)) (pk, f pk x)) true) = 2⁻¹ from
      fun _ _ => by
        rw [← PMF.bind_apply]
        exact pmf_uniform_first_bit_beq (mLen := kLen) _, ENNReal.tsum_mul_right, PMF.tsum_coe,
          one_mul]
  simp_rw [hrun, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  norm_num

private theorem succProb_unsalted_cca_uniform {State : Type}
    [Fintype PK] [DecidableEq PK] [Fintype X] [Nonempty X] [DecidableEq X]
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (q : ℕ)
    (hS : Fintype.card PK * Fintype.card X ≤ S) :
    (Game.succProbability (saltedKEMCCAUniformGame pkGen f q
      (unsaltedKEMCCATableAdversary (State := State) (kLen := kLen) f hS)) : ℝ) = 1 / 2 := by
  rw [Game.coe_succProbability, saltedKEMCCAUniformGame, airomGame, PMF.bind_apply]
  have hrun (H : SaltedKEMDomain Unit PK X → BitString (kLen + 1)) :
      ProbComp.eval ((saltedKEMCCAUniformExperiment pkGen f q
        ((unsaltedKEMCCATableAdversary (State := State) (kLen := kLen) f hS).online
          ((unsaltedKEMCCATableAdversary (State := State) (kLen := kLen) f hS).preprocess H))).run
        fun q' => pure (H q')) true = 2⁻¹ := by
    simp only [saltedKEMCCAUniformExperiment, run_bind, run_sample, ProbComp.eval_bind,
      ProbComp.eval_uniform, ccaRealLoop_unsaltedTable, ProbComp.eval_pure, PMF.bind_apply]
    simp_rw [show ∀ (pk : PK) (y : X), (∑' u : BitString (kLen + 1),
        PMF.uniformOfFintype (BitString (kLen + 1)) u *
          PMF.pure (u 0 == Function.invFun (unsaltedKEMEmb hS)
            (unsaltedKEMEmb hS (unsaltedKEMTable f H)) (pk, y)) true) = 2⁻¹ from
      fun _ _ => by
        rw [← PMF.bind_apply]
        exact pmf_uniform_first_bit_beq (mLen := kLen) _, ENNReal.tsum_mul_right, PMF.tsum_coe,
          one_mul]
  simp_rw [hrun, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  norm_num

/-- **Unsalted IND-CCA Constant-Advantage Break.** Exact advantage `1 / 2` for every `q : Nat` with
`S >= |PK| * |X|` advice bits and zero online RO queries. -/
public theorem advantage_unsaltedKEMCCATableAdversary_realIdeal_eq {State : Type}
    [Fintype PK] [DecidableEq PK] [Fintype X] [Nonempty X] [DecidableEq X]
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (q : ℕ)
    (hS : Fintype.card PK * Fintype.card X ≤ S) :
    (Game.advantage
      (saltedKEMCCARealGame pkGen f q
        (unsaltedKEMCCATableAdversary (State := State) (kLen := kLen) f hS))
      (saltedKEMCCAIdealGame pkGen f q
        (unsaltedKEMCCATableAdversary (State := State) (kLen := kLen) f hS)) : ℝ) = 1 / 2 := by
  rw [Game.coe_advantage, succProb_unsalted_cca_real, succProb_unsalted_cca_ideal]
  norm_num

/-- **Unsalted IND$-CCA Constant-Advantage Break.** Exact advantage `1 / 2` against uniform
`(ct, K)` for every `q : Nat`. -/
public theorem advantage_unsaltedKEMCCATableAdversary_realUniform_eq {State : Type}
    [Fintype PK] [DecidableEq PK] [Fintype X] [Nonempty X] [DecidableEq X]
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (q : ℕ)
    (hS : Fintype.card PK * Fintype.card X ≤ S) :
    (Game.advantage
      (saltedKEMCCARealGame pkGen f q
        (unsaltedKEMCCATableAdversary (State := State) (kLen := kLen) f hS))
      (saltedKEMCCAUniformGame pkGen f q
        (unsaltedKEMCCATableAdversary (State := State) (kLen := kLen) f hS)) : ℝ) = 1 / 2 := by
  rw [Game.coe_advantage, succProb_unsalted_cca_real, succProb_unsalted_cca_uniform]
  norm_num

end UnsaltedAttack

/-! ### Concrete Salted-vs-Unsalted Separation and Non-Vacuity Witnesses -/

private theorem sep_cpa_arith {adv : ℝ}
    (h : adv ≤ (4096 : ℝ) / ((Fintype.card (BitString 20) : ℝ) * (Fintype.card (BitString 2) : ℝ)) +
      0 + 2 * Real.log 2 * ((8 : ℝ) + 4) * ((0 + 1 : ℕ) : ℝ) / (4096 : ℝ) +
      (2 : ℝ) ^ (-(4 : ℝ))) : adv < 1 / 4 := by
  have hSalt : Fintype.card (BitString 20) = 2 ^ 20 := BitString.card
  have hX : Fintype.card (BitString 2) = 4 := by norm_num [BitString.card]
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by norm_num [Real.rpow_neg zero_le_two]
  rw [hSalt, hX, h2pow] at h
  linarith

private theorem sep_cca_arith {adv : ℝ}
    (h : adv ≤ (4096 : ℝ) / (Fintype.card (BitString 20) : ℝ) + 2 * (1 : ℝ) / (2 : ℝ) ^ 8 +
      2 * 0 + 2 * Real.log 2 * ((8 : ℝ) + 4) * (((1 + 1) * (0 + 2) : ℕ) : ℝ) / (4096 : ℝ) +
      (2 : ℝ) ^ (-(4 : ℝ))) : adv < 1 / 4 := by
  have hSalt : Fintype.card (BitString 20) = 2 ^ 20 := BitString.card
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by norm_num [Real.rpow_neg zero_le_two]
  rw [hSalt, h2pow] at h
  linarith

/-- **Salted vs. Unsalted KEM Separation Witness.** On `PK = Bool`, `X = BitString 2`, keyed flip
bijection, `kLen = 8`, `S = 8`, `T = 0`, and `q = 1`: the unsalted (`Salt = Unit`) KEMs break with
exact advantage `1 / 2` in both IND-CPA and IND-CCA, whereas every `(8, 0)`-`AI-ROM` adversary
against `Salt = BitString 20` achieves advantage strictly below `1 / 4` in both IND-CPA and
`q = 1` explicit-rejection IND-CCA. -/
public theorem salted_vs_unsalted_kem_separation :
    let f : Bool → BitString 2 ≃ BitString 2 := fun pk =>
      if pk then
        { toFun := fun x => x + fun _ => true
          invFun := fun x => x + fun _ => true
          left_inv := fun x => BitString.add_cancel_right x _
          right_inv := fun x => BitString.add_cancel_right x _ }
      else Equiv.refl _
    (∃ (hS : Fintype.card Bool * Fintype.card (BitString 2) ≤ 8),
      (unsaltedKEMCPATableAdversary (kLen := 7) f hS).IsQueryBounded 0 ∧
      (unsaltedKEMCCATableAdversary (State := Unit) (kLen := 7) f hS).IsQueryBounded 0 ∧
      (Game.advantage
        (saltedKEMCPARealGame ($ᵗ Bool) f (unsaltedKEMCPATableAdversary (kLen := 7) f hS))
        (saltedKEMCPAIdealGame ($ᵗ Bool) f (unsaltedKEMCPATableAdversary (kLen := 7) f hS)) : ℝ) =
        1 / 2 ∧
      (Game.advantage
        (saltedKEMCCARealGame ($ᵗ Bool) f 1
          (unsaltedKEMCCATableAdversary (State := Unit) (kLen := 7) f hS))
        (saltedKEMCCAIdealGame ($ᵗ Bool) f 1
          (unsaltedKEMCCATableAdversary (State := Unit) (kLen := 7) f hS)) : ℝ) = 1 / 2) ∧
    (∀ (A : SaltedKEMCPAAdversary (BitString 20) Bool (BitString 2) 8 8),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedKEMCPARealGame ($ᵗ Bool) f A)
        (saltedKEMCPAIdealGame ($ᵗ Bool) f A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type} (A : SaltedKEMCCAAdversary (BitString 20) Bool (BitString 2) State 8 8),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedKEMCCARealGame ($ᵗ Bool) f 1 A)
        (saltedKEMCCAIdealGame ($ᵗ Bool) f 1 A) : ℝ) < 1 / 4) := by
  intro f
  have hS : Fintype.card Bool * Fintype.card (BitString 2) ≤ 8 := by norm_num [BitString.card]
  refine ⟨⟨hS, isQueryBounded_unsaltedKEMCPATableAdversary f hS,
    isQueryBounded_unsaltedKEMCCATableAdversary f hS,
    advantage_unsaltedKEMCPATableAdversary_realIdeal_eq ($ᵗ Bool) f hS,
    advantage_unsaltedKEMCCATableAdversary_realIdeal_eq ($ᵗ Bool) f 1 hS⟩,
    fun A hA => sep_cpa_arith <| by
      simpa only [Nat.cast_ofNat] using airom_saltedKEMCPARealIdeal_le_of_owf_le (P := 4096)
        (ε := 0) ($ᵗ Bool) f A hA (by norm_num) (slack := 4) (by norm_num) fun O σ => by
          rw [succProbability_saltedKEMCPAOWF_eq_zero_of_zero_queries O ($ᵗ Bool) _
            (hA.online_bounded σ)]
          simp,
    fun A hA => sep_cca_arith <| by
      simpa only [Nat.cast_ofNat, Nat.cast_one] using
        airom_saltedKEMCCARealIdeal_le_of_owf_le (q := 1) (P := 4096) (ε := 0) ($ᵗ Bool) f A hA
          (by norm_num) (slack := 4) (by norm_num) fun O σ => by
            rw [succProbability_saltedKEMCCAOWF_eq_zero_of_zero_queries O ($ᵗ Bool) _
              (hA.online_bounded σ)]
            simp⟩

/-! ### Closed Non-Vacuity Witnesses (`T = 0`, `T = 1`, Concrete and Asymptotic) -/

/-- Non-vacuity check: `T = 0, P = 0` boundary for IND-CPA and `q = 1` explicit-rejection IND-CCA
(strictly `< 1`). -/
private example :
    let O : BitFixingOracle (SaltedKEMDomain Unit Unit (BitString 4)) (BitString 8) 0 :=
      { fixed := ∅, card_le := le_rfl, vals := fun _ _ => false }
    let B₁ : SaltedKEMCPAOnline Unit Unit (BitString 4) 8 := fun _ => pure false
    let B₂ : SaltedKEMCCAOnline Unit Unit (BitString 4) Unit 8 := fun _ => pure (.inr false)
    (Game.advantage (bfromGame O (saltedKEMCPARealExperiment (pure ()) fun _ => Equiv.refl _) B₁)
      (bfromGame O (saltedKEMCPAIdealExperiment (pure ()) fun _ => Equiv.refl _) B₁) : ℝ) ≤ 0 ∧
    (Game.advantage
      (bfromGame O (saltedKEMCCARealExperiment (pure ()) (fun _ => Equiv.refl _) 1) B₂)
      (bfromGame O (saltedKEMCCAIdealExperiment (pure ()) (fun _ => Equiv.refl _) 1) B₂) : ℝ) <
      1 / 64 := by
  intro O B₁ B₂
  refine ⟨?_, ?_⟩
  · refine (bfrom_saltedKEMCPARealIdeal_le_owf O (pure ()) (fun _ => Equiv.refl _) B₁).trans_eq ?_
    rw [succProbability_saltedKEMCPAOWF_eq_zero_of_zero_queries O (pure ()) _ fun _ => .pure _ 0]
    simp
  · have h := bfrom_saltedKEMCCARealIdeal_le_owf O (pure ()) (fun _ => Equiv.refl _) B₂ (q := 1)
    rw [succProbability_saltedKEMCCAOWF_eq_zero_of_zero_queries O (pure ()) _
      fun _ => .pure _ 0] at h
    rw [Nat.cast_zero, zero_div, zero_add, Nat.cast_one, NNReal.coe_zero, mul_zero, add_zero] at h
    have hnum : 2 * (1 : ℝ) / (2 : ℝ) ^ (8 : ℕ) < 1 / 64 := by norm_num
    linarith

private theorem succProb_constQuery_cpa_owf_le {Salt X : Type} {kLen P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype X] [Nonempty X] [DecidableEq X]
    (O : BitFixingOracle (SaltedKEMDomain Salt Unit X) (BitString kLen) P) (x₀ : X) :
    let B : SaltedKEMCPAOnline Salt Unit X kLen := fun c =>
      ProbOracleComp.query (c.salt, Sum.inl (c.pk, x₀)) >>= fun _ => pure false
    (Game.succProbability (bfromGame O (saltedKEMCPAOWFExperiment (pure ()) fun _ x => x) B) : ℝ) ≤
      1 / (Fintype.card X : ℝ) := by
  intro B
  have hsim (H : SaltedKEMDomain Salt Unit X → BitString kLen) (a : Salt) (x : X)
      (u : BitString kLen) :
      ((simulateState logHandler (B ⟨a, (), x, u⟩)).run []).run (fun q => pure (H q)) =
        pure (false, [((a, Sum.inl ((), x₀)), H (a, Sum.inl ((), x₀)))]) := by
    rw [show B ⟨a, (), x, u⟩ =
      ProbOracleComp.query (a, Sum.inl ((), x₀)) >>= fun _ => pure false from rfl,
      simulateState_bind, simulateState_query, StateT.run_bind,
      show (logHandler (a, Sum.inl ((), x₀))).run [] =
        ProbOracleComp.query (a, Sum.inl ((), x₀)) >>= fun r =>
          pure (r, [((a, Sum.inl ((), x₀)), r)]) from rfl]
    simp [simulateState_pure, StateT.run_pure, run_query]
  have hval : bfromGame O (saltedKEMCPAOWFExperiment (pure ()) fun _ x => x) B true =
      (Fintype.card X : ℝ≥0∞)⁻¹ := by
    simp only [bfromGame, evalAgainstOracle, saltedKEMCPAOWFExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, hsim, PMF.pure_bind,
      PMF.bind_apply]
    have hpt (H : SaltedKEMDomain Salt Unit X → BitString kLen) (x : X) (a : Salt) :
        (∑' u : BitString kLen, PMF.uniformOfFintype (BitString kLen) u *
          ProbComp.eval ((match saltedKEMFindKeyPreimage (fun _ y => y) a () x
              [((a, Sum.inl ((), x₀)), H (a, Sum.inl ((), x₀)))] with
            | some x' => (pure (decide (x' = x)) :
                ProbOracleComp (fun _ : SaltedKEMDomain Salt Unit X => BitString kLen) Bool)
            | none => pure false).run fun q => pure (H q)) true) =
          if x = x₀ then 1 else 0 := by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      by_cases h : x = x₀
      · simp [h, saltedKEMFindKeyPreimage, run_pure, ProbComp.eval_pure]
      · simp [h, Ne.symm h, saltedKEMFindKeyPreimage, run_pure, ProbComp.eval_pure]
    calc _ = ∑' H, O.toPMF H * ∑' x : X, PMF.uniformOfFintype X x *
            ∑' a : Salt, PMF.uniformOfFintype Salt a * (if x = x₀ then (1 : ℝ≥0∞) else 0) :=
          tsum_congr fun H => congrArg _ (tsum_congr fun x => congrArg _
            (tsum_congr fun a => congrArg _ (hpt H x a)))
      _ = (Fintype.card X : ℝ≥0∞)⁻¹ := by
          simp_rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, tsum_fintype,
            PMF.uniformOfFintype_apply]
          rw [Finset.sum_eq_single x₀ (fun _ _ hne => by simp [hne]) (by simp)]
          simp
  rw [Game.coe_succProbability, hval, one_div]
  simp

private theorem succProb_constQuery_cca_owf_le {Salt X : Type} {kLen P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype X] [Nonempty X] [DecidableEq X]
    (O : BitFixingOracle (SaltedKEMDomain Salt Unit X) (BitString kLen) P) (x₀ : X) :
    let B : SaltedKEMCCAOnline Salt Unit X Unit kLen := fun c =>
      match c.prev with
      | none => ProbOracleComp.query (c.salt, Sum.inr (c.pk, x₀)) >>= fun _ =>
          pure (.inl (⟨x₀, c.ct.tag⟩, ()))
      | some _ => ProbOracleComp.query (c.salt, Sum.inl (c.pk, x₀)) >>= fun _ => pure (.inr false)
    (Game.succProbability
      (bfromGame O (saltedKEMCCAOWFExperiment (pure ()) (fun _ x => x) 1) B) : ℝ) ≤
      1 / (Fintype.card X : ℝ) := by
  intro B
  let step (H : SaltedKEMDomain Salt Unit X → BitString kLen) (x : X) (a : Salt)
      (t u : BitString kLen) : ℝ≥0∞ :=
    (ProbComp.eval (((simulateState logHandler
      (saltedKEMCCASimLoop (fun _ y => y) a () ⟨x, t⟩ u B 1 [] none)).run []).run
      fun q => pure (H q)) >>= fun z =>
      ProbComp.eval ((match saltedKEMFindAnyPreimage (fun _ y => y) a () x z.2 with
        | some x' => pure (decide (x' = x))
        | none => (pure false :
            ProbOracleComp (fun _ : SaltedKEMDomain Salt Unit X => BitString kLen) Bool)).run
        fun q => pure (H q))) true
  have hle (H : SaltedKEMDomain Salt Unit X → BitString kLen) (x : X) (a : Salt)
      (t u : BitString kLen) : step H x a t u ≤ if x = x₀ then 1 else 0 := by
    by_cases hx : x = x₀
    · simp only [hx, ↓reduceIte]
      exact PMF.coe_le_one _ _
    · have hct_ne : (⟨x₀, t⟩ : SaltedKEMCCACiphertext X kLen) ≠ ⟨x, t⟩ := fun h =>
        hx (SaltedKEMCCACiphertext.mk.inj h).1.symm
      have hlog (q : SaltedKEMDomain Salt Unit X)
          (l : List (SaltedKEMDomain Salt Unit X × BitString kLen)) :
          (logHandler q).run l =
            ProbOracleComp.query q >>= fun r => pure (r, l ++ [(q, r)]) := rfl
      have hsim_none : ((simulateState logHandler
          (saltedKEMCCASimLoop (fun _ y => y) a () ⟨x, t⟩ u B 1 [] none)).run []).run
          (fun q => pure (H q)) = pure (false,
            let qR := ((a, Sum.inr ((), x₀)), H (a, Sum.inr ((), x₀)))
            let qL := ((a, Sum.inl ((), x₀)), H (a, Sum.inl ((), x₀)))
            if t = H (a, Sum.inr ((), x₀)) then [qR, qR, qL, qL] else [qR, qR, qL]) := by
        simp only [saltedKEMCCASimLoop, B, simulateState_bind, simulateState_query,
          simulateState_pure, StateT.run_bind, StateT.run_pure, hlog, run_bind, run_query,
          run_pure, pure_bind, List.nil_append, List.cons_append, hct_ne, ↓reduceIte,
          saltedKEMFindTagPreimage, List.findSome?_cons, true_and]
        split_ifs <;> simp [simulateState_bind, simulateState_query, StateT.run_bind, hlog,
          run_bind, run_query]
      simp only [step, hx, ↓reduceIte, hsim_none, ProbComp.eval_pure]
      split_ifs <;> simp [saltedKEMFindAnyPreimage, Ne.symm hx, run_pure, ProbComp.eval_pure]
  have hval : bfromGame O (saltedKEMCCAOWFExperiment (pure ()) (fun _ x => x) 1) B true ≤
      (Fintype.card X : ℝ≥0∞)⁻¹ := by
    simp only [bfromGame, evalAgainstOracle, saltedKEMCCAOWFExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_apply, PMF.pure_bind]
    calc _ ≤ ∑' H, O.toPMF H * ∑' x : X, PMF.uniformOfFintype X x *
            ∑' a : Salt, PMF.uniformOfFintype Salt a *
            ∑' t : BitString kLen, PMF.uniformOfFintype (BitString kLen) t *
            ∑' u : BitString kLen, PMF.uniformOfFintype (BitString kLen) u *
              (if x = x₀ then (1 : ℝ≥0∞) else 0) :=
          tsum_le_tsum fun H => mul_le_mul_of_nonneg_left (tsum_le_tsum fun x =>
            mul_le_mul_of_nonneg_left (tsum_le_tsum fun a => mul_le_mul_of_nonneg_left
              (tsum_le_tsum fun t => mul_le_mul_of_nonneg_left (tsum_le_tsum fun u =>
                mul_le_mul_of_nonneg_left (hle H x a t u) zero_le) zero_le) zero_le) zero_le)
            zero_le
      _ = (Fintype.card X : ℝ≥0∞)⁻¹ := by
          simp_rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, tsum_fintype,
            PMF.uniformOfFintype_apply]
          rw [Finset.sum_eq_single x₀ (fun _ _ hne => by simp [hne]) (by simp)]
          simp
  rw [Game.coe_succProbability, one_div]
  have hinv_ne : ((Fintype.card X : ℝ≥0∞)⁻¹) ≠ ⊤ := by
    simp [ENNReal.inv_eq_top, Fintype.card_ne_zero]
  simpa using ENNReal.toReal_mono hinv_ne hval

private theorem isQueryBounded_kemQuery_const {Salt PK X α : Type} {kLen : ℕ}
    (q : SaltedKEMDomain Salt PK X) (v : α) :
    ((ProbOracleComp.query (spec := fun _ : SaltedKEMDomain Salt PK X => BitString kLen) q >>=
      fun _ => pure v)).IsQueryBounded 1 :=
  ((IsQueryBounded.query (spec := fun _ : SaltedKEMDomain Salt PK X => BitString kLen) q).bind
    (m := 0) fun _ => .pure _ 0).mono (by omega)

/-- Non-vacuity check: concrete `T = 1` `AI-ROM` IND-CPA and `q = 1` explicit-rejection IND-CCA
bounds strictly `< 1 / 4 < 1`. -/
private example :
    let A₁ : SaltedKEMCPAAdversary (BitString 20) Unit (BitString 8) 8 4 :=
      { preprocess := fun _ _ => false
        online := fun _ c =>
          ProbOracleComp.query (c.salt, Sum.inl (c.pk, fun _ => false)) >>= fun _ => pure false }
    let A₂ : SaltedKEMCCAAdversary (BitString 20) Unit (BitString 8) Unit 8 4 :=
      { preprocess := fun _ _ => false
        online := fun _ c => match c.prev with
          | none => ProbOracleComp.query (c.salt, Sum.inr (c.pk, fun _ => false)) >>= fun _ =>
              pure (.inl (⟨fun _ => false, c.ct.tag⟩, ()))
          | some _ => ProbOracleComp.query (c.salt, Sum.inl (c.pk, fun _ => false)) >>= fun _ =>
              pure (.inr false) }
    (Game.advantage (saltedKEMCPARealGame (pure ()) (fun _ => Equiv.refl _) A₁)
      (saltedKEMCPAIdealGame (pure ()) (fun _ => Equiv.refl _) A₁) : ℝ) < 1 / 4 ∧
    (Game.advantage (saltedKEMCCARealGame (pure ()) (fun _ => Equiv.refl _) 1 A₂)
      (saltedKEMCCAIdealGame (pure ()) (fun _ => Equiv.refl _) 1 A₂) : ℝ) < 1 / 4 := by
  intro A₁ A₂
  have hA₁ : A₁.IsQueryBounded 1 :=
    AIROMAdversary.isQueryBounded_of_forall fun _ c => isQueryBounded_kemQuery_const _ _
  have hA₂ : A₂.IsQueryBounded 1 := AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [A₂]
    cases c.prev <;> exact isQueryBounded_kemQuery_const _ _
  have hSalt : Fintype.card (BitString 20) = 2 ^ 20 := BitString.card
  have hX : Fintype.card (BitString 8) = 256 := by norm_num [BitString.card]
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by norm_num [Real.rpow_neg zero_le_two]
  refine ⟨?_, ?_⟩
  · have h := airom_saltedKEMCPARealIdeal_le_of_owf_le (P := 4096) (ε := 1 / 256)
      (pure ()) (fun _ => Equiv.refl _) A₁ hA₁ (by norm_num) (slack := 4) (by norm_num)
      fun O _ => by
        have h0 := succProb_constQuery_cpa_owf_le O (fun _ => false)
        rw [hX] at h0
        exact h0
    rw [hSalt, hX, h2pow] at h
    simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at h
    linarith
  · have h := airom_saltedKEMCCARealIdeal_le_of_owf_le (q := 1) (P := 4096) (ε := 1 / 256)
      (pure ()) (fun _ => Equiv.refl _) A₂ hA₂ (by norm_num) (slack := 4) (by norm_num)
      fun O _ => by
        have h0 := succProb_constQuery_cca_owf_le O (fun _ => false)
        rw [hX] at h0
        exact h0
    rw [hSalt, h2pow] at h
    simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_mul] at h
    linarith

/-- Non-vacuity check: closed asymptotic `AI-ROM` instantiation at `T = 1`, `q = 1`, `S = n`,
`Salt = X = BitString n`, `kLen = n` for both IND-CPA and explicit-rejection IND-CCA. -/
private example :
    let A₁ : ∀ n, SaltedKEMCPAAdversary (BitString n) Unit (BitString n) n n := fun _ =>
      { preprocess := fun _ _ => false
        online := fun _ c =>
          ProbOracleComp.query (c.salt, Sum.inl (c.pk, fun _ => false)) >>= fun _ => pure false }
    let A₂ : ∀ n, SaltedKEMCCAAdversary (BitString n) Unit (BitString n) Unit n n := fun _ =>
      { preprocess := fun _ _ => false
        online := fun _ c => match c.prev with
          | none => ProbOracleComp.query (c.salt, Sum.inr (c.pk, fun _ => false)) >>= fun _ =>
              pure (.inl (⟨fun _ => false, c.ct.tag⟩, ()))
          | some _ => ProbOracleComp.query (c.salt, Sum.inl (c.pk, fun _ => false)) >>= fun _ =>
              pure (.inr false) }
    Negligible (fun n => Game.advantage
      (saltedKEMCPARealGame (pure ()) (fun _ => Equiv.refl _) (A₁ n))
      (saltedKEMCPAIdealGame (pure ()) (fun _ => Equiv.refl _) (A₁ n))) ∧
    Negligible (fun n => Game.advantage
      (saltedKEMCCARealGame (pure ()) (fun _ => Equiv.refl _) 1 (A₂ n))
      (saltedKEMCCAIdealGame (pure ()) (fun _ => Equiv.refl _) 1 (A₂ n))) := by
  intro A₁ A₂
  have hA₁ (n : ℕ) : (A₁ n).IsQueryBounded 1 :=
    AIROMAdversary.isQueryBounded_of_forall fun _ c => isQueryBounded_kemQuery_const _ _
  have hA₂ (n : ℕ) : (A₂ n).IsQueryBounded 1 :=
    AIROMAdversary.isQueryBounded_of_forall fun _ c => by
      dsimp only [A₂]
      cases c.prev <;> exact isQueryBounded_kemQuery_const _ _
  refine ⟨?_, ?_⟩
  · refine negligible_airom_saltedKEMCPARealIdeal_of_owf_le (fun _ => pure ())
      (fun _ _ => Equiv.refl _) (PolynomiallyBounded.const 1) ?_
      (ε := fun _ n => ((2 : ℝ≥0) ^ n)⁻¹) (fun _ => by negligible) A₁ (.of_forall hA₁)
      fun _ => .of_forall fun n O _ => NNReal.coe_le_coe.mp (by
        have h0 := succProb_constQuery_cpa_owf_le O (fun _ => false)
        rw [BitString.card, Nat.cast_pow, Nat.cast_ofNat, one_div] at h0
        rw [NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat]
        exact h0)
    have hle : ∀ n : ℕ, (n : ℝ≥0) / ((Fintype.card (BitString n) : ℝ≥0) *
        (Fintype.card (BitString n) : ℝ≥0)) ≤ (n : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ := fun n => by
      simp only [BitString.card, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))) (Nat.cast_nonneg _)
    negligible using hle
  · refine negligible_airom_saltedKEMCCARealIdeal_of_owf_le (fun _ => pure ())
      (fun _ _ => Equiv.refl _) (PolynomiallyBounded.const 1) (PolynomiallyBounded.const 1) ?_
      (by negligible) (ε := fun _ n => ((2 : ℝ≥0) ^ n)⁻¹) (fun _ => by negligible) A₂
      (.of_forall hA₂) fun _ => .of_forall fun n O _ => NNReal.coe_le_coe.mp (by
        have h0 := succProb_constQuery_cca_owf_le O (fun _ => false)
        rw [BitString.card, Nat.cast_pow, Nat.cast_ofNat, one_div] at h0
        rw [NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat]
        exact h0)
    have hle : ∀ n : ℕ, (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) ≤
        (n : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ := fun n => by
      simp only [BitString.card, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, le_refl]
    negligible using hle

/-- Non-vacuity check: CPA and explicit-rejection CCA decapsulation correctness on the identity
bijection, plus explicit rejection (`none`) on a tampered tag. -/
private example (H : SaltedKEMDomain (BitString 4) Bool (BitString 2) → BitString 3)
    (a : BitString 4) (pk : Bool) (x : BitString 2) :
    let ct := (saltedKEMCCAEncaps (fun _ => Equiv.refl _) H a pk x).ct
    saltedKEMCPADecaps (fun _ => Equiv.refl _) H a pk
        (saltedKEMCPAEncaps (fun _ => Equiv.refl _) H a pk x).ct =
      (saltedKEMCPAEncaps (fun _ => Equiv.refl _) H a pk x).key ∧
    saltedKEMCCADecaps (fun _ => Equiv.refl _) H a pk ct =
      some (saltedKEMCCAEncaps (fun _ => Equiv.refl _) H a pk x).key ∧
    saltedKEMCCADecaps (fun _ => Equiv.refl _) H a pk
        ⟨ct.head, fun i => !ct.tag i⟩ = none := by
  refine ⟨saltedKEMCPADecaps_encaps (fun _ => Equiv.refl _) H a pk x,
    saltedKEMCCADecaps_encaps (fun _ => Equiv.refl _) H a pk x, ?_⟩
  simp only [saltedKEMCCADecaps, saltedKEMCCAEncaps, Equiv.refl_symm, Equiv.refl_apply]
  refine ite_eq_right fun h => ?_
  have := congrFun h 0
  simp at this

end Cslib.Crypto.AIROM
