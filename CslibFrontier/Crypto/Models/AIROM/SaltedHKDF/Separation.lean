/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHKDF.Security
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted vs. Unsalted Separation for Two-Stage HKDF in `AI-ROM`

This module constructs a zero-RO-query preprocessing adversary against unsalted (`Salt = Unit`)
two-stage HKDF: when `|Fin L -> Key| <= S`, the advice stores the range indicator of
`hkdfDerive () H info` over `IKM`, accepting real outputs with probability `1` and uniform
outputs with probability at most `|IKM| / |Key| ^ L`.

It combines this break with `airom_saltedHkdf_uniform_le` to establish a concrete separation
witness (`>= 1/2` unsalted vs `< 1/4` salted with `Salt = BitString 20`, `IKM = Key = BitString 4`,
`Info = Unit`, `L = 2`, `S = 256`, `T = 0`), together with closed non-vacuity witnesses.

## Main definitions

* `Cslib.Crypto.AIROM.unsaltedHkdfImageAdversary`: zero-RO-query preprocessing distinguisher
  storing the output-range indicator of unsalted two-stage HKDF.

## Main results

* `Cslib.Crypto.AIROM.isQueryBounded_unsaltedHkdfImageAdversary`: zero online query bound.
* `Cslib.Crypto.AIROM.advantage_unsaltedHkdfImageAdversary_ge`: unsalted distinguishing advantage
  at least `1 - |IKM| / |Key| ^ L` for any `ikmDist`.
* `Cslib.Crypto.AIROM.salted_vs_unsalted_hkdf_separation`: concrete separation witness
  (`>= 1/2` unsalted vs `< 1/4` salted).
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

/-! ### Unsalted Fixed-Advice Zero-RO-Query Separation -/

private noncomputable def unsaltedHkdfEmb {Key : Type} {L S : ℕ}
    [Fintype Key] (hS : Fintype.card (Fin L → Key) ≤ S) :
    ((Fin L → Key) → Bool) ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simpa [BitString, Fintype.card_fun] using Nat.pow_le_pow_right two_pos hS))

private noncomputable def unsaltedHkdfRangeInd {IKM Info Key : Type} {L : ℕ}
    (info : Info) (H : SaltedHKDFDomain Unit IKM Info Key L → Key) : (Fin L → Key) → Bool :=
  open scoped Classical in
  fun okm => decide (∃ ikm : IKM, hkdfDerive () H ikm info = okm)

/-- Zero-RO-query preprocessing adversary against unsalted (`Salt = Unit`) two-stage HKDF: when
`|Fin L -> Key| <= S`, `preprocess H` stores the indicator table of the range of
`hkdfDerive () H info`, and `online` outputs the table bit for the challenge `okm` with zero
random-oracle queries. -/
public noncomputable def unsaltedHkdfImageAdversary {IKM Info Key : Type} {L S : ℕ}
    [Fintype Key]
    (info : Info) (hS : Fintype.card (Fin L → Key) ≤ S) :
    AIROMAdversary (SaltedHKDFDomain Unit IKM Info Key L) Key S (Unit × (Fin L → Key)) Bool where
  preprocess H := unsaltedHkdfEmb hS (unsaltedHkdfRangeInd info H)
  online σ c := pure (Function.invFun (unsaltedHkdfEmb hS) σ c.2)

/-- `unsaltedHkdfImageAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedHkdfImageAdversary {IKM Info Key : Type} {L S : ℕ}
    [Fintype Key]
    (info : Info) (hS : Fintype.card (Fin L → Key) ≤ S) :
    (unsaltedHkdfImageAdversary (IKM := IKM) info hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted HKDF Fixed-Advice Break.** Whenever `|Fin L -> Key| <= S`, the zero-RO-query
`unsaltedHkdfImageAdversary` distinguishes real unsalted (`Salt = Unit`) two-stage HKDF from
uniform `Fin L -> Key` with advantage at least `1 - |IKM| / |Key| ^ L`, for every source
distribution `ikmDist : PMF IKM`. -/
public theorem advantage_unsaltedHkdfImageAdversary_ge {IKM Info Key : Type} {L S : ℕ}
    [Fintype IKM] [DecidableEq IKM] [Fintype Info] [DecidableEq Info]
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    (ikmDist : PMF IKM) (info : Info) (hS : Fintype.card (Fin L → Key) ≤ S) :
    1 - (Fintype.card IKM : ℝ) / (Fintype.card Key : ℝ) ^ L ≤
      (Game.advantage
        (saltedHkdfRealGame ikmDist info (unsaltedHkdfImageAdversary info hS))
        (saltedHkdfIdealGame (unsaltedHkdfImageAdversary (IKM := IKM) info hS)) : ℝ) := by
  classical
  let A := unsaltedHkdfImageAdversary (IKM := IKM) info hS
  have hreal_run (ikm : IKM) (H : SaltedHKDFDomain Unit IKM Info Key L → Key) :
      Pr[(saltedHkdfRealExp ikm info (A.online (A.preprocess H))).run
        fun x => pure (H x)] = 1 := by
    unfold saltedHkdfRealExp
    simp only [A, unsaltedHkdfImageAdversary, run_bind, run_sample, run_hkdfDeriveM, run_pure,
      pure_bind, ProbComp.probability_bind, ProbComp.eval_uniform, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, Probability.PMF.uniformOfFintype_apply_toReal,
      Fintype.card_unique, Nat.cast_one, inv_one, one_mul]
    rw [Function.leftInverse_invFun (unsaltedHkdfEmb hS).injective]
    simp [unsaltedHkdfRangeInd, ProbComp.eval_pure,
      show ∃ k, hkdfDerive () H k info = hkdfDerive () H ikm info from ⟨ikm, rfl⟩]
  have hideal_run (H : SaltedHKDFDomain Unit IKM Info Key L → Key) :
      Pr[(saltedHkdfIdealExp (A.online (A.preprocess H))).run fun x => pure (H x)] ≤
        (Fintype.card IKM : ℝ) / (Fintype.card Key : ℝ) ^ L := by
    unfold saltedHkdfIdealExp
    simp only [A, unsaltedHkdfImageAdversary, run_bind, run_sample, run_pure,
      ProbComp.probability_bind, ProbComp.eval_uniform, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, Probability.PMF.uniformOfFintype_apply_toReal,
      Fintype.card_unique, Nat.cast_one, inv_one, one_mul]
    rw [Function.leftInverse_invFun (unsaltedHkdfEmb hS).injective]
    have hcard : (Finset.univ.filter fun okm : Fin L → Key =>
        ∃ ikm : IKM, hkdfDerive () H ikm info = okm).card ≤ Fintype.card IKM :=
      (Finset.card_le_card fun _ hokm =>
        let ⟨ikm, hikm⟩ := (Finset.mem_filter.mp hokm).2
        Finset.mem_image.mpr ⟨ikm, Finset.mem_univ _, hikm⟩).trans Finset.card_image_le
    rw [← Finset.mul_sum, ← div_eq_inv_mul]
    have hsum_eq : ∑ okm : Fin L → Key,
        Pr[(pure (unsaltedHkdfRangeInd info H okm) : ProbComp Bool)] =
        ((Finset.univ.filter fun okm : Fin L → Key =>
          ∃ ikm : IKM, hkdfDerive () H ikm info = okm).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun okm _ => by
        by_cases h : ∃ ikm : IKM, hkdfDerive () H ikm info = okm <;>
          simp [unsaltedHkdfRangeInd, ProbComp.eval_pure, h]
    rw [hsum_eq, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    gcongr
  have hreal : (Game.succProbability (saltedHkdfRealGame ikmDist info A) : ℝ) = 1 := by
    rw [Game.coe_succProbability, saltedHkdfRealGame, Probability.PMF.bind_apply_toReal]
    simp_rw [airomGame, Probability.PMF.bind_apply_toReal, hreal_run, mul_one,
      Probability.PMF.sum_toReal, mul_one]
    exact Probability.PMF.sum_toReal ikmDist
  have hideal : (Game.succProbability (saltedHkdfIdealGame A) : ℝ) ≤
      (Fintype.card IKM : ℝ) / (Fintype.card Key : ℝ) ^ L := by
    rw [Game.coe_succProbability, saltedHkdfIdealGame, airomGame,
      Probability.PMF.bind_apply_toReal]
    refine (Finset.sum_le_sum fun H _ =>
      mul_le_mul_of_nonneg_left (hideal_run H) ENNReal.toReal_nonneg).trans_eq ?_
    rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
  rw [Game.coe_advantage, hreal]
  exact le_trans (by linarith) (le_abs_self _)

/-- **Salted vs. Unsalted Two-Stage HKDF Separation Witness.** On `IKM = Key = BitString 4`,
`Info = Unit`, `L = 2`, `S = 256`, `T = 0`, and uniform `IKM`: the unsalted (`Salt = Unit`) HKDF
is distinguished from uniform `Fin 2 -> BitString 4` with advantage at least `1 / 2` (in fact
`15 / 16`), whereas every `(256, 0)`-`AI-ROM` adversary against salted HKDF with
`Salt = BitString 20` has advantage strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_hkdf_separation :
    (∃ (hS : Fintype.card (Fin 2 → BitString 4) ≤ 256),
      (unsaltedHkdfImageAdversary (IKM := BitString 4) (Info := Unit) () hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.advantage
        (saltedHkdfRealGame (PMF.uniformOfFintype (BitString 4)) ()
          (unsaltedHkdfImageAdversary () hS))
        (saltedHkdfIdealGame
          (unsaltedHkdfImageAdversary (IKM := BitString 4) () hS)) : ℝ)) ∧
    (∀ (A : AIROMAdversary
        (SaltedHKDFDomain (BitString 20) (BitString 4) Unit (BitString 4) 2)
        (BitString 4) 256 (BitString 20 × (Fin 2 → BitString 4)) Bool),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedHkdfRealGame (PMF.uniformOfFintype (BitString 4)) () A)
        (saltedHkdfIdealGame A) : ℝ) < 1 / 4) := by
  have h4 : Fintype.card (BitString 4) = 16 := by simp [BitString]
  constructor
  · have hS : Fintype.card (Fin 2 → BitString 4) ≤ 256 := by
      rw [Fintype.card_fun, Fintype.card_fin, h4]
      norm_num
    refine ⟨hS, isQueryBounded_unsaltedHkdfImageAdversary () hS, ?_⟩
    have h := advantage_unsaltedHkdfImageAdversary_ge
      (PMF.uniformOfFintype (BitString 4)) () hS
    rw [h4] at h
    exact le_trans (by norm_num) h
  · intro A hA
    have hb := airom_saltedHkdf_uniform_le (P := 16384) (slack := 4) () A hA
      (by norm_num) (by norm_num)
    have h20 : Fintype.card (BitString 20) = 1048576 := by simp [BitString]
    have hlog : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [h20, h4, h2pow] at hb
    have hlin : 2 * Real.log 2 * ((256 : ℝ) + 4) * ((0 + 2 + 1 : ℕ) : ℝ) / (16384 : ℝ) ≤
        2 * 1 * (256 + 4) * 3 / 16384 := by
      have hmul := mul_le_mul_of_nonneg_left hlog
        (by positivity : (0 : ℝ) ≤ 2 * (256 + 4) * 3 / 16384)
      cast_linarith
    linarith

/-! ### Non-Vacuity Witnesses -/

private example :
    (Game.advantage
      (bfromSaltedHkdfRealGame
        ({ fixed := {(fun _ => false, Sum.inl (fun _ => false))}
           card_le := by simp
           vals := fun _ _ => false } :
          BitFixingOracle
            (SaltedHKDFDomain (BitString 8) (BitString 6) Unit (BitString 6) 2)
            (BitString 6) 4)
        (PMF.uniformOfFintype (BitString 6)) ()
        (fun c => ProbOracleComp.query (c.1, Sum.inl (fun _ => false)) >>=
          fun _ => pure false))
      (bfromGame
        ({ fixed := {(fun _ => false, Sum.inl (fun _ => false))}
           card_le := by simp
           vals := fun _ _ => false } :
          BitFixingOracle
            (SaltedHKDFDomain (BitString 8) (BitString 6) Unit (BitString 6) 2)
            (BitString 6) 4)
        saltedHkdfIdealExp
        (fun c => ProbOracleComp.query (c.1, Sum.inl (fun _ => false)) >>=
          fun _ => pure false)) : ℝ) ≤ 1 / 16 := by
  refine (bfrom_saltedHkdf_uniform_le _ () _ (T := 1) fun c =>
    (IsQueryBounded.query _).bind fun _ => .pure _ 0).trans ?_
  have h8 : Fintype.card (BitString 8) = 256 := by simp [BitString]
  have h6 : Fintype.card (BitString 6) = 64 := by simp [BitString]
  rw [h8, h6]
  norm_num

private example :
    (Game.advantage
      (bfromSaltedHkdfRealGame
        ({ fixed := ∅, card_le := Nat.zero_le 0, vals := fun _ _ => false } :
          BitFixingOracle
            (SaltedHKDFDomain Unit (BitString 4) Unit (BitString 4) 0) (BitString 4) 0)
        (PMF.uniformOfFintype (BitString 4)) ()
        (fun _ => pure true))
      (bfromGame
        ({ fixed := ∅, card_le := Nat.zero_le 0, vals := fun _ _ => false } :
          BitFixingOracle
            (SaltedHKDFDomain Unit (BitString 4) Unit (BitString 4) 0) (BitString 4) 0)
        saltedHkdfIdealExp
        (fun _ => pure true)) : ℝ) ≤ 0 := by
  refine (bfrom_saltedHkdf_uniform_le _ () _ (T := 0) fun _ => .pure _ 0).trans_eq ?_
  norm_num

private example (A : ∀ n, AIROMAdversary
      (SaltedHKDFDomain Unit (BitString n) Unit (BitString n) 2)
      (BitString n) 0 (Unit × (Fin 2 → BitString n)) Bool)
    (hA : ∀ n, (A n).IsQueryBounded 1) :
    Negligible (fun n => Game.advantage
      (saltedHkdfRealGame (PMF.uniformOfFintype (BitString n)) () (A n))
      (saltedHkdfIdealGame (A n))) :=
  negligible_airom_saltedHkdf_uniform (fun _ => ())
    ⟨0, .of_forall fun _ => le_rfl⟩
    ⟨1, Filter.eventually_atTop.mpr ⟨2, fun _ hn => by simpa using hn⟩⟩
    (.of_forall fun n => by simp [BitString])
    (.of_forall fun n => by simp [BitString])
    (by simp) (by simp) A hA

end Cslib.Crypto.AIROM
