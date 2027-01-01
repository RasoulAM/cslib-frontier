/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTweakable.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Crypto.Models.AIROM.SaltedTweakable.Security
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Unsalted Preprocessing Break, Separation Witness, and Sharpness Examples

This module gives a zero-RO-query, two-evaluation-query preprocessing attack on the unsalted
(`Salt = Unit`) XEX-style tweakable PRF whenever `|BitString m -> BitString m| <= 2 ^ S`, proves
a concrete salted-vs-unsalted separation witness on `m = 3`, `K = BitString 3`, `Tweak = Bool`,
`S = 24`, `q = 2`, `T = 0`, and records closed non-vacuity and birthday-sharpness examples.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedTweakable.unsaltedTweakableTableAdversary`: zero-RO-query
  preprocessing distinguisher storing a lookup table from `E_k(t0, x0)` to `E_k(t1, x0)`.

## Main results

* `Cslib.Crypto.AIROM.SaltedTweakable.unsaltedTweakableTableAdversary_isQueryBounded`: makes zero
  online random-oracle queries.
* `Cslib.Crypto.AIROM.SaltedTweakable.advantage_unsaltedTweakableTableAdversary_ge`: concrete
  advantage lower bound `(2 ^ m / |K|) * (1 - (1 - 1 / 2 ^ m) ^ |K|) - 1 / 2 ^ m`.
* `Cslib.Crypto.AIROM.SaltedTweakable.salted_vs_unsalted_tweakable_separation`: concrete
  separation (`>= 1 / 2` unsalted vs `< 1 / 4` salted with `Salt = BitString 20`).
-/

namespace Cslib.Crypto.AIROM.SaltedTweakable

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Unsalted Zero-RO-Query Lookup-Table Distinguisher -/

private noncomputable def unsaltedTable {K Tweak : Type} {m : ℕ}
    (t0 t1 : Tweak) (x0 : BitString m)
    (H : TweakableDomain Unit K Tweak m → BitString m) : BitString m → BitString m :=
  open scoped Classical in
  Function.extend (fun k : K => tweakableEval H () k t0 x0)
    (fun k => tweakableEval H () k t1 x0) (fun _ => 0)

/-- Zero-RO-query, two-evaluation-query preprocessing adversary against the unsalted (`Salt = Unit`)
XEX tweakable PRF: offline, `preprocess H` compresses a lookup table mapping `E_k(t0, x0)` to
`E_k(t1, x0)` for one chosen preimage key `k`. Online, it queries `(t0, x0)` and `(t1, x0)` and
outputs `decide (y1 = table y0)` with zero random-oracle queries. -/
public noncomputable def unsaltedTweakableTableAdversary {K Tweak : Type} {m S : ℕ}
    (t0 t1 : Tweak) (x0 : BitString m) (hS : Fintype.card (BitString m → BitString m) ≤ 2 ^ S) :
    TweakableAdv Unit K Tweak (Option (BitString m)) S m where
  preprocess H := tableEmb hS (unsaltedTable t0 t1 x0 H)
  online σ c :=
    match c.2 with
    | none => pure (Sum.inl ((t0, x0), none))
    | some (none, y0) => pure (Sum.inl ((t1, x0), some y0))
    | some (some y0, y1) => pure (Sum.inr (decide (y1 = Function.invFun (tableEmb hS) σ y0)))

/-- `unsaltedTweakableTableAdversary` makes zero online random-oracle queries. -/
@[simp]
public theorem unsaltedTweakableTableAdversary_isQueryBounded {K Tweak : Type} {m S : ℕ}
    (t0 t1 : Tweak) (x0 : BitString m) (hS : Fintype.card (BitString m → BitString m) ≤ 2 ^ S) :
    (unsaltedTweakableTableAdversary (K := K) t0 t1 x0 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedTweakableTableAdversary]
    split <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem prob_single_key_eval_eq {Tweak : Type}
    [Fintype Tweak] [DecidableEq Tweak] {m : ℕ}
    (t0 : Tweak) (x0 y0 : BitString m) :
    Pr[uniformOracle (Tweak ⊕ BitString m) (BitString m),
      {f | f (Sum.inr (x0 + f (Sum.inl t0))) + f (Sum.inl t0) = y0}] = 1 / (2 : ℝ) ^ m := by
  have hinner (mask : Tweak → BitString m) :
      ∑ block : BitString m → BitString m,
        (uniformOracle (BitString m) (BitString m) block).toReal *
          (if block (x0 + mask t0) + mask t0 = y0 then (1 : ℝ) else 0) = 1 / (2 : ℝ) ^ m := by
    have heq : {block : BitString m → BitString m | block (x0 + mask t0) + mask t0 = y0} =
        {block | ∀ u ∈ ({x0 + mask t0} : Finset _), block u = y0 + mask t0} := by
      ext block
      simp only [Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq]
      exact ⟨fun h => by simpa [BitString.add_cancel_right] using congrArg (· + mask t0) h,
        fun h => by simp [h, BitString.add_cancel_right]⟩
    rw [show ∑ block, (uniformOracle (BitString m) (BitString m) block).toReal *
        (if block (x0 + mask t0) + mask t0 = y0 then (1 : ℝ) else 0) =
        Pr[uniformOracle (BitString m) (BitString m),
          {block | ∀ u ∈ ({x0 + mask t0} : Finset _), block u = y0 + mask t0}] by
      rw [← heq, Probability.PMF.toOuterMeasure_apply_toReal]
      exact Finset.sum_congr rfl fun block _ => by
        by_cases hb : block (x0 + mask t0) + mask t0 = y0 <;> simp [hb],
      uniformOracle_cylinder_toReal]
    simp [BitString]
  rw [Probability.PMF.toOuterMeasure_apply_toReal]
  trans ∑ f, (uniformOracle (Tweak ⊕ BitString m) (BitString m) f).toReal *
      (if f (Sum.inr (x0 + f (Sum.inl t0))) + f (Sum.inl t0) = y0 then (1 : ℝ) else 0)
  · exact Finset.sum_congr rfl fun f _ => by
      by_cases hf : f (Sum.inr (x0 + f (Sum.inl t0))) + f (Sum.inl t0) = y0 <;>
        simp [Set.mem_ofPred_eq, hf]
  rw [sum_uniformOracle_sumElim]
  have hterm (mask : Tweak → BitString m) (block : BitString m → BitString m) :
      (if Sum.elim mask block (Sum.inr (x0 + Sum.elim mask block (Sum.inl t0))) +
          Sum.elim mask block (Sum.inl t0) = y0 then (1 : ℝ) else 0) =
        if block (x0 + mask t0) + mask t0 = y0 then (1 : ℝ) else 0 := by
    by_cases h : block (x0 + mask t0) + mask t0 = y0 <;> simp [h]
  simp_rw [hterm, hinner, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

private theorem prob_exists_key_eval_eq {K Tweak : Type}
    [Fintype K] [DecidableEq K] [Fintype Tweak] [DecidableEq Tweak] {m : ℕ}
    (t0 : Tweak) (x0 y0 : BitString m) :
    ∑ H : TweakableDomain Unit K Tweak m → BitString m,
      (uniformOracle (TweakableDomain Unit K Tweak m) (BitString m) H).toReal *
        (if ∃ k : K, tweakableEval H () k t0 x0 = y0 then (1 : ℝ) else 0) =
      1 - (1 - 1 / (2 : ℝ) ^ m) ^ Fintype.card K := by
  let S := {f : Tweak ⊕ BitString m → BitString m |
    f (Sum.inr (x0 + f (Sum.inl t0))) + f (Sum.inl t0) = y0}
  let e2 : (TweakableDomain Unit K Tweak m → BitString m) ≃
      (Fin (Fintype.card K) → (Tweak ⊕ BitString m → BitString m)) :=
    { toFun := fun H i u => H ((), (Fintype.equivFin K).symm i, u)
      invFun := fun g ⟨_, k, u⟩ => g (Fintype.equivFin K k) u
      left_inv := fun H => funext fun ⟨⟨⟩, k, u⟩ => by simp
      right_inv := fun g => funext fun i => funext fun u => by simp }
  have hmap : (uniformOracle (TweakableDomain Unit K Tweak m) (BitString m)).map e2 =
      Probability.PMF.iid (uniformOracle (Tweak ⊕ BitString m) (BitString m)) (Fintype.card K) := by
    rw [show uniformOracle (Tweak ⊕ BitString m) (BitString m) =
        PMF.uniformOfFintype (Tweak ⊕ BitString m → BitString m) from rfl,
      Probability.PMF.iid_uniformOfFintype]
    exact Probability.PMF.uniformOfFintype_map_equiv e2
  have hset : {H | ∃ k : K, tweakableEval H () k t0 x0 = y0} = e2 ⁻¹' {v | ∃ i, v i ∈ S} := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, e2, Equiv.coe_fn_mk, tweakableEval]
    exact ⟨fun ⟨k, hk⟩ => ⟨Fintype.equivFin K k, by simpa using hk⟩,
      fun ⟨i, hi⟩ => ⟨(Fintype.equivFin K).symm i, hi⟩⟩
  have hprob := Probability.PMF.toOuterMeasure_iid_exists
    (uniformOracle (Tweak ⊕ BitString m) (BitString m)) S (Fintype.card K)
  rw [← hmap, PMF.toOuterMeasure_map_apply, ← hset] at hprob
  have hSne : (uniformOracle (Tweak ⊕ BitString m) (BitString m)).toOuterMeasure S ≤ 1 := by
    calc (uniformOracle (Tweak ⊕ BitString m) (BitString m)).toOuterMeasure S
        ≤ (uniformOracle (Tweak ⊕ BitString m) (BitString m)).toOuterMeasure Set.univ :=
          (uniformOracle (Tweak ⊕ BitString m) (BitString m)).toOuterMeasure.mono
            (Set.subset_univ _)
      _ = 1 := by
          rw [PMF.toOuterMeasure_apply]
          simp only [Set.indicator_univ]
          exact PMF.tsum_coe _
  have hsum : ∑ H, (uniformOracle (TweakableDomain Unit K Tweak m) (BitString m) H).toReal *
        (if ∃ k : K, tweakableEval H () k t0 x0 = y0 then (1 : ℝ) else 0) =
      Pr[uniformOracle (TweakableDomain Unit K Tweak m) (BitString m),
        {H | ∃ k : K, tweakableEval H () k t0 x0 = y0}] := by
    rw [Probability.PMF.toOuterMeasure_apply_toReal]
    exact Finset.sum_congr rfl fun H _ => by
      by_cases h : ∃ k : K, tweakableEval H () k t0 x0 = y0 <;> simp [h]
  rw [hsum, ← prob_single_key_eval_eq t0 x0 y0]
  ennreal_to_real using hprob

private theorem real_unsaltedTable_ge {K Tweak : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype Tweak] [DecidableEq Tweak] {m S : ℕ}
    (t0 t1 : Tweak) (x0 : BitString m)
    (hS : Fintype.card (BitString m → BitString m) ≤ 2 ^ S) :
    ((2 : ℝ) ^ m / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (2 : ℝ) ^ m) ^ Fintype.card K) ≤
      Pr[saltedXexRealGame (Salt := Unit) 2
        (unsaltedTweakableTableAdversary (K := K) t0 t1 x0 hS)] := by
  classical
  have hrun (H : TweakableDomain Unit K Tweak m → BitString m) :
      Pr[(saltedXexRealExp 2 ((unsaltedTweakableTableAdversary (K := K) t0 t1 x0 hS).online
        ((unsaltedTweakableTableAdversary (K := K) t0 t1 x0 hS).preprocess H))).run
        fun x => pure (H x)] =
        (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
          if tweakableEval H () k t1 x0 =
              unsaltedTable t0 t1 x0 H (tweakableEval H () k t0 x0) then (1 : ℝ) else 0 := by
    unfold saltedXexRealExp
    simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
      one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, ← Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    unfold saltedXexRealLoop unsaltedTweakableTableAdversary
    simp only [run_bind, pure_bind, run_tweakableEvalM]
    unfold saltedXexRealLoop
    simp only [run_bind, pure_bind, run_tweakableEvalM]
    unfold saltedXexRealLoop
    simp only [run_pure, pure_bind]
    rw [Function.leftInverse_invFun (tableEmb hS).injective (unsaltedTable t0 t1 x0 H)]
    by_cases h : tweakableEval H () k t1 x0 =
        unsaltedTable t0 t1 x0 H (tweakableEval H () k t0 x0) <;> simp [h]
  have hexp_img :
      ∑ H : TweakableDomain Unit K Tweak m → BitString m,
        (uniformOracle (TweakableDomain Unit K Tweak m) (BitString m) H).toReal *
          ((Finset.univ.image fun k : K => tweakableEval H () k t0 x0).card : ℝ) =
      (2 : ℝ) ^ m * (1 - (1 - 1 / (2 : ℝ) ^ m) ^ Fintype.card K) := by
    simp_rw [show ∀ H, ((Finset.univ.image fun k : K => tweakableEval H () k t0 x0).card : ℝ) =
        ∑ y0 : BitString m, if ∃ k : K, tweakableEval H () k t0 x0 = y0 then (1 : ℝ) else 0
      from fun _ => by simp, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [prob_exists_key_eval_eq t0 x0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp [BitString]
  rw [saltedXexRealGame, airomGame, Probability.PMF.bind_apply_toReal]
  simp_rw [hrun]
  rw [show ((2 : ℝ) ^ m / (Fintype.card K : ℝ)) *
      (1 - (1 - 1 / (2 : ℝ) ^ m) ^ Fintype.card K) =
      (Fintype.card K : ℝ)⁻¹ * ∑ H,
        (uniformOracle (TweakableDomain Unit K Tweak m) (BitString m) H).toReal *
          ((Finset.univ.image fun k : K => tweakableEval H () k t0 x0).card : ℝ) by
        rw [hexp_img]
        ring, Finset.mul_sum]
  exact Finset.sum_le_sum fun H _ => by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (image_card_le_sum_extend (fun k : K => tweakableEval H () k t0 x0)
          (fun k _ => tweakableEval H () k t1 x0) (fun _ => 0)) (by positivity))
      ENNReal.toReal_nonneg

private theorem ideal_unsaltedTable_eq {K Tweak : Type}
    [Fintype K] [DecidableEq K] [Fintype Tweak] [DecidableEq Tweak] {m S : ℕ}
    {t0 t1 : Tweak} (hne : t0 ≠ t1) (x0 : BitString m)
    (hS : Fintype.card (BitString m → BitString m) ≤ 2 ^ S) :
    Pr[saltedXexIdealGame (Salt := Unit) 2
      (unsaltedTweakableTableAdversary (K := K) t0 t1 x0 hS)] = 1 / (2 : ℝ) ^ m := by
  have hperH (H : TweakableDomain Unit K Tweak m → BitString m) :
      Pr[(saltedXexIdealExp 2 ((unsaltedTweakableTableAdversary (K := K) t0 t1 x0 hS).online
        ((unsaltedTweakableTableAdversary (K := K) t0 t1 x0 hS).preprocess H))).run
        fun x => pure (H x)] = 1 / (2 : ℝ) ^ m := by
    let tbl := unsaltedTable t0 t1 x0 H
    unfold saltedXexIdealExp
    simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
      one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    have hrew : ∑ g : Tweak × BitString m → BitString m,
        ((Fintype.card (Tweak × BitString m → BitString m) : ℝ))⁻¹ *
          Pr[(saltedXexIdealLoop () g ((unsaltedTweakableTableAdversary (K := K) t0 t1 x0 hS).online
            ((unsaltedTweakableTableAdversary (K := K) t0 t1 x0 hS).preprocess H)) 2 none).run
            fun x => pure (H x)] =
        ∑ g : Tweak × BitString m → BitString m,
          (uniformOracle (Tweak × BitString m) (BitString m) g).toReal *
            (if g (t1, x0) = tbl (g (t0, x0)) then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun g _ => by
        unfold saltedXexIdealLoop unsaltedTweakableTableAdversary
        simp only [pure_bind]
        unfold saltedXexIdealLoop
        simp only [pure_bind]
        unfold saltedXexIdealLoop
        simp only [run_pure, pure_bind]
        rw [Function.leftInverse_invFun (tableEmb hS).injective tbl]
        by_cases h : g (t1, x0) = tbl (g (t0, x0)) <;> simp [uniformOracle, h]
    exact (hrew.trans
      (prob_uniformOracle_apply_eq (fun h => hne (congrArg Prod.fst h).symm) tbl)).trans
      (by simp [BitString])
  rw [saltedXexIdealGame, airomGame, Probability.PMF.bind_apply_toReal]
  simp_rw [hperH, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

/-- **Unsalted XEX Tweakable PRF Break.** Whenever `t0 != t1` and
`|BitString m -> BitString m| <= 2 ^ S`, the zero-RO-query, two-evaluation-query
`unsaltedTweakableTableAdversary` distinguishes the unsalted (`Salt = Unit`) XEX tweakable PRF
from a uniform random function with advantage at least
`(2 ^ m / |K|) * (1 - (1 - 1 / 2 ^ m) ^ |K|) - 1 / 2 ^ m`. -/
public theorem advantage_unsaltedTweakableTableAdversary_ge {K Tweak : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype Tweak] [DecidableEq Tweak] {m S : ℕ}
    {t0 t1 : Tweak} (hne : t0 ≠ t1) (x0 : BitString m)
    (hS : Fintype.card (BitString m → BitString m) ≤ 2 ^ S) :
    ((2 : ℝ) ^ m / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (2 : ℝ) ^ m) ^ Fintype.card K) - 1 / (2 : ℝ) ^ m ≤
      (Game.advantage
        (saltedXexRealGame (Salt := Unit) 2
          (unsaltedTweakableTableAdversary (K := K) t0 t1 x0 hS))
        (saltedXexIdealGame (Salt := Unit) 2
          (unsaltedTweakableTableAdversary (K := K) t0 t1 x0 hS)) : ℝ) := by
  have hr := real_unsaltedTable_ge (K := K) t0 t1 x0 hS
  have hi := ideal_unsaltedTable_eq (K := K) hne x0 hS
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hi]
  exact (show _ ≤ Pr[saltedXexRealGame (Salt := Unit) 2
      (unsaltedTweakableTableAdversary (K := K) t0 t1 x0 hS)] - 1 / (2 : ℝ) ^ m by linarith).trans
    (le_abs_self _)

/-- **Salted vs. Unsalted Tweakable PRF Separation Witness.** On `m = 3`, `K = BitString 3`,
`Tweak = Bool`, `S = 24`, `q = 2`, and `T = 0` online random-oracle queries: the unsalted
(`Salt = Unit`) XEX tweakable PRF is distinguished with advantage at least `1 / 2` by
`unsaltedTweakableTableAdversary false true 0`, whereas every `(24, 0)`-`AI-ROM` adversary against
the salted construction with `Salt = BitString 20` has advantage strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_tweakable_separation :
    (∃ (hS : Fintype.card (BitString 3 → BitString 3) ≤ 2 ^ 24),
      (unsaltedTweakableTableAdversary (K := BitString 3) false true 0 hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.advantage
        (saltedXexRealGame (Salt := Unit) 2
          (unsaltedTweakableTableAdversary (K := BitString 3) false true 0 hS))
        (saltedXexIdealGame (Salt := Unit) 2
          (unsaltedTweakableTableAdversary (K := BitString 3) false true 0 hS)) : ℝ)) ∧
    (∀ {State : Type} (A : TweakableAdv (BitString 20) (BitString 3) Bool State 24 3),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedXexRealGame 2 A) (saltedXexIdealGame 2 A) : ℝ) < 1 / 4) := by
  constructor
  · have hS : Fintype.card (BitString 3 → BitString 3) ≤ 2 ^ 24 := by simp [BitString]
    refine ⟨hS, unsaltedTweakableTableAdversary_isQueryBounded false true 0 hS, ?_⟩
    have h := advantage_unsaltedTweakableTableAdversary_ge (K := BitString 3)
      (t0 := false) (t1 := true) Bool.false_ne_true 0 hS
    have hcard : Fintype.card (BitString 3) = 8 := by simp [BitString]
    rw [hcard] at h
    exact le_trans (by norm_num) h
  · intro State A hA
    have h := airom_saltedTweakable_le (q := 2) (T := 0) (P := 2 ^ 14) (slack := 4)
      A hA (by norm_num) (by norm_num)
    have hS_card : Fintype.card (BitString 20) = 2 ^ 20 := by simp [BitString]
    have hK_card : Fintype.card (BitString 3) = 8 := by simp [BitString]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hS_card, hK_card, h2pow] at h
    have hlog := Real.log_two_lt_one
    have hch : Nat.choose 2 2 = 1 := by decide
    have ht1 : 2 * Real.log 2 * ((24 : ℝ) + 4) * (((2 + 1) * 0 + 2 * 2 : ℕ) : ℝ) /
        ((2 ^ 14 : ℕ) : ℝ) < 7 / 512 := by
      have : (((2 + 1) * 0 + 2 * 2 : ℕ) : ℝ) = 4 := by norm_num
      rw [this]
      linarith
    have hrest : ((2 ^ 14 : ℕ) : ℝ) / ((2 ^ 20 : ℝ) * 8) + (((2 + 1) * 0 : ℕ) : ℝ) / 8 +
        ((Nat.choose 2 2 : ℕ) : ℝ) / (2 : ℝ) ^ 3 + 7 / 512 + 1 / 16 < 1 / 4 := by
      rw [hch]
      norm_num
    linarith

/-! ### Non-Vacuity and Sharpness Examples -/

private example :
    (Game.advantage
      (bfromGame ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (TweakableDomain (BitString 2) (BitString 2) Bool 2) (BitString 2) 0)
        (saltedXexRealExp 1) fun (_ : TweakableInput (BitString 2) Unit 2) =>
          pure (Sum.inr true))
      (bfromGame ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (TweakableDomain (BitString 2) (BitString 2) Bool 2) (BitString 2) 0)
        (saltedXexIdealExp 1) fun (_ : TweakableInput (BitString 2) Unit 2) =>
          pure (Sum.inr true)) : ℝ) = 0 :=
  le_antisymm
    ((bfrom_saltedTweakable_le (T := 0) _ _ fun _ => .pure _ 0).trans_eq (by simp))
    (NNReal.coe_nonneg _)

private example :
    (Game.advantage
      (bfromGame ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (TweakableDomain (BitString 2) (BitString 3) Bool 3) (BitString 3) 2)
        (saltedXexRealExp 2) fun (_ : TweakableInput (BitString 2) Unit 3) =>
          pure (Sum.inr false))
      (bfromGame ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (TweakableDomain (BitString 2) (BitString 3) Bool 3) (BitString 3) 2)
        (saltedXexIdealExp 2) fun (_ : TweakableInput (BitString 2) Unit 3) =>
          pure (Sum.inr false)) : ℝ) < 1 :=
  lt_of_le_of_lt
    (bfrom_saltedTweakable_le (T := 1) _ _ fun _ => .pure _ 1)
    (by
      simp [BitString]
      norm_num)

private example :
    let A : ∀ n, TweakableAdv (BitString n) (BitString n) (BitString n) Unit (n ^ 2) n :=
      fun _ => { preprocess := fun _ => 0, online := fun _ _ => pure (Sum.inr false) }
    Negligible (fun n => Game.advantage
      (saltedXexRealGame n (A n)) (saltedXexIdealGame n (A n))) := by
  intro A
  have hid : PolynomiallyBounded (fun n => n) :=
    ⟨1, Filter.Eventually.of_forall fun n => by simp⟩
  refine negligible_airom_saltedTweakable (T := fun n => n) hid hid ?_ ?_ ?_
    A (fun n => AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ n)
  · have hgrow : ∀ᶠ n in Filter.atTop, n ^ 2 ≤ 2 ^ n := by
      filter_upwards [Filter.eventually_ge_atTop 4] with n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        nlinarith
    filter_upwards [hgrow] with n hn
    simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hn
  · exact Filter.Eventually.of_forall fun n => by simp [BitString]
  · exact Filter.Eventually.of_forall fun n => le_rfl

private def sharpnessAlg : TweakableAlg Unit Unit Bool (Option (BitString 2)) 2 := fun c =>
  match c.2 with
  | none => pure (Sum.inl ((false, 0), none))
  | some (none, y0) => pure (Sum.inl ((true, 0), some y0))
  | some (some y0, y1) => pure (Sum.inr (decide (y1 = y0)))

private theorem sharpness_inner_block_sum (mask : Bool → BitString 2) :
    ∑ block : BitString 2 → BitString 2,
      (if block (mask true) + mask true = block (mask false) + mask false
        then (1 : ℝ) else 0) = if mask true = mask false then 256 else 64 := by
  by_cases hm : mask true = mask false
  · simp [hm]
  · rw [ite_eq_right hm]
    have hcard : (Finset.univ.filter fun block : BitString 2 → BitString 2 =>
        block (mask true) + mask true = block (mask false) + mask false).card = 64 := by
      let ev : {b : BitString 2 → BitString 2 //
          b ∈ Finset.univ.filter fun block : BitString 2 → BitString 2 =>
            block (mask true) + mask true = block (mask false) + mask false} ≃
        ({x : BitString 2 // x ≠ mask true} → BitString 2) :=
        { toFun := fun b x => b.val x.val
          invFun := fun g =>
            ⟨fun x => if hx : x = mask true then
              g ⟨mask false, Ne.symm hm⟩ + mask false + mask true else g ⟨x, hx⟩, by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                simp [Ne.symm hm, BitString.add_cancel_right]⟩
          left_inv := fun ⟨b, hb⟩ => by
            have hbeq := (Finset.mem_filter.mp hb).2
            apply Subtype.ext
            funext x
            by_cases hx : x = mask true
            · subst hx
              simpa [BitString.add_cancel_right] using (congrArg (· + mask true) hbeq).symm
            · simp [hx]
          right_inv := fun g => funext fun ⟨x, hx⟩ => by simp [hx] }
      rw [← Fintype.card_coe, Fintype.card_congr ev, Fintype.card_fun,
        Fintype.card_subtype_compl]
      have huniq : Fintype.card {x : BitString 2 // x = mask true} = 1 :=
        Fintype.card_unique
      rw [huniq]
      simp [BitString]
    simpa [Finset.sum_boole] using congrArg (Nat.cast (R := ℝ)) hcard

private theorem sharpness_real_eq
    (O : BitFixingOracle (TweakableDomain Unit Unit Bool 2) (BitString 2) 0)
    (hO : O.toPMF = uniformOracle (TweakableDomain Unit Unit Bool 2) (BitString 2)) :
    Pr[bfromGame O (saltedXexRealExp 2) sharpnessAlg] = 7 / 16 := by
  have hr : Pr[bfromGame O (saltedXexRealExp 2) sharpnessAlg] =
      ∑ H, (uniformOracle (TweakableDomain Unit Unit Bool 2) (BitString 2) H).toReal *
        (if tweakableEval H () () true 0 = tweakableEval H () () false 0 then 1 else 0) := by
    rw [bfromGame, hO, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    refine Finset.sum_congr rfl fun H _ => congrArg _ ?_
    unfold saltedXexRealExp saltedXexRealLoop sharpnessAlg
    simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one,
      inv_one, one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      pure_bind, run_tweakableEvalM]
    unfold saltedXexRealLoop
    simp only [run_bind, pure_bind, run_tweakableEvalM]
    unfold saltedXexRealLoop
    simp only [run_pure, pure_bind]
    by_cases h : tweakableEval H () () true 0 = tweakableEval H () () false 0 <;> simp [h]
  rw [hr]
  let e0 : (TweakableDomain Unit Unit Bool 2 → BitString 2) ≃
      (Bool ⊕ BitString 2 → BitString 2) :=
    Equiv.arrowCongr ⟨fun ⟨_, _, u⟩ => u, fun u => ((), (), u),
      fun ⟨⟨⟩, ⟨⟩, _⟩ => rfl, fun _ => rfl⟩ (Equiv.refl _)
  let e := (Equiv.sumArrowEquivProdArrow Bool (BitString 2) (BitString 2)).symm
  have hpe : (PMF.uniformOfFintype ((Bool → BitString 2) × (BitString 2 → BitString 2))).map
      (e.trans e0.symm) = uniformOracle (TweakableDomain Unit Unit Bool 2) (BitString 2) := by
    simpa [uniformOracle] using Probability.PMF.uniformOfFintype_map_equiv (e.trans e0.symm)
  rw [← hpe, Probability.PMF.sum_map_mul, Fintype.sum_prod_type]
  simp only [Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool, BitString, Fintype.card_fin]
  simp_rw [← Finset.mul_sum]
  have hmask_sum : ∑ mask : Bool → BitString 2,
      (if mask true = mask false then (256 : ℝ) else 64) = 1792 := by
    have hcnt : (Finset.univ.filter fun mask : Bool → BitString 2 =>
        mask true = mask false).card = 4 := by decide
    rw [show ∑ mask : Bool → BitString 2, (if mask true = mask false then (256 : ℝ) else 64) =
        ∑ mask : Bool → BitString 2, ((64 : ℝ) + if mask true = mask false then 192 else 0) from
      Finset.sum_congr rfl fun mask _ => by split_ifs <;> norm_num,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, hcnt]
    simp [BitString]
    norm_num
  simp_rw [show ∀ mask, ∑ block : BitString 2 → BitString 2,
        (if tweakableEval ((e.trans e0.symm) (mask, block)) () () true 0 =
          tweakableEval ((e.trans e0.symm) (mask, block)) () () false 0 then (1 : ℝ) else 0) =
      if mask true = mask false then 256 else 64 from fun mask => by
        simpa [tweakableEval, e0, e] using sharpness_inner_block_sum mask]
  rw [hmask_sum]
  norm_num

private theorem sharpness_ideal_eq
    (O : BitFixingOracle (TweakableDomain Unit Unit Bool 2) (BitString 2) 0)
    (hO : O.toPMF = uniformOracle (TweakableDomain Unit Unit Bool 2) (BitString 2)) :
    Pr[bfromGame O (saltedXexIdealExp 2) sharpnessAlg] = 1 / 4 := by
  have hi : Pr[bfromGame O (saltedXexIdealExp 2) sharpnessAlg] =
      ∑ g : Bool × BitString 2 → BitString 2,
        (uniformOracle (Bool × BitString 2) (BitString 2) g).toReal *
          (if g (true, 0) = g (false, 0) then 1 else 0) := by
    rw [bfromGame, hO, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    have hH (H : TweakableDomain Unit Unit Bool 2 → BitString 2) :
        Pr[(saltedXexIdealExp 2 sharpnessAlg).run fun x => pure (H x)] =
          ∑ g : Bool × BitString 2 → BitString 2,
            (uniformOracle (Bool × BitString 2) (BitString 2) g).toReal *
              (if g (true, 0) = g (false, 0) then 1 else 0) := by
      unfold saltedXexIdealExp saltedXexIdealLoop sharpnessAlg
      simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
        Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one,
        inv_one, one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
        pure_bind]
      unfold saltedXexIdealLoop
      simp only [pure_bind]
      unfold saltedXexIdealLoop
      simp only [run_pure, pure_bind]
      exact Finset.sum_congr rfl fun g _ => by
        by_cases h : g (true, 0) = g (false, 0) <;> simp [uniformOracle, h]
    simp_rw [hH, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
  rw [hi]
  have h := prob_uniformOracle_apply_eq (D := Bool × BitString 2) (R := BitString 2)
    (p := (true, 0)) (q := (false, 0)) (by decide) id
  simpa [BitString] using h.trans (by norm_num)

private example :
    let O : BitFixingOracle (TweakableDomain Unit Unit Bool 2) (BitString 2) 0 :=
      ⟨∅, le_rfl, fun _ => 0⟩
    (3 / 16 : ℝ) ≤ (Game.advantage (bfromGame O (saltedXexRealExp 2) sharpnessAlg)
      (bfromGame O (saltedXexIdealExp 2) sharpnessAlg) : ℝ) ∧
    (Game.advantage (bfromGame O (saltedXexRealExp 2) sharpnessAlg)
      (bfromGame O (saltedXexIdealExp 2) sharpnessAlg) : ℝ) ≤ 1 / 4 := by
  intro O
  have hO : O.toPMF = uniformOracle (TweakableDomain Unit Unit Bool 2) (BitString 2) := by
    simpa [Function.extend_id, PMF.bind_const] using
      (O.toPMF_bind_bind_extend (e := id) Function.injective_id (by simp [O]) PMF.pure).symm
  constructor
  · rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
      sharpness_real_eq O hO, sharpness_ideal_eq O hO]
    norm_num
  · exact (bfrom_saltedTweakable_le (T := 0) O sharpnessAlg fun _ => by
      dsimp only [sharpnessAlg]
      split <;> exact OracleComp.IsCostBounded.pure _ 0).trans_eq (by
        simp
        norm_num)

end Cslib.Crypto.AIROM.SaltedTweakable
