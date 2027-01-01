/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedFeistel.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedFeistel.Engine
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith

/-!
# Unsalted preprocessing attack and salted-vs-unsalted separation for 3-round Feistel

This module gives a zero-RO-query, one-block-query preprocessing adversary against the unsalted
(`Salt = Unit`) 3-round Luby-Rackoff Feistel cipher `saltedFeistel3`. When the advice budget `S`
satisfies `2 ^ (2 * m) <= S`, preprocessing stores the indicator table of the image
`{c : Block m | exists k : K, saltedFeistel3 H () k p0 = c}` for a fixed plaintext `p0`. Online,
the adversary queries `p0` and outputs whether the ciphertext belongs to the table:

* Against the real keyed permutation `saltedFeistel3 H () k`, acceptance probability is `1`.
* Against a uniform permutation `pi`, `pi p0` is uniform on `Block m` (via
  `Cslib.RandomPermutation.uniformPerm_map_apply_eq_uniform`), so acceptance probability is at most
  `|K| / 2 ^ (2 * m)`.

This yields distinguishing advantage at least `1 - |K| / 2 ^ (2 * m)`, separating unsalted and
salted 3-round Feistel at concrete parameters `m = 2`, `K = BitString 2`, `S = 16`, `q = 1`,
`T = 0`, `Salt = BitString 16` (`>= 3 / 4` unsalted vs `< 1 / 4` salted).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedFeistel.unsaltedFeistelTableAdversary`: zero-RO-query, one-block-query
  preprocessing adversary storing the ciphertext image table at `p0`.

## Main results

* `Cslib.Crypto.AIROM.SaltedFeistel.unsaltedFeistelTableAdversary_isQueryBounded`: the adversary
  makes zero online random-oracle queries.
* `Cslib.Crypto.AIROM.SaltedFeistel.advantage_unsaltedFeistelTableAdversary_ge`: concrete
  advantage lower bound `1 - |K| / 2 ^ (2 * m)`.
* `Cslib.Crypto.AIROM.SaltedFeistel.salted_vs_unsalted_feistel_separation`: concrete separation
  witness (`>= 3 / 4` unsalted vs `< 1 / 4` salted).
-/

namespace Cslib.Crypto.AIROM.SaltedFeistel

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

private theorem card_block (m : ℕ) : Fintype.card (Block m) = 2 ^ (2 * m) := by
  rw [Fintype.card_prod, BitString.card, ← pow_add, ← two_mul]

private noncomputable def unsaltedTableEmb (m : ℕ) {S : ℕ} (hS : 2 ^ (2 * m) ≤ S) :
    (Block m → Bool) ↪ BitString S :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_fun, Fintype.card_bool, card_block, BitString, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by omega) hS))

private noncomputable def unsaltedImagePred {K : Type} {m : ℕ} (p0 : Block m)
    (H : FeistelDomain Unit K m → BitString m) : Block m → Bool :=
  open scoped Classical in
  fun c => decide (∃ k : K, saltedFeistel3 H () k p0 = c)

/-- Zero-RO-query, one-block-query preprocessing adversary against unsalted (`Salt = Unit`)
3-round Luby-Rackoff Feistel: when `2 ^ (2 * m) <= S`, `preprocess H` records the indicator table
of `{c : Block m | exists k : K, saltedFeistel3 H () k p0 = c}`. Online, the adversary queries
`p0` and accepts iff the returned ciphertext lies in that table. -/
public noncomputable def unsaltedFeistelTableAdversary {K : Type} {m S : ℕ}
    (p0 : Block m) (hS : 2 ^ (2 * m) ≤ S) :
    AIROMAdversary (FeistelDomain Unit K m) (BitString m) S
      (Unit × Option (Unit × Block m)) ((Block m × Unit) ⊕ Bool) where
  preprocess H := unsaltedTableEmb m hS (unsaltedImagePred p0 H)
  online σ c :=
    match c.2 with
    | none => pure (Sum.inl (p0, ()))
    | some (_, c0) => pure (Sum.inr (Function.invFun (unsaltedTableEmb m hS) σ c0))

/-- `unsaltedFeistelTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem unsaltedFeistelTableAdversary_isQueryBounded {K : Type} {m S : ℕ}
    (p0 : Block m) (hS : 2 ^ (2 * m) ≤ S) :
    (unsaltedFeistelTableAdversary (K := K) p0 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedFeistelTableAdversary]
    split <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem real_prob_unsaltedFeistelTableAdversary {K : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] {m S : ℕ}
    (p0 : Block m) (hS : 2 ^ (2 * m) ≤ S) :
    Pr[saltedFeistelRealGame (Salt := Unit) 1 (unsaltedFeistelTableAdversary (K := K) p0 hS)] =
      1 := by
  classical
  have hrun (H : FeistelDomain Unit K m → BitString m) (k : K) :
      Pr[(saltedFeistelRealLoop () k
        ((unsaltedFeistelTableAdversary (K := K) p0 hS).online
          ((unsaltedFeistelTableAdversary (K := K) p0 hS).preprocess H)) 1 none).run
        fun x => pure (H x)] = 1 := by
    unfold saltedFeistelRealLoop unsaltedFeistelTableAdversary
    dsimp only
    simp only [run_bind, run_saltedFeistelQuery, pure_bind]
    unfold saltedFeistelRealLoop
    rw [Function.leftInverse_invFun (unsaltedTableEmb m hS).injective (unsaltedImagePred p0 H)]
    have hhit : unsaltedImagePred p0 H (saltedFeistel3 H () k p0) = true := by
      simp [unsaltedImagePred, exists_apply_eq_apply]
    simp [hhit]
  rw [saltedFeistelRealGame, airomGame, Probability.PMF.bind_apply_toReal]
  have houter (H : FeistelDomain Unit K m → BitString m) :
      Pr[(saltedFeistelRealExp 1
        ((unsaltedFeistelTableAdversary (K := K) p0 hS).online
          ((unsaltedFeistelTableAdversary (K := K) p0 hS).preprocess H))).run
        fun x => pure (H x)] = 1 := by
    unfold saltedFeistelRealExp
    simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
      one_mul, Finset.univ_unique, PUnit.default_eq_unit, hrun H,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [Finset.card_singleton, Nat.cast_one, one_mul, mul_one]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr (Fintype.card_ne_zero (α := K)))
  simp_rw [houter, mul_one]
  exact Probability.PMF.sum_toReal _

private theorem ideal_prob_unsaltedFeistelTableAdversary_le {K : Type}
    [Fintype K] [DecidableEq K] {m S : ℕ}
    (p0 : Block m) (hS : 2 ^ (2 * m) ≤ S) :
    Pr[saltedFeistelIdealGame (Salt := Unit) 1 (unsaltedFeistelTableAdversary (K := K) p0 hS)] ≤
      (Fintype.card K : ℝ) / (2 : ℝ) ^ (2 * m) := by
  classical
  have hrun (H : FeistelDomain Unit K m → BitString m) (pi : Equiv.Perm (Block m)) :
      Pr[(saltedFeistelIdealLoop () pi
        ((unsaltedFeistelTableAdversary (K := K) p0 hS).online
          ((unsaltedFeistelTableAdversary (K := K) p0 hS).preprocess H)) 1 none).run
        fun x => pure (H x)] =
        if unsaltedImagePred p0 H (pi p0) = true then (1 : ℝ) else 0 := by
    unfold saltedFeistelIdealLoop unsaltedFeistelTableAdversary
    dsimp only
    simp only [pure_bind]
    unfold saltedFeistelIdealLoop
    rw [Function.leftInverse_invFun (unsaltedTableEmb m hS).injective (unsaltedImagePred p0 H)]
    cases hc : unsaltedImagePred p0 H (pi p0) <;> simp [hc]
  have houter (H : FeistelDomain Unit K m → BitString m) :
      Pr[(saltedFeistelIdealExp 1
        ((unsaltedFeistelTableAdversary (K := K) p0 hS).online
          ((unsaltedFeistelTableAdversary (K := K) p0 hS).preprocess H))).run
        fun x => pure (H x)] ≤ (Fintype.card K : ℝ) / (2 : ℝ) ^ (2 * m) := by
    have heq :
        Pr[(saltedFeistelIdealExp 1
          ((unsaltedFeistelTableAdversary (K := K) p0 hS).online
            ((unsaltedFeistelTableAdversary (K := K) p0 hS).preprocess H))).run
          fun x => pure (H x)] =
        (Fintype.card (Block m) : ℝ)⁻¹ *
          ((Finset.univ.filter fun c : Block m => unsaltedImagePred p0 H c = true).card : ℝ) := by
      unfold saltedFeistelIdealExp
      simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
        Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hrun H]
      rw [← Cslib.Probability.PMF.sum_map_mul
        (PMF.uniformOfFintype (Equiv.Perm (Block m))) (fun pi => pi p0)
        (fun c => if unsaltedImagePred p0 H c = true then (1 : ℝ) else 0),
        Cslib.RandomPermutation.uniformPerm_map_apply_eq_uniform p0]
      simp only [Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one,
        inv_one, one_mul, ← Finset.mul_sum, Finset.sum_boole]
    have hcard_le :
        (Finset.univ.filter fun c : Block m => unsaltedImagePred p0 H c = true).card ≤
          Fintype.card K := by
      refine (Finset.card_le_card (t := Finset.univ.image fun k : K =>
        saltedFeistel3 H () k p0) fun c hc => ?_).trans Finset.card_image_le
      simpa [unsaltedImagePred] using (Finset.mem_filter.mp hc).2
    rw [heq, card_block, Nat.cast_pow, Nat.cast_ofNat, inv_mul_eq_div]
    gcongr
  rw [saltedFeistelIdealGame, airomGame, Probability.PMF.bind_apply_toReal]
  exact (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (houter H)
    ENNReal.toReal_nonneg).trans_eq (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])

/-- **Unsalted 3-Round Feistel Fixed-Advice Break.** Whenever `2 ^ (2 * m) <= S`, the
zero-RO-query, one-block-query `unsaltedFeistelTableAdversary` distinguishes unsalted
(`Salt = Unit`) 3-round Luby-Rackoff Feistel from a uniform permutation with advantage at least
`1 - |K| / 2 ^ (2 * m)`. -/
public theorem advantage_unsaltedFeistelTableAdversary_ge {K : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] {m S : ℕ}
    (p0 : Block m) (hS : 2 ^ (2 * m) ≤ S) :
    1 - (Fintype.card K : ℝ) / (2 : ℝ) ^ (2 * m) ≤
      (Game.advantage
        (saltedFeistelRealGame (Salt := Unit) 1 (unsaltedFeistelTableAdversary (K := K) p0 hS))
        (saltedFeistelIdealGame (Salt := Unit) 1
          (unsaltedFeistelTableAdversary (K := K) p0 hS)) : ℝ) := by
  have hr := real_prob_unsaltedFeistelTableAdversary (K := K) p0 hS
  have hi := ideal_prob_unsaltedFeistelTableAdversary_le (K := K) p0 hS
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hr]
  exact (show 1 - (Fintype.card K : ℝ) / (2 : ℝ) ^ (2 * m) ≤ 1 - _ by linarith).trans
    (le_abs_self _)

/-- **Salted vs. Unsalted 3-Round Feistel Separation Witness.** On `m = 2`, `K = BitString 2`,
`S = 16`, `q = 1`, and `T = 0` online random-oracle queries: the unsalted (`Salt = Unit`) cipher is
distinguished with advantage at least `3 / 4` by `unsaltedFeistelTableAdversary (0, 0)`, whereas
every `(16, 0)`-`AI-ROM` adversary against the salted cipher with `Salt = BitString 16` has
distinguishing advantage strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_feistel_separation :
    (∃ (hS : 2 ^ (2 * 2) ≤ 16),
      (unsaltedFeistelTableAdversary (K := BitString 2) (0, 0) hS).IsQueryBounded 0 ∧
      (3 / 4 : ℝ) ≤ (Game.advantage
        (saltedFeistelRealGame (Salt := Unit) 1
          (unsaltedFeistelTableAdversary (K := BitString 2) (0, 0) hS))
        (saltedFeistelIdealGame (Salt := Unit) 1
          (unsaltedFeistelTableAdversary (K := BitString 2) (0, 0) hS)) : ℝ)) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (FeistelDomain (BitString 16) (BitString 2) 2) (BitString 2) 16
        (BitString 16 × Option (State × Block 2)) ((Block 2 × State) ⊕ Bool)),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedFeistelRealGame 1 A) (saltedFeistelIdealGame 1 A) : ℝ) < 1 / 4) := by
  constructor
  · have hS : 2 ^ (2 * 2) ≤ 16 := by decide
    refine ⟨hS, unsaltedFeistelTableAdversary_isQueryBounded (0, 0) hS, ?_⟩
    have h := advantage_unsaltedFeistelTableAdversary_ge (K := BitString 2) (m := 2) (0, 0) hS
    have hK : Fintype.card (BitString 2) = 4 := by simp [BitString]
    rw [hK] at h
    exact le_trans (by norm_num) h
  · intro State A hA
    have h := airom_saltedFeistel_le_balanced (q := 1) (T := 0) (slack := 4)
      A hA (by norm_num)
    have hsqrt : 3 * Real.sqrt (60 / 262144) ≤ 1 / 10 := by
      have h9 : Real.sqrt 9 = 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      calc 3 * Real.sqrt (60 / 262144)
          = Real.sqrt (9 * (60 / 262144)) := by rw [Real.sqrt_mul (by norm_num), h9]
        _ ≤ 1 / 10 := Real.sqrt_le_iff.mpr (by norm_num)
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    have hcard16 : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
    have hcard2 : Fintype.card (BitString 2) = 2 ^ 2 := by simp [BitString]
    rw [hcard16, hcard2, h2pow, show Nat.choose 1 2 = 0 from rfl] at h
    rw [show ((16 : ℕ) : ℝ) = 16 by norm_num,
      show ((1 + 1) * 0 + 3 * 1 : ℕ) = 3 from rfl,
      show ((1 + 1) * 0 : ℕ) = 0 from rfl,
      show ((2 ^ 16 : ℕ) : ℝ) = 65536 by norm_num,
      show ((2 ^ 2 : ℕ) : ℝ) = 4 by norm_num,
      show ((3 : ℕ) : ℝ) = 3 by norm_num,
      show ((0 : ℕ) : ℝ) = 0 by norm_num] at h
    rw [show ((16 : ℝ) + 4) * 3 / (65536 * 4) = 60 / 262144 by norm_num] at h
    have htail : 1 / ((65536 : ℝ) * 4) + 1 / 16 < 1 / 4 - 1 / 10 := by norm_num
    rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability] at h ⊢
    linarith

end Cslib.Crypto.AIROM.SaltedFeistel
