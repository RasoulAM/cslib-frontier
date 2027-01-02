/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedGGM.Engine
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unsalted GGM Preprocessing Break and Salted-vs-Unsalted Separation

This module gives a zero-random-oracle-query, two-PRF-query preprocessing distinguisher against the
unsalted (`Salt = Unit`) depth-`d` GGM tree PRF (`d >= 1`). When `|Seed| * |Seed| <= S`, the
offline preprocessing stores the Boolean membership table of pairs
`(ggmEval H () k x0, ggmEval H () k x1)` for two distinct inputs `x0 != x1`. Online, it queries
`x0` and `x1` and checks membership in the table, achieving advantage at least `1 - 1 / |Seed|`
with zero random-oracle queries.

We combine this lower bound with `airom_saltedGgm_sqrt_le` to obtain a concrete separation witness
at `d = 1`, `Seed = BitString 6`, `Salt = BitString 32`, `S = 4096`, `q = 2`, `T = 0`, together
with closed non-vacuity and sharpness examples.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedGGM.unsaltedGgmTableAdversary`: zero-RO-query, two-PRF-query
  preprocessing distinguisher against the unsalted (`Salt = Unit`) depth-`d` GGM tree.

## Main results

* `Cslib.Crypto.AIROM.SaltedGGM.isQueryBounded_unsaltedGgmTableAdversary`: zero online RO queries.
* `Cslib.Crypto.AIROM.SaltedGGM.advantage_unsaltedGgmTableAdversary_ge`: distinguishing advantage
  lower bound `1 - 1 / |Seed|` whenever `1 <= d` and `|Seed| * |Seed| <= S`.
* `Cslib.Crypto.AIROM.SaltedGGM.salted_vs_unsalted_ggm_separation`: concrete separation witness
  (`>= 1 / 2` unsalted vs `< 1 / 4` salted).
-/

namespace Cslib.Crypto.AIROM.SaltedGGM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Unsalted Two-Query Table Distinguisher -/

private noncomputable def unsaltedPairEmb {Seed : Type} [Fintype Seed]
    {S : ℕ} (hS : Fintype.card Seed * Fintype.card Seed ≤ S) :
    (Seed × Seed → Bool) ↪ BitString S :=
  letI := Classical.decEq Seed
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_prod]
    simpa [BitString] using Nat.pow_le_pow_right two_pos hS))

private noncomputable def unsaltedGgmTable {Seed : Type} (d : ℕ)
    (H : Unit × Bool × Seed → Seed) : Seed × Seed → Bool :=
  open scoped Classical in
  let x0 : BitString d := fun _ => false
  let x1 : BitString d := fun _ => true
  fun p => decide (∃ k : Seed, ggmEval H () k x0 = p.1 ∧ ggmEval H () k x1 = p.2)

/-- Zero-RO-query, two-PRF-query preprocessing distinguisher against the unsalted (`Salt = Unit`)
depth-`d` GGM tree PRF: stores the Boolean image predicate of
`k |-> (ggmEval H () k 0^d, ggmEval H () k 1^d)` in `S >= |Seed| * |Seed|` advice bits. -/
public noncomputable def unsaltedGgmTableAdversary {Seed : Type} [Fintype Seed] {d S : ℕ}
    (hS : Fintype.card Seed * Fintype.card Seed ≤ S) :
    AIROMAdversary (Unit × Bool × Seed) Seed S
      (Unit × Option (Option Seed × Seed)) ((BitString d × Option Seed) ⊕ Bool) where
  preprocess H := unsaltedPairEmb hS (unsaltedGgmTable d H)
  online σ c :=
    match c.2 with
    | none => pure (Sum.inl (fun _ => false, none))
    | some (none, y0) => pure (Sum.inl (fun _ => true, some y0))
    | some (some y0, y1) => pure (Sum.inr (Function.invFun (unsaltedPairEmb hS) σ (y0, y1)))

/-- `unsaltedGgmTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedGgmTableAdversary {Seed : Type}
    [Fintype Seed] {d S : ℕ}
    (hS : Fintype.card Seed * Fintype.card Seed ≤ S) :
    (unsaltedGgmTableAdversary (d := d) hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedGgmTableAdversary]
    rcases c with ⟨_, _ | ⟨_ | _, _⟩⟩ <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem prob_unsaltedReal_eq_one {Seed : Type}
    [Fintype Seed] [Nonempty Seed] [DecidableEq Seed] {d S : ℕ}
    (hS : Fintype.card Seed * Fintype.card Seed ≤ S) :
    Pr[saltedGgmRealGame d 2 (unsaltedGgmTableAdversary (d := d) hS)] = 1 := by
  classical
  have hrun (H : Unit × Bool × Seed → Seed) (k : Seed) :
      Pr[(saltedGgmLoop () (ggmEvalM () k)
          ((unsaltedGgmTableAdversary (d := d) hS).online
            ((unsaltedGgmTableAdversary (d := d) hS).preprocess H)) 2 none).run
          fun x => pure (H x)] = 1 := by
    have hmem : unsaltedGgmTable d H
        (ggmEval H () k (fun _ : Fin d => false), ggmEval H () k (fun _ : Fin d => true)) =
        true := by
      simp only [unsaltedGgmTable, decide_eq_true_eq]
      exact ⟨k, rfl, rfl⟩
    simp only [saltedGgmLoop, unsaltedGgmTableAdversary, run_bind, run_ggmEvalM, pure_bind,
      run_pure, ProbComp.eval_pure, PMF.pure_apply]
    rw [Function.leftInverse_invFun (unsaltedPairEmb hS).injective (unsaltedGgmTable d H), hmem]
    simp
  have hinner (H : Unit × Bool × Seed → Seed) :
      Pr[(saltedGgmRealExp d 2 ((unsaltedGgmTableAdversary (d := d) hS).online
          ((unsaltedGgmTableAdversary (d := d) hS).preprocess H))).run
        fun x => pure (H x)] = 1 := by
    simp only [saltedGgmRealExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique,
      Nat.cast_one, inv_one, one_mul, Finset.univ_unique, PUnit.default_eq_unit,
      hrun H, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.card_singleton]
    simp
  rw [saltedGgmRealGame, airomGame, Probability.PMF.bind_apply_toReal]
  simp_rw [hinner, mul_one]
  exact Probability.PMF.sum_toReal _

private theorem uniform_pair_law {Seed : Type} [Fintype Seed] [Nonempty Seed]
    {d : ℕ} (hd : 1 ≤ d) :
    (PMF.uniformOfFintype (BitString d → Seed)).map
      (fun f => (f (fun _ => false), f (fun _ => true))) =
      PMF.uniformOfFintype (Seed × Seed) := by
  let emb : Bool ↪ BitString d := ⟨fun b _ => b, fun _ _ h => congrFun h ⟨0, hd⟩⟩
  let e : (Bool → Seed) ≃ Seed × Seed :=
    { toFun := fun g => (g false, g true)
      invFun := fun p b => if b then p.2 else p.1
      left_inv := fun g => funext fun b => by cases b <;> rfl
      right_inv := fun _ => rfl }
  have h := congrArg (PMF.map e)
    (Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α := Seed) emb)
  rw [Probability.PMF.uniformOfFintype_map_equiv e, PMF.map_comp] at h
  exact h

private theorem eval_unsaltedIdeal_run {Seed : Type} [Fintype Seed] {d S : ℕ}
    (hS : Fintype.card Seed * Fintype.card Seed ≤ S)
    (H : Unit × Bool × Seed → Seed) (f : BitString d → Seed) :
    ProbComp.eval ((saltedGgmLoop () (fun x => pure (f x))
        ((unsaltedGgmTableAdversary (d := d) hS).online
          ((unsaltedGgmTableAdversary (d := d) hS).preprocess H)) 2 none).run
        fun x => pure (H x)) =
      PMF.pure (unsaltedGgmTable d H (f (fun _ => false), f (fun _ => true))) := by
  unfold saltedGgmLoop unsaltedGgmTableAdversary
  dsimp only
  simp only [pure_bind]
  unfold saltedGgmLoop
  simp only [pure_bind]
  unfold saltedGgmLoop
  rw [Function.leftInverse_invFun (unsaltedPairEmb hS).injective (unsaltedGgmTable d H)]
  simp only [pure_bind, run_pure, ProbComp.eval_pure]

private theorem prob_unsaltedIdeal_le {Seed : Type}
    [Fintype Seed] [Nonempty Seed] [DecidableEq Seed] {d S : ℕ} (hd : 1 ≤ d)
    (hS : Fintype.card Seed * Fintype.card Seed ≤ S) :
    Pr[saltedGgmIdealGame d 2 (unsaltedGgmTableAdversary (d := d) hS)] ≤
      1 / (Fintype.card Seed : ℝ) := by
  classical
  have hSeed_pos : (0 : ℝ) < Fintype.card Seed := by exact_mod_cast Fintype.card_pos (α := Seed)
  have hinner (H : Unit × Bool × Seed → Seed) :
      Pr[(saltedGgmIdealExp d 2 ((unsaltedGgmTableAdversary (d := d) hS).online
          ((unsaltedGgmTableAdversary (d := d) hS).preprocess H))).run fun x => pure (H x)] ≤
        1 / (Fintype.card Seed : ℝ) := by
    have hcard_img :
        ((Finset.univ.filter fun p : Seed × Seed => unsaltedGgmTable d H p = true).card : ℝ) ≤
          (Fintype.card Seed : ℝ) := by
      have hsub : (Finset.univ.filter fun p : Seed × Seed => unsaltedGgmTable d H p = true) ⊆
          Finset.univ.image fun k : Seed =>
            (ggmEval H () k ((fun _ => false) : BitString d),
              ggmEval H () k ((fun _ => true) : BitString d)) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, unsaltedGgmTable,
          decide_eq_true_eq] at hp
        obtain ⟨k, h0, h1⟩ := hp
        exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, Prod.ext h0 h1⟩
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    unfold saltedGgmIdealExp
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    have heq : (PMF.uniformOfFintype Unit).bind (fun u =>
        (PMF.uniformOfFintype (BitString d → Seed)).bind fun f =>
          ProbComp.eval ((saltedGgmLoop u (fun x => pure (f x))
            ((unsaltedGgmTableAdversary (d := d) hS).online
              ((unsaltedGgmTableAdversary (d := d) hS).preprocess H)) 2 none).run
            fun x => pure (H x))) =
        (PMF.uniformOfFintype (Seed × Seed)).bind fun p =>
          PMF.pure (unsaltedGgmTable d H p) := by
      simp_rw [PUnit.eq_punit _, eval_unsaltedIdeal_run hS H]
      rw [PMF.bind_const, ← uniform_pair_law (Seed := Seed) hd, PMF.bind_map]
      rfl
    rw [heq, Probability.PMF.uniformOfFintype_bind_apply_toReal]
    have hsum : ∑ p : Seed × Seed, ((PMF.pure (unsaltedGgmTable d H p)) true).toReal =
        ((Finset.univ.filter fun p : Seed × Seed => unsaltedGgmTable d H p = true).card : ℝ) := by
      simp [PMF.pure_apply, apply_ite ENNReal.toReal]
    rw [hsum, Fintype.card_prod, Nat.cast_mul]
    exact (div_le_div_of_nonneg_right hcard_img (by positivity)).trans_eq
      (by field_simp [hSeed_pos.ne'])
  rw [saltedGgmIdealGame, airomGame, Probability.PMF.bind_apply_toReal]
  exact (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (hinner H)
    ENNReal.toReal_nonneg).trans_eq (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])

/-- **Unsalted GGM Fixed-Advice Break.** For any depth `1 <= d` and advice `|Seed| * |Seed| <= S`,
the zero-RO-query, two-PRF-query `unsaltedGgmTableAdversary` distinguishes the unsalted
(`Salt = Unit`) GGM tree PRF from a uniform random function with advantage at least
`1 - 1 / |Seed|`. -/
public theorem advantage_unsaltedGgmTableAdversary_ge {Seed : Type}
    [Fintype Seed] [Nonempty Seed] [DecidableEq Seed] {d S : ℕ} (hd : 1 ≤ d)
    (hS : Fintype.card Seed * Fintype.card Seed ≤ S) :
    1 - 1 / (Fintype.card Seed : ℝ) ≤
      (Game.advantage (saltedGgmRealGame (Salt := Unit) d 2 (unsaltedGgmTableAdversary hS))
        (saltedGgmIdealGame (Salt := Unit) d 2 (unsaltedGgmTableAdversary hS)) : ℝ) := by
  have hr := prob_unsaltedReal_eq_one (d := d) hS
  have hi := prob_unsaltedIdeal_le hd hS
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hr]
  have hle : 1 - Pr[saltedGgmIdealGame (Salt := Unit) d 2 (unsaltedGgmTableAdversary hS)] ≤
      |1 - Pr[saltedGgmIdealGame (Salt := Unit) d 2 (unsaltedGgmTableAdversary hS)]| :=
    le_abs_self _
  linarith

/-- **Salted vs. Unsalted GGM Separation Witness.** At depth `d = 1`, `Seed = BitString 6`,
`S = 4096`, `q = 2`, and `T = 0` online random-oracle queries: the unsalted (`Salt = Unit`)
zero-query distinguisher achieves advantage at least `1 / 2` (in fact `>= 63 / 64`), whereas every
`(4096, 0)`-`AI-ROM` adversary against the salted GGM tree with `Salt = BitString 32` has
distinguishing advantage strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_ggm_separation :
    (∃ (hS : Fintype.card (BitString 6) * Fintype.card (BitString 6) ≤ 4096),
      (unsaltedGgmTableAdversary (d := 1) hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.advantage
        (saltedGgmRealGame (Salt := Unit) 1 2 (unsaltedGgmTableAdversary hS))
        (saltedGgmIdealGame (Salt := Unit) 1 2 (unsaltedGgmTableAdversary hS)) : ℝ)) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (BitString 32 × Bool × BitString 6) (BitString 6) 4096
        (BitString 32 × Option (State × BitString 6)) ((BitString 1 × State) ⊕ Bool)),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedGgmRealGame 1 2 A) (saltedGgmIdealGame 1 2 A) : ℝ) < 1 / 4) := by
  constructor
  · have hS : Fintype.card (BitString 6) * Fintype.card (BitString 6) ≤ 4096 := by
      simp [BitString]
    refine ⟨hS, isQueryBounded_unsaltedGgmTableAdversary hS, ?_⟩
    have h := advantage_unsaltedGgmTableAdversary_ge (d := 1) (le_refl 1) hS
    have hcard : Fintype.card (BitString 6) = 64 := by simp [BitString]
    rw [hcard] at h
    linarith
  · intro State A hA
    have h := airom_saltedGgm_sqrt_le (d := 1) (q := 2) (T := 0) (slack := 6) A hA (by norm_num)
    have hSalt : Fintype.card (BitString 32) = 2 ^ 32 := by simp [BitString]
    have hSeed : Fintype.card (BitString 6) = 64 := by simp [BitString]
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    have h2pow : (2 : ℝ) ^ (-(6 : ℝ)) = 1 / 64 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hSalt, hSeed, h2pow] at h
    have hrad : 2 * Real.log 2 * ((4096 : ℝ) + 6) * (((2 + 1) * 0 + 2 * 1 : ℕ) : ℝ) *
        ((2 * 1 : ℕ) : ℝ) / ((2 ^ 32 : ℝ) * 64) ≤ (1 / 64 : ℝ) ^ 2 := by
      have : 2 * Real.log 2 * ((4096 : ℝ) + 6) * 2 * 2 / ((2 ^ 32 : ℝ) * 64) ≤
          2 * 1 * 4102 * 2 * 2 / ((2 ^ 32 : ℝ) * 64) := by
        gcongr
        norm_num
      norm_num at this ⊢
      exact this.trans (by norm_num)
    have hsq : 2 * Real.sqrt (2 * Real.log 2 * ((4096 : ℝ) + 6) *
        (((2 + 1) * 0 + 2 * 1 : ℕ) : ℝ) * ((2 * 1 : ℕ) : ℝ) / ((2 ^ 32 : ℝ) * 64)) ≤
        2 * (1 / 64) :=
      mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq (by norm_num))) zero_le_two
    have hval : (2 * 1 * ((2 + 1) * 0 + 2 * (1 + 1)) : ℕ) = 8 := rfl
    have h' : (Game.advantage (saltedGgmRealGame 1 2 A) (saltedGgmIdealGame 1 2 A) : ℝ) ≤
        2 * (1 / 64) + 2 / ((2 ^ 32 : ℝ) * 64) + 8 / 64 + 1 / 64 := by
      have h1 : (2 * 1 : ℕ) = 2 := rfl
      have h2 : (2 + 1) * 0 + 2 * 1 = 2 := rfl
      rw [hval] at h
      rw [h1, h2] at h hsq
      simp only [Nat.cast_pow, Nat.cast_ofNat] at h hsq
      exact h.trans (by linarith)
    linarith

/-! ### Non-vacuity and Edge-Case Witnesses -/

private example :
    (Game.advantage
      (bfromGame ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (Fin 4 × Bool × Fin 16) (Fin 16) 0)
        (saltedGgmRealExp (State := Unit) 1 1) fun _ => pure (Sum.inr false))
      (bfromGame ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (Fin 4 × Bool × Fin 16) (Fin 16) 0)
        (saltedGgmIdealExp (State := Unit) 1 1) fun _ => pure (Sum.inr false)) : ℝ) ≤ 1 / 8 :=
  (bfrom_saltedGgm_le _ _ fun _ => OracleComp.IsCostBounded.pure _ 0).trans_eq (by
    simp
    norm_num)

private example :
    (Game.advantage
      (saltedGgmRealGame 0 2 (State := Unit)
        ({ preprocess := fun _ => fun _ => false, online := fun _ _ => pure (Sum.inr true) } :
          AIROMAdversary (Fin 4 × Bool × Fin 4) (Fin 4) 1 _ _))
      (saltedGgmIdealGame 0 2 (State := Unit)
        ({ preprocess := fun _ => fun _ => false, online := fun _ _ => pure (Sum.inr true) } :
          AIROMAdversary (Fin 4 × Bool × Fin 4) (Fin 4) 1 _ _)) : ℝ) ≤ 1 / 2 := by
  let A : AIROMAdversary (Fin 4 × Bool × Fin 4) (Fin 4) 1
      (Fin 4 × Option (Unit × Fin 4)) ((BitString 0 × Unit) ⊕ Bool) :=
    { preprocess := fun _ => fun _ => false, online := fun _ _ => pure (Sum.inr true) }
  have h := airom_saltedGgm_sqrt_le (d := 0) (q := 2) (T := 0) (slack := 1) A
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ => OracleComp.IsCostBounded.pure _ 0) one_pos
  have h2pow : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [h2pow] at h
  simpa [A] using h

private example
    (A : ∀ n, AIROMAdversary (BitString n × Bool × BitString n) (BitString n) (2 ^ n)
      (BitString n × Option (Unit × BitString n)) ((BitString n × Unit) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded n) :
    Negligible (fun n => Game.advantage
      (saltedGgmRealGame n n (A n)) (saltedGgmIdealGame n n (A n))) := by
  refine negligible_airom_saltedGgm PolynomiallyBounded.id PolynomiallyBounded.id
    PolynomiallyBounded.id ?_ (Filter.Eventually.of_forall fun n => by simp [BitString]) A hA
  have heq : (fun n : ℕ => ((2 ^ n : ℕ) : ℝ≥0) /
      ((Fintype.card (BitString n) : ℝ≥0) * (Fintype.card (BitString n) : ℝ≥0))) =
      fun n : ℕ => ((2 : ℝ≥0) ^ n)⁻¹ := by
    funext n
    have hc : (Fintype.card (BitString n) : ℝ≥0) = (2 : ℝ≥0) ^ n := by simp [BitString]
    rw [hc, Nat.cast_pow, Nat.cast_ofNat]
    have hpos : (2 : ℝ≥0) ^ n ≠ 0 := by positivity
    field_simp [hpos]
  rw [heq]
  negligible

private example :
    (3 / 4 : ℝ) ≤ (Game.advantage
      (saltedGgmRealGame (Salt := Unit) 1 2
        (unsaltedGgmTableAdversary (Seed := Fin 4) (d := 1) (S := 16) (by decide)))
      (saltedGgmIdealGame (Salt := Unit) 1 2
        (unsaltedGgmTableAdversary (Seed := Fin 4) (d := 1) (S := 16) (by decide))) : ℝ) :=
  (advantage_unsaltedGgmTableAdversary_ge (Seed := Fin 4) (d := 1) (le_refl 1)
    (by decide)).trans_eq' (by
      simp
      norm_num)

end Cslib.Crypto.AIROM.SaltedGGM
