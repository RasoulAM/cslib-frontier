/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRatchet.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedRatchet.Engine
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unsalted Key-Ratchet Preprocessing Break and Salted-vs-Unsalted Separation

This module constructs a zero-online-query preprocessing distinguisher against the unsalted
(`Salt = Unit`) `L`-step symmetric key ratchet (`L >= 1`). Whenever `|K| * |K| <= S`, the offline
stage stores the Boolean image predicate of `c_0 |-> (k_0, c_L)` over all initial chain keys
`c_0 : K`, and the online stage checks membership of the received `(k_0, c_L)` in `S` advice bits
with zero random-oracle queries. This achieves advantage at least `1 - 1 / |K|`.

Combining this lower bound with `airom_saltedRatchet_sqrt_le` gives a concrete separation witness
at `L = 1`, `AD = Unit`, `K = BitString 6`, `Salt = BitString 32`, `S = 4096`, `T = 0`, together
with closed non-vacuity and sharpness examples (including `T >= 1` strictly below `1`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedRatchet.unsaltedRatchetTableAdversary`: zero-RO-query preprocessing
  distinguisher against the unsalted (`Salt = Unit`) `L`-step key ratchet (`L >= 1`).

## Main results

* `Cslib.Crypto.AIROM.SaltedRatchet.isQueryBounded_unsaltedRatchetTableAdversary`: zero online
  random-oracle queries.
* `Cslib.Crypto.AIROM.SaltedRatchet.advantage_unsaltedRatchetTableAdversary_ge`: distinguishing
  advantage lower bound `1 - 1 / |K|` whenever `1 <= L` and `|K| * |K| <= S`.
* `Cslib.Crypto.AIROM.SaltedRatchet.salted_vs_unsalted_ratchet_separation`: concrete separation
  witness (`>= 1 / 2` unsalted vs `< 1 / 4` salted).
-/

namespace Cslib.Crypto.AIROM.SaltedRatchet

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Unsalted Preprocessing Table Distinguisher -/

private noncomputable def unsaltedPairEmb {K : Type} [Fintype K] {S : ℕ}
    (hS : Fintype.card K * Fintype.card K ≤ S) : (K × K → Bool) ↪ BitString S :=
  letI := Classical.decEq K
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_prod]
    simpa [BitString] using Nat.pow_le_pow_right two_pos hS))

private noncomputable def unsaltedRatchetTable {K AD : Type} {L : ℕ} (hL : 1 ≤ L)
    (ad : Fin L → AD) (H : RatchetDomain Unit K AD → K) : K × K → Bool :=
  open scoped Classical in
  let i0 : Fin L := ⟨0, hL⟩
  fun p => decide (∃ c0 : K,
    (ratchetEval H () c0 ad).1 i0 = p.1 ∧ (ratchetEval H () c0 ad).2 = p.2)

/-- Zero-RO-query preprocessing distinguisher against the unsalted (`Salt = Unit`) `L`-step
symmetric key ratchet (`1 <= L`): stores the Boolean image predicate of `c0 |-> (k_0, c_L)` in
`S >= |K| * |K|` advice bits. -/
public noncomputable def unsaltedRatchetTableAdversary {K AD : Type} [Fintype K] {L S : ℕ}
    (hL : 1 ≤ L) (ad : Fin L → AD) (hS : Fintype.card K * Fintype.card K ≤ S) :
    AIROMAdversary (RatchetDomain Unit K AD) K S (Unit × (Fin L → K) × K) Bool where
  preprocess H := unsaltedPairEmb hS (unsaltedRatchetTable hL ad H)
  online σ c :=
    let (_, ks, cL) := c
    pure (Function.invFun (unsaltedPairEmb hS) σ (ks ⟨0, hL⟩, cL))

/-- `unsaltedRatchetTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedRatchetTableAdversary {K AD : Type} [Fintype K]
    {L S : ℕ} (hL : 1 ≤ L) (ad : Fin L → AD) (hS : Fintype.card K * Fintype.card K ≤ S) :
    (unsaltedRatchetTableAdversary hL ad hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => OracleComp.IsCostBounded.pure _ 0

private theorem prob_unsaltedReal_eq_one {K AD : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype AD] [DecidableEq AD]
    {L S : ℕ} (hL : 1 ≤ L) (ad : Fin L → AD) (hS : Fintype.card K * Fintype.card K ≤ S) :
    Pr[ratchetRealGame ad (unsaltedRatchetTableAdversary hL ad hS)] = 1 := by
  classical
  have hinner (H : RatchetDomain Unit K AD → K) :
      Pr[(ratchetRealExp ad ((unsaltedRatchetTableAdversary hL ad hS).online
          ((unsaltedRatchetTableAdversary hL ad hS).preprocess H))).run
        fun x => pure (H x)] = 1 := by
    have hmem (c0 : K) : unsaltedRatchetTable hL ad H
        ((ratchetEval H () c0 ad).1 ⟨0, hL⟩, (ratchetEval H () c0 ad).2) = true := by
      simp only [unsaltedRatchetTable, decide_eq_true_eq]
      exact ⟨c0, rfl, rfl⟩
    have hK_ne : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := K)
    simp only [ratchetRealExp, unsaltedRatchetTableAdversary, run_bind, run_sample,
      run_ratchetEvalM, pure_bind, run_pure, ProbComp.probability_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique,
      Nat.cast_one, inv_one, one_mul, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton]
    rw [Function.leftInverse_invFun (unsaltedPairEmb hS).injective (unsaltedRatchetTable hL ad H)]
    simp_rw [hmem, PMF.pure_apply, ite_true, ENNReal.toReal_one, mul_one]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hK_ne]
  rw [ratchetRealGame, airomGame, Probability.PMF.bind_apply_toReal]
  simp_rw [hinner, mul_one]
  exact Probability.PMF.sum_toReal _

private theorem uniform_first_last_law {K : Type} [Fintype K] [Nonempty K]
    {L : ℕ} (hL : 1 ≤ L) :
    ((PMF.uniformOfFintype (Fin L → K)).bind fun ks =>
      (PMF.uniformOfFintype K).map fun cL => (ks ⟨0, hL⟩, cL)) =
      PMF.uniformOfFintype (K × K) := by
  rw [← Probability.PMF.uniformOfFintype_prod,
    ← Probability.PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin L => K) ⟨0, hL⟩,
    PMF.bind_map]
  rfl

private theorem prob_unsaltedIdeal_le {K AD : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype AD] [DecidableEq AD]
    {L S : ℕ} (hL : 1 ≤ L) (ad : Fin L → AD) (hS : Fintype.card K * Fintype.card K ≤ S) :
    Pr[ratchetIdealGame L (unsaltedRatchetTableAdversary hL ad hS)] ≤
      1 / (Fintype.card K : ℝ) := by
  classical
  have hK_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hinner (H : RatchetDomain Unit K AD → K) :
      Pr[(ratchetIdealExp L ((unsaltedRatchetTableAdversary hL ad hS).online
          ((unsaltedRatchetTableAdversary hL ad hS).preprocess H))).run
        fun x => pure (H x)] ≤ 1 / (Fintype.card K : ℝ) := by
    have hcard_img :
        ((Finset.univ.filter fun p : K × K => unsaltedRatchetTable hL ad H p = true).card : ℝ) ≤
          (Fintype.card K : ℝ) := by
      have hsub : (Finset.univ.filter fun p : K × K => unsaltedRatchetTable hL ad H p = true) ⊆
          Finset.univ.image fun c0 : K =>
            ((ratchetEval H () c0 ad).1 ⟨0, hL⟩, (ratchetEval H () c0 ad).2) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, unsaltedRatchetTable,
          decide_eq_true_eq] at hp
        obtain ⟨c0, h0, h1⟩ := hp
        exact Finset.mem_image.mpr ⟨c0, Finset.mem_univ c0, Prod.ext h0 h1⟩
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    unfold ratchetIdealExp unsaltedRatchetTableAdversary
    simp only [run_bind, run_sample, run_pure, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    rw [Function.leftInverse_invFun (unsaltedPairEmb hS).injective (unsaltedRatchetTable hL ad H),
      PMF.bind_const, ← show ((PMF.uniformOfFintype (Fin L → K)).bind fun ks =>
        (PMF.uniformOfFintype K).map fun cL => (ks ⟨0, hL⟩, cL)).bind
        (fun p => PMF.pure (unsaltedRatchetTable hL ad H p)) =
        (PMF.uniformOfFintype (Fin L → K)).bind fun ks =>
          (PMF.uniformOfFintype K).bind fun cL =>
            PMF.pure (unsaltedRatchetTable hL ad H (ks ⟨0, hL⟩, cL)) by
      simp [PMF.bind_bind, PMF.bind_map, Function.comp_def],
      uniform_first_last_law hL, Probability.PMF.uniformOfFintype_bind_apply_toReal]
    have hsum : ∑ p : K × K, ((PMF.pure (unsaltedRatchetTable hL ad H p)) true).toReal =
        ((Finset.univ.filter fun p : K × K => unsaltedRatchetTable hL ad H p = true).card : ℝ) := by
      simp [PMF.pure_apply, apply_ite ENNReal.toReal]
    rw [hsum, Fintype.card_prod, Nat.cast_mul]
    exact (div_le_div_of_nonneg_right hcard_img (by positivity)).trans_eq
      (by field_simp [hK_pos.ne'])
  rw [ratchetIdealGame, airomGame, Probability.PMF.bind_apply_toReal]
  exact (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (hinner H)
    ENNReal.toReal_nonneg).trans_eq (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])

/-- **Unsalted Key-Ratchet Fixed-Advice Break.** For any chain length `1 <= L`, associated data
`ad : Fin L -> AD`, and advice budget `|K| * |K| <= S`, the zero-RO-query
`unsaltedRatchetTableAdversary` distinguishes the unsalted (`Salt = Unit`) key ratchet from
independent uniform keys with advantage at least `1 - 1 / |K|`. -/
public theorem advantage_unsaltedRatchetTableAdversary_ge {K AD : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype AD] [DecidableEq AD]
    {L S : ℕ} (hL : 1 ≤ L) (ad : Fin L → AD) (hS : Fintype.card K * Fintype.card K ≤ S) :
    1 - 1 / (Fintype.card K : ℝ) ≤
      (Game.advantage (ratchetRealGame ad (unsaltedRatchetTableAdversary hL ad hS))
        (ratchetIdealGame L (unsaltedRatchetTableAdversary hL ad hS)) : ℝ) := by
  have hr := prob_unsaltedReal_eq_one hL ad hS
  have hi := prob_unsaltedIdeal_le hL ad hS
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hr]
  linarith [le_abs_self (1 - Pr[ratchetIdealGame L (unsaltedRatchetTableAdversary hL ad hS)])]

/-- **Salted vs. Unsalted Key-Ratchet Separation Witness.** At `L = 1`, `AD = Unit`,
`K = BitString 6`, `S = 4096`, and `T = 0` online random-oracle queries: the unsalted
(`Salt = Unit`) zero-query adversary achieves advantage at least `1 / 2` (in fact `>= 63 / 64`),
whereas every `(4096, 0)`-`AI-ROM` adversary against the salted ratchet with `Salt = BitString 32`
has distinguishing advantage strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_ratchet_separation :
    (∃ (hS : Fintype.card (BitString 6) * Fintype.card (BitString 6) ≤ 4096),
      (unsaltedRatchetTableAdversary (AD := Unit) (le_refl 1) (fun _ => ()) hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.advantage
        (ratchetRealGame (Salt := Unit) (fun _ : Fin 1 => ())
          (unsaltedRatchetTableAdversary (le_refl 1) (fun _ => ()) hS))
        (ratchetIdealGame (Salt := Unit) 1
          (unsaltedRatchetTableAdversary (le_refl 1) (fun _ => ()) hS)) : ℝ)) ∧
    (∀ (A : AIROMAdversary (RatchetDomain (BitString 32) (BitString 6) Unit) (BitString 6) 4096
        (BitString 32 × (Fin 1 → BitString 6) × BitString 6) Bool),
      A.IsQueryBounded 0 →
      (Game.advantage (ratchetRealGame (fun _ : Fin 1 => ()) A)
        (ratchetIdealGame 1 A) : ℝ) < 1 / 4) := by
  constructor
  · have hS : Fintype.card (BitString 6) * Fintype.card (BitString 6) ≤ 4096 := by
      simp [BitString]
    refine ⟨hS, isQueryBounded_unsaltedRatchetTableAdversary (le_refl 1) _ hS, ?_⟩
    have h := advantage_unsaltedRatchetTableAdversary_ge (K := BitString 6) (AD := Unit)
      (le_refl 1) (fun _ => ()) hS
    have hcard : Fintype.card (BitString 6) = 64 := by simp [BitString]
    rw [hcard] at h
    linarith
  · intro A hA
    have h := airom_saltedRatchet_sqrt_le (fun _ : Fin 1 => ()) A hA (slack := 6) (by norm_num)
    have hSalt : Fintype.card (BitString 32) = 2 ^ 32 := by simp [BitString]
    have hK : Fintype.card (BitString 6) = 64 := by simp [BitString]
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    have h2pow : (2 : ℝ) ^ (-(6 : ℝ)) = 1 / 64 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hSalt, hK, h2pow] at h
    have hrad : ((1 : ℕ) : ℝ) * ((4096 : ℝ) + 6) * ((2 * 1 + 0 : ℕ) : ℝ) /
        ((2 ^ 32 : ℝ) * 64) ≤ (1 / 64 : ℝ) ^ 2 := by norm_num
    have hsq : (1 + 2 * Real.log 2) *
        Real.sqrt (((1 : ℕ) : ℝ) * ((4096 : ℝ) + 6) * ((2 * 1 + 0 : ℕ) : ℝ) /
          ((2 ^ 32 : ℝ) * 64)) ≤ 3 * (1 / 64) :=
      mul_le_mul (by linarith)
        ((Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq (by norm_num)))
        (Real.sqrt_nonneg _) (by norm_num)
    simp only [Nat.cast_pow, Nat.cast_ofNat] at h hsq
    norm_num at h hsq ⊢
    linarith

/-! ### Non-vacuity and Edge-Case Witnesses -/

private example :
    ratchetEval (Salt := Bool) (K := Fin 4) (AD := Bool)
      (fun
        | (_, Sum.inl (c, ad)) => if ad then c + 1 else c + 2
        | (_, Sum.inr (c, ad)) => if ad then c + 3 else c)
      false (0 : Fin 4) (fun i : Fin 2 => i.val = 1) =
      (Fin.cons 0 (Fin.cons 1 Fin.elim0), 3) := by
  simp [Fin.tail]

private example :
    (Game.advantage
      (bfromGame ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (RatchetDomain (Fin 4) (Fin 16) Unit) (Fin 16) 0)
        (ratchetRealExp (fun _ : Fin 1 => ()))
        fun c => ProbOracleComp.query (c.1, Sum.inl (c.2.2, ())) >>= fun _ => pure false)
      (bfromGame ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (RatchetDomain (Fin 4) (Fin 16) Unit) (Fin 16) 0)
        (ratchetIdealExp 1)
        fun c => ProbOracleComp.query (c.1, Sum.inl (c.2.2, ())) >>= fun _ => pure false) : ℝ) <
      1 := by
  have h := bfrom_saltedRatchet_le (T := 1)
    ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
      BitFixingOracle (RatchetDomain (Fin 4) (Fin 16) Unit) (Fin 16) 0)
    (fun _ : Fin 1 => ())
    (fun c => ProbOracleComp.query (c.1, Sum.inl (c.2.2, ())) >>= fun _ => pure false)
    (fun c => (IsQueryBounded.query _).bind fun _ => .pure false 0)
  exact h.trans_lt (by
    simp only [Nat.cast_zero, mul_zero, zero_div, zero_add, one_mul, Nat.sub_self, add_zero,
      Fintype.card_fin, Nat.cast_one]
    norm_num)

private example :
    (Game.advantage
      (evalAgainstOracle (uniformOracle (RatchetDomain (Fin 4) (Fin 16) Unit) (Fin 16))
        (ratchetRealExp (fun _ : Fin 2 => ())
          fun c => ProbOracleComp.query (c.1, Sum.inl (c.2.2, ())) >>= fun _ => pure true))
      (evalAgainstOracle (uniformOracle (RatchetDomain (Fin 4) (Fin 16) Unit) (Fin 16))
        (ratchetIdealExp 2
          fun c => ProbOracleComp.query (c.1, Sum.inl (c.2.2, ())) >>= fun _ => pure true)) : ℝ) ≤
      1 / 4 := by
  have h := rom_saltedRatchet_le (Salt := Fin 4) (K := Fin 16) (AD := Unit) (L := 2) (T := 1)
    (fun _ => ())
    (fun c => ProbOracleComp.query (c.1, Sum.inl (c.2.2, ())) >>= fun _ => pure true)
    (fun c => (IsQueryBounded.query _).bind fun _ => .pure true 0)
  exact h.trans_eq (by
    simp only [Fintype.card_fin]
    norm_num)

private example :
    (Game.advantage
      (ratchetRealGame (fun _ : Fin 1 => ())
        ({ preprocess := fun _ => fun i => i.elim0
           online := fun _ c =>
             ProbOracleComp.query (c.1, Sum.inr (c.2.2, ())) >>= fun _ => pure false } :
          AIROMAdversary (RatchetDomain (Fin 4) (Fin 16) Unit) (Fin 16) 0 _ Bool))
      (ratchetIdealGame 1
        ({ preprocess := fun _ => fun i => i.elim0
           online := fun _ c =>
             ProbOracleComp.query (c.1, Sum.inr (c.2.2, ())) >>= fun _ => pure false } :
          AIROMAdversary (RatchetDomain (Fin 4) (Fin 16) Unit) (Fin 16) 0 _ Bool)) : ℝ) ≤
      1 / 16 := by
  have h := airom_saltedRatchet_zero_advice_le (T := 1) (fun _ : Fin 1 => ())
    ({ preprocess := fun _ => fun i => i.elim0
       online := fun _ c =>
         ProbOracleComp.query (c.1, Sum.inr (c.2.2, ())) >>= fun _ => pure false } :
      AIROMAdversary (RatchetDomain (Fin 4) (Fin 16) Unit) (Fin 16) 0 _ Bool)
    (AIROMAdversary.isQueryBounded_of_forall fun _ c =>
      (IsQueryBounded.query _).bind fun _ => .pure false 0)
  exact h.trans_eq (by simp)

private example :
    (Game.advantage
      (ratchetRealGame (fun _ : Fin 0 => ())
        ({ preprocess := fun _ _ => false, online := fun _ _ => pure true } :
          AIROMAdversary (RatchetDomain (Fin 4) (Fin 4) Unit) (Fin 4) 1 _ Bool))
      (ratchetIdealGame 0
        ({ preprocess := fun _ _ => false, online := fun _ _ => pure true } :
          AIROMAdversary (RatchetDomain (Fin 4) (Fin 4) Unit) (Fin 4) 1 _ Bool)) : ℝ) ≤
      1 / 2 := by
  have h := airom_saltedRatchet_sqrt_le (L := 0) (T := 0) (slack := 1) (fun _ : Fin 0 => ())
    ({ preprocess := fun _ _ => false, online := fun _ _ => pure true } :
      AIROMAdversary (RatchetDomain (Fin 4) (Fin 4) Unit) (Fin 4) 1 _ Bool)
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure true 0) one_pos
  have h2pow : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [h2pow] at h
  simpa using h

private example
    (A : ∀ n, AIROMAdversary (RatchetDomain (BitString n) (BitString n) Unit) (BitString n) (2 ^ n)
      (BitString n × (Fin n → BitString n) × BitString n) Bool)
    (hA : ∀ n, (A n).IsQueryBounded n) :
    Negligible (fun n => Game.advantage
      (ratchetRealGame (fun _ : Fin n => ()) (A n)) (ratchetIdealGame n (A n))) := by
  refine negligible_airom_saltedRatchet PolynomiallyBounded.id PolynomiallyBounded.id ?_
    (Filter.Eventually.of_forall fun n => by simp [BitString]) (fun _ => fun _ => ()) A
    (Filter.Eventually.of_forall hA)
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
      (ratchetRealGame (Salt := Unit) (fun _ : Fin 1 => ())
        (unsaltedRatchetTableAdversary (K := Fin 4) (AD := Unit) (L := 1) (S := 16)
          (le_refl 1) (fun _ => ()) (by decide)))
      (ratchetIdealGame (Salt := Unit) 1
        (unsaltedRatchetTableAdversary (K := Fin 4) (AD := Unit) (L := 1) (S := 16)
          (le_refl 1) (fun _ => ()) (by decide))) : ℝ) :=
  (advantage_unsaltedRatchetTableAdversary_ge (K := Fin 4) (AD := Unit) (le_refl 1)
    (fun _ => ()) (by decide)).trans_eq' (by
      simp only [Fintype.card_fin, Nat.cast_ofNat]
      norm_num)

end Cslib.Crypto.AIROM.SaltedRatchet
