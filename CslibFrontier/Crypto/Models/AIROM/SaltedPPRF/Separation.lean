/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPPRF.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedPPRF.Security
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted vs. Unsalted GGM Puncturable PRF Separation in `AI-ROM`

This module gives a zero-online-query preprocessing lookup-table attack against the unsalted
(`Salt = Unit`) depth-`1` binary-tree GGM PPRF and proves a concrete separation showing that
salting is necessary against large advice.

## Main definitions

* `Cslib.Crypto.AIROM.unsaltedPprfTableAdversary`: zero-RO-query preprocessing adversary storing a
  sibling-to-target lookup table `k_sib |-> H ((), k, xstar 0)` for the unsalted depth-`1` PPRF.

## Main results

* `Cslib.Crypto.AIROM.unsaltedPprfTableAdversary_isQueryBounded`: makes zero online oracle queries.
* `Cslib.Crypto.AIROM.advantage_unsaltedPprfTableAdversary_ge`: achieves advantage at least
  `1 - (1 - 1 / |K|) ^ |K| - 1 / |K|` whenever `|K -> K| <= 2 ^ S`.
* `Cslib.Crypto.AIROM.salted_vs_unsalted_pprf_separation`: concrete separation witness on
  `K = BitString 3`, `d = 1`, `S = 24`, `T = 0` (`>= 1 / 2` unsalted vs `< 1 / 4` salted with
  `Salt = BitString 30`).
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Unsalted Zero-RO-Query Lookup-Table Attack -/

private noncomputable def unsaltedPprfEmb {K : Type} [Fintype K] [DecidableEq K]
    {S : ℕ} (hS : Fintype.card (K → K) ≤ 2 ^ S) : (K → K) ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using hS))

private noncomputable def unsaltedPprfTable {K : Type} [Nonempty K]
    (xstar : Fin 1 → Bool) (H : Unit × K × Bool → K) : K → K :=
  open scoped Classical in
  Function.extend (fun k : K => H ((), k, !xstar 0)) (fun k => H ((), k, xstar 0))
    fun _ => Classical.choice ‹Nonempty K›

/-- Zero-RO-query preprocessing adversary against the unsalted (`Salt = Unit`) depth-`1` salted GGM
PPRF. When `|K -> K| <= 2 ^ S`, `preprocess H` records a table mapping each revealed sibling
`H ((), k, !xstar 0)` to `H ((), k, xstar 0)` for a chosen preimage `k`. Online, the adversary
accepts iff `y = table (pk.copath 0)` with zero random-oracle queries. -/
public noncomputable def unsaltedPprfTableAdversary {K : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    (xstar : Fin 1 → Bool) {S : ℕ} (hS : Fintype.card (K → K) ≤ 2 ^ S) :
    AIROMAdversary (Unit × K × Bool) K S (Unit × PuncturedPPRFKey K 1 × K) Bool where
  preprocess H := unsaltedPprfEmb hS (unsaltedPprfTable xstar H)
  online σ := fun (_, pk, y) =>
    pure (decide (y = Function.invFun (unsaltedPprfEmb hS) σ (pk.copath 0)))

/-- `unsaltedPprfTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem unsaltedPprfTableAdversary_isQueryBounded {K : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    (xstar : Fin 1 → Bool) {S : ℕ} (hS : Fintype.card (K → K) ≤ 2 ^ S) :
    (unsaltedPprfTableAdversary xstar hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => OracleComp.IsCostBounded.pure _ 0

private theorem succProbability_unsaltedPprfReal_ge {K : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    (xstar : Fin 1 → Bool) {S : ℕ} (hS : Fintype.card (K → K) ≤ 2 ^ S) :
    1 - (1 - 1 / (Fintype.card K : ℝ)) ^ Fintype.card K ≤
      (Game.succProbability (saltedPprfRealGame xstar
        (unsaltedPprfTableAdversary xstar hS)) : ℝ) := by
  classical
  let A := unsaltedPprfTableAdversary xstar hS
  have hwin_eq (H : Unit × K × Bool → K) :
      Pr[(saltedPprfRealExp xstar (A.online (A.preprocess H))).run fun q => pure (H q)] =
        (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
          if H ((), k, xstar 0) = unsaltedPprfTable xstar H (H ((), k, !xstar 0))
          then (1 : ℝ) else 0 := by
    unfold saltedPprfRealExp
    simp only [run_bind, run_sample, run_punctureAndEvalM, pure_bind, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique,
      Nat.cast_one, inv_one, one_mul, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, ← Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    simp only [A, unsaltedPprfTableAdversary, puncturePPRF, evalPPRF, Fin.cons_zero,
      Function.leftInverse_invFun (unsaltedPprfEmb hS).injective (unsaltedPprfTable xstar H),
      run_pure, ProbComp.eval_pure, PMF.pure_apply]
    by_cases h : H ((), k, xstar 0) = unsaltedPprfTable xstar H (H ((), k, !xstar 0)) <;>
      simp [h]
  let e : K ↪ Unit × K × Bool := ⟨fun k => ((), k, !xstar 0), fun _ _ h => by simpa using h⟩
  have hexp := expected_image_card_uniformOracle (R := K) e
  have hK_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hlhs : 1 - (1 - 1 / (Fintype.card K : ℝ)) ^ Fintype.card K =
      (Fintype.card K : ℝ)⁻¹ * ∑ H : Unit × K × Bool → K,
        (uniformOracle (Unit × K × Bool) K H).toReal *
          ((Finset.univ.image fun k : K => H ((), k, !xstar 0)).card : ℝ) := by
    rw [show (∑ H : Unit × K × Bool → K, (uniformOracle (Unit × K × Bool) K H).toReal *
        ((Finset.univ.image fun k : K => H ((), k, !xstar 0)).card : ℝ)) =
        (Fintype.card K : ℝ) * (1 - (1 - 1 / (Fintype.card K : ℝ)) ^ Fintype.card K) from hexp]
    field_simp [hK_pos.ne']
  rw [Game.coe_succProbability, saltedPprfRealGame, airomGame,
    Probability.PMF.bind_apply_toReal, hlhs, Finset.mul_sum]
  change _ ≤ ∑ H : Unit × K × Bool → K, (uniformOracle (Unit × K × Bool) K H).toReal *
    Pr[(saltedPprfRealExp xstar (A.online (A.preprocess H))).run fun q => pure (H q)]
  simp_rw [hwin_eq]
  refine Finset.sum_le_sum fun H _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (image_card_le_sum_extend (fun k : K => H ((), k, !xstar 0))
      (fun k _ => H ((), k, xstar 0)) (fun _ => Classical.choice ‹Nonempty K›))
    (by positivity)) ENNReal.toReal_nonneg

private theorem succProbability_unsaltedPprfIdeal_eq {K : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    (xstar : Fin 1 → Bool) {S : ℕ} (hS : Fintype.card (K → K) ≤ 2 ^ S) :
    (Game.succProbability (saltedPprfIdealGame xstar
      (unsaltedPprfTableAdversary xstar hS)) : ℝ) = 1 / (Fintype.card K : ℝ) := by
  let A := unsaltedPprfTableAdversary xstar hS
  have hwin_eq (H : Unit × K × Bool → K) :
      Pr[(saltedPprfIdealExp xstar (A.online (A.preprocess H))).run fun q => pure (H q)] =
        1 / (Fintype.card K : ℝ) := by
    have hK_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
    unfold saltedPprfIdealExp
    simp only [run_bind, run_sample, run_punctureAndEvalM, pure_bind, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique,
      Nat.cast_one, inv_one, one_mul, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton]
    have hinner (k : K) :
        ∑ y : K, (Fintype.card K : ℝ)⁻¹ *
          Pr[(A.online (A.preprocess H)
            ((), ⟨xstar, puncturePPRF H () k xstar⟩, y)).run fun q => pure (H q)] =
          (Fintype.card K : ℝ)⁻¹ := by
      rw [Finset.sum_eq_single (Function.invFun (unsaltedPprfEmb hS) (A.preprocess H)
        (puncturePPRF H () k xstar 0))]
      · simp [A, unsaltedPprfTableAdversary, run_pure, ProbComp.eval_pure]
      · intro y _ hne
        dsimp only [A, unsaltedPprfTableAdversary] at hne ⊢
        simp [run_pure, ProbComp.eval_pure, hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hK_pos.ne']
  rw [Game.coe_succProbability, saltedPprfIdealGame, airomGame, Probability.PMF.bind_apply_toReal]
  change ∑ H : Unit × K × Bool → K, (uniformOracle (Unit × K × Bool) K H).toReal *
    Pr[(saltedPprfIdealExp xstar (A.online (A.preprocess H))).run fun q => pure (H q)] = _
  simp_rw [hwin_eq]
  rw [← Finset.sum_mul, Probability.PMF.sum_toReal (uniformOracle (Unit × K × Bool) K), one_mul]

/-- **Unsalted GGM PPRF Fixed-Advice Break.** Whenever `|K -> K| <= 2 ^ S`, the zero-RO-query
`unsaltedPprfTableAdversary` achieves selective punctured pseudorandomness advantage at least
`1 - (1 - 1 / |K|) ^ |K| - 1 / |K|` against the unsalted (`Salt = Unit`) depth-`1` PPRF. -/
public theorem advantage_unsaltedPprfTableAdversary_ge {K : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    (xstar : Fin 1 → Bool) {S : ℕ} (hS : Fintype.card (K → K) ≤ 2 ^ S) :
    1 - (1 - 1 / (Fintype.card K : ℝ)) ^ Fintype.card K - 1 / (Fintype.card K : ℝ) ≤
      (Game.advantage (saltedPprfRealGame xstar (unsaltedPprfTableAdversary xstar hS))
        (saltedPprfIdealGame xstar (unsaltedPprfTableAdversary xstar hS)) : ℝ) := by
  have hreal := succProbability_unsaltedPprfReal_ge xstar hS
  have hideal := succProbability_unsaltedPprfIdeal_eq xstar hS
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
  exact (show _ ≤ (Game.succProbability (saltedPprfRealGame xstar
      (unsaltedPprfTableAdversary xstar hS)) : ℝ) -
    (Game.succProbability (saltedPprfIdealGame xstar
      (unsaltedPprfTableAdversary xstar hS)) : ℝ) by linarith).trans (le_abs_self _)

/-- **Salted vs. Unsalted PPRF Separation Witness.** On `K = BitString 3`, `d = 1`,
`xstar = fun _ => false`, `S = 24`, and `T = 0` online random-oracle queries: the unsalted
(`Salt = Unit`) PPRF is distinguished with advantage at least `1 / 2` by
`unsaltedPprfTableAdversary`, whereas every `(24, 0)`-`AI-ROM` adversary against the salted PPRF
with `Salt = BitString 30` has advantage strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_pprf_separation :
    (∃ (hS : Fintype.card (BitString 3 → BitString 3) ≤ 2 ^ 24),
      (unsaltedPprfTableAdversary (K := BitString 3) (fun _ : Fin 1 => false) hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.advantage
        (saltedPprfRealGame (Salt := Unit) (fun _ : Fin 1 => false)
          (unsaltedPprfTableAdversary (K := BitString 3) (fun _ : Fin 1 => false) hS))
        (saltedPprfIdealGame (Salt := Unit) (fun _ : Fin 1 => false)
          (unsaltedPprfTableAdversary (K := BitString 3) (fun _ : Fin 1 => false) hS)) : ℝ)) ∧
    (∀ (A : AIROMAdversary (BitString 30 × BitString 3 × Bool) (BitString 3) 24
        (BitString 30 × PuncturedPPRFKey (BitString 3) 1 × BitString 3) Bool),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedPprfRealGame (fun _ : Fin 1 => false) A)
        (saltedPprfIdealGame (fun _ : Fin 1 => false) A) : ℝ) < 1 / 4) := by
  constructor
  · have hS : Fintype.card (BitString 3 → BitString 3) ≤ 2 ^ 24 := by simp [BitString]
    refine ⟨hS, unsaltedPprfTableAdversary_isQueryBounded _ hS, ?_⟩
    have h := advantage_unsaltedPprfTableAdversary_ge (K := BitString 3)
      (fun _ : Fin 1 => false) hS
    have hcard : Fintype.card (BitString 3) = 8 := by simp [BitString]
    rw [hcard] at h
    exact le_trans (by norm_num) h
  · intro A hA
    have h := airom_saltedPprf_le (d := 1) (T := 0) (P := 896) (slack := 4)
      (fun _ : Fin 1 => false) A hA (by norm_num) (by norm_num)
    have hSalt_card : Fintype.card (BitString 30) = 2 ^ 30 := by simp [BitString]
    have hK_card : Fintype.card (BitString 3) = 8 := by simp [BitString]
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hSalt_card, hK_card, h2pow] at h
    have hterm : 2 * Real.log 2 * ((24 : ℝ) + 4) * ((0 + 2 * 1 : ℕ) : ℝ) / ((896 : ℕ) : ℝ) ≤
        1 / 8 := by
      push_cast
      linarith
    have hnum : (2 * (1 : ℕ) : ℝ) * (((896 : ℕ) : ℝ) / (((2 ^ 30 : ℕ) : ℝ) * (8 : ℝ)) +
        (0 : ℝ) / (8 : ℝ)) + ((1 * (1 - 1) : ℕ) : ℝ) / (8 : ℝ) + 1 / 8 + 1 / 16 < 1 / 4 := by
      norm_num [Nat.cast_pow]
    linarith

/-! ### Non-Vacuity Witnesses -/

private example :
    evalPunctured (fun _ : Unit × Bool × Bool => true) ()
      (punctureKey (fun _ : Unit × Bool × Bool => true) () false (fun _ : Fin 1 => false))
      (fun _ : Fin 1 => true) =
    some (evalPPRF (fun _ : Unit × Bool × Bool => true) () false (fun _ : Fin 1 => true)) :=
  evalPunctured_eq_of_ne _ () false fun h => by
    have := congrFun h 0
    simp at this

private example :
    (Game.advantage
      (bfromGame
        ({ fixed := ∅, card_le := Nat.zero_le 2, vals := fun _ => (fun _ : Fin 4 => false) } :
          BitFixingOracle (BitString 10 × BitString 4 × Bool) (BitString 4) 2)
        (saltedPprfRealExp (fun _ : Fin 2 => false)) fun _ => pure false)
      (bfromGame
        ({ fixed := ∅, card_le := Nat.zero_le 2, vals := fun _ => (fun _ : Fin 4 => false) } :
          BitFixingOracle (BitString 10 × BitString 4 × Bool) (BitString 4) 2)
        (saltedPprfIdealExp (fun _ : Fin 2 => false)) fun _ => pure false) : ℝ) ≤ 1 / 4 := by
  have h10 : Fintype.card (BitString 10) = 1024 := by simp [BitString]
  have h4 : Fintype.card (BitString 4) = 16 := by simp [BitString]
  let O : BitFixingOracle (BitString 10 × BitString 4 × Bool) (BitString 4) 2 :=
    { fixed := ∅, card_le := Nat.zero_le 2, vals := fun _ => (fun _ : Fin 4 => false) }
  have hb := bfrom_saltedPprf_le O (fun _ : Fin 2 => false) (fun _ => pure false)
    (fun _ => .pure false 0)
  rw [h10, h4] at hb
  exact hb.trans (by norm_num)

end Cslib.Crypto.AIROM
