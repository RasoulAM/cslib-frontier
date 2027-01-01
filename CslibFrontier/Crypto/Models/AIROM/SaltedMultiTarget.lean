/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Crypto.Models.AIROM.SaltedMultiTarget.Engine
import CslibFrontier.Foundations.Data.Finset.ScalarSum
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Multi-Target Preimage and OWF Inversion in the `AI-ROM`

This module formalizes salted multi-target random-target preimage search and salted multi-target
one-way function (OWF) inversion in the Auxiliary-Input Random Oracle Model (`AI-ROM`) and
Bit-Fixing Random Oracle Model (`BF-ROM`), built directly on
`CslibFrontier.Crypto.Models.AIROM.Core`.

Given a random oracle `H : K x X -> R`, a uniform public salt `a <- $t K`, and `m` targets
`y : Fin m -> R` (uniform `y <- $t (Fin m -> R)` for preimage search, or image targets
`y i := H (a, xs i)` for `xs <- $t (Fin m -> X)` for OWF inversion), a `T`-query adversary wins
by outputting `(i, x) : Fin m x X` with `H (a, x) = y i`.

In the `BF-ROM` with `P` fixed coordinates, salting decouples preprocessing from `m` and `|R|`:
* Multi-target preimage search: `Pr[win] <= P / |K| + m * (T + 1) / |R|`.
* Multi-target OWF inversion: `Pr[win] <= P / |K| + m * (T + 1) / |X| + m * (T + 1) / |R|`.

Lifting via `airom_to_bfrom_search_of_le` and `airom_to_bfrom_search_two_of_le` yields concrete and
asymptotic `AI-ROM` bounds, contrasted with an unsalted (`K = Unit`) zero-query full-table attack
achieving success probability `1` whenever `0 < m` and `|R -> X| <= 2 ^ S`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedMultiTarget.saltedMultiPreimageExp`,
  `Cslib.Crypto.AIROM.SaltedMultiTarget.saltedMultiPreimageGame`: salted multi-target preimage.
* `Cslib.Crypto.AIROM.SaltedMultiTarget.saltedMultiInvertExp`,
  `Cslib.Crypto.AIROM.SaltedMultiTarget.saltedMultiInvertGame`: salted multi-target OWF inversion.
* `Cslib.Crypto.AIROM.SaltedMultiTarget.unsaltedMultiTargetAdversary`: zero-query unsalted inverter.

## Main results

* `Cslib.Crypto.AIROM.SaltedMultiTarget.bfrom_saltedMultiPreimage_le`,
  `Cslib.Crypto.AIROM.SaltedMultiTarget.bfrom_saltedMultiInvert_le`: sharp `BF-ROM` bounds.
* `Cslib.Crypto.AIROM.SaltedMultiTarget.airom_saltedMultiPreimage_le`,
  `Cslib.Crypto.AIROM.SaltedMultiTarget.airom_saltedMultiPreimage_le_two`,
  `Cslib.Crypto.AIROM.SaltedMultiTarget.airom_saltedMultiInvert_le`,
  `Cslib.Crypto.AIROM.SaltedMultiTarget.airom_saltedMultiInvert_le_two`: concrete `AI-ROM` lifts.
* `Cslib.Crypto.AIROM.SaltedMultiTarget.negligible_airom_saltedMultiPreimage`,
  `Cslib.Crypto.AIROM.SaltedMultiTarget.negligible_airom_saltedMultiInvert`: asymptotic security.
* `Cslib.Crypto.AIROM.SaltedMultiTarget.unsaltedMultiTargetAdversary_isQueryBounded`,
  `Cslib.Crypto.AIROM.SaltedMultiTarget.succProbability_saltedMultiInvertGame_unsaltedMultiTarget`:
  unsalted (`K = Unit`) zero-query separation with success probability `1`.

## References

* Background presampling engine: [S. Coretti, Y. Dodis, S. Guo, J. P. Steinberger, *Random Oracles
  and Non-Uniformity*][CorettiDodisGuoSteinberger2018] (Eurocrypt 2018).
-/

namespace Cslib.Crypto.AIROM.SaltedMultiTarget

open Cslib.Crypto.AIROM Cslib.Crypto.AIROM.SaltedMultiTarget.Internal
open Cslib.ForMathlib.Finset (sum_mul_scalar_sum_comm)
open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

public section

/-! ### Experiments and `AI-ROM` Games -/

section Experiments

variable {K X R : Type}

/-- Salted multi-target random-target preimage search experiment. -/
@[expose] noncomputable def saltedMultiPreimageExp [Fintype K] [Nonempty K]
    [Fintype R] [Nonempty R] [DecidableEq R] (m : ℕ)
    (B : K × (Fin m → R) → ProbOracleComp (fun _ : K × X => R) (Fin m × X)) :
    ProbOracleComp (fun _ : K × X => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ K)
  let y ← ProbOracleComp.sample ($ᵗ (Fin m → R))
  let ix ← B (a, y)
  let r ← ProbOracleComp.query (a, ix.2)
  return decide (r = y ix.1)

/-- Salted multi-target OWF inversion experiment (`y i := H (a, xs i)`). -/
@[expose] noncomputable def saltedMultiInvertExp [Fintype K] [Nonempty K]
    [Fintype X] [Nonempty X] [DecidableEq R] (m : ℕ)
    (B : K × (Fin m → R) → ProbOracleComp (fun _ : K × X => R) (Fin m × X)) :
    ProbOracleComp (fun _ : K × X => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ K)
  let xs ← ProbOracleComp.sample ($ᵗ (Fin m → X))
  let y ← OracleComp.pi (fun i => ProbOracleComp.query (a, xs i))
  let ix ← B (a, y)
  let r ← ProbOracleComp.query (a, ix.2)
  return decide (r = y ix.1)

/-- `saltedMultiPreimageExp m` amplifies a `T`-query adversary to a `(T + 1)`-query experiment. -/
theorem isQueryBounded_saltedMultiPreimageExp [Fintype K] [Nonempty K]
    [Fintype R] [Nonempty R] [DecidableEq R] {m T : ℕ}
    {B : K × (Fin m → R) → ProbOracleComp (fun _ : K × X => R) (Fin m × X)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedMultiPreimageExp m B).IsQueryBounded (T + 1) := by
  unfold saltedMultiPreimageExp
  refine ((IsQueryBounded.sample ($ᵗ K)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (Fin m → R))).bind fun y =>
      (hB (a, y)).bind fun ix =>
        (IsQueryBounded.query (a, ix.2)).bind fun _ => .pure _ 0).mono (by omega)

/-- `saltedMultiInvertExp m` amplifies a `T`-query adversary to a `(T + m + 1)`-query experiment. -/
theorem isQueryBounded_saltedMultiInvertExp [Fintype K] [Nonempty K]
    [Fintype X] [Nonempty X] [DecidableEq R] {m T : ℕ}
    {B : K × (Fin m → R) → ProbOracleComp (fun _ : K × X => R) (Fin m × X)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedMultiInvertExp m B).IsQueryBounded (T + m + 1) := by
  unfold saltedMultiInvertExp
  refine ((IsQueryBounded.sample ($ᵗ K)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (Fin m → X))).bind fun xs =>
      (ProbOracleComp.isQueryBounded_pi_query (m := m) (fun i => (a, xs i))).bind fun y =>
        (hB (a, y)).bind fun ix =>
          (IsQueryBounded.query (a, ix.2)).bind fun _ => .pure _ 0).mono ?_
  omega

variable [Fintype K] [Nonempty K] [DecidableEq K]
variable [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R] [DecidableEq R]

/-- The `AI-ROM` salted multi-target preimage search game. -/
@[expose] noncomputable def saltedMultiPreimageGame (m : ℕ) {S : ℕ}
    (A : AIROMAdversary (K × X) R S (K × (Fin m → R)) (Fin m × X)) : Game :=
  airomGame (saltedMultiPreimageExp m) A

/-- The `AI-ROM` salted multi-target OWF inversion game. -/
@[expose] noncomputable def saltedMultiInvertGame [Nonempty X] (m : ℕ) {S : ℕ}
    (A : AIROMAdversary (K × X) R S (K × (Fin m → R)) (Fin m × X)) : Game :=
  airomGame (saltedMultiInvertExp m) A

/-- Unfold `saltedMultiPreimageGame` into `airomGame (saltedMultiPreimageExp m)`. -/
@[simp, scoped grind =]
theorem saltedMultiPreimageGame_eq (m : ℕ) {S : ℕ}
    (A : AIROMAdversary (K × X) R S (K × (Fin m → R)) (Fin m × X)) :
    saltedMultiPreimageGame m A = airomGame (saltedMultiPreimageExp m) A := rfl

/-- Unfold `saltedMultiInvertGame` into `airomGame (saltedMultiInvertExp m)`. -/
@[simp, scoped grind =]
theorem saltedMultiInvertGame_eq [Nonempty X] (m : ℕ) {S : ℕ}
    (A : AIROMAdversary (K × X) R S (K × (Fin m → R)) (Fin m × X)) :
    saltedMultiInvertGame m A = airomGame (saltedMultiInvertExp m) A := rfl

end Experiments

/-! ### `BF-ROM` and `AI-ROM` Security Bounds -/

section SecurityBounds

variable {K X R : Type} [Fintype K] [Nonempty K] [DecidableEq K]
variable [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R] [DecidableEq R]

/-- **BF-ROM Salted Multi-Target Preimage Bound.** Against any `P`-bit-fixing oracle `O` on
`K x X -> R`, every `T`-query algorithm finds a preimage of one of `m` uniform targets under a
uniform public salt `a <- $t K` with probability at most `P / |K| + m * (T + 1) / |R|`. -/
theorem bfrom_saltedMultiPreimage_le {P m T : ℕ} (O : BitFixingOracle (K × X) R P)
    (B : K × (Fin m → R) → ProbOracleComp (fun _ : K × X => R) (Fin m × X))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedMultiPreimageExp m) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card K : ℝ) + ((m * (T + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  have hY_pos : (0 : ℝ) < Fintype.card (Fin m → R) := by
    exact_mod_cast Fintype.card_pos (α := Fin m → R)
  have hsplit : (Game.succProbability (bfromGame O (saltedMultiPreimageExp m) B) : ℝ) =
      (Fintype.card K : ℝ)⁻¹ * ∑ a : K, (Fintype.card (Fin m → R) : ℝ)⁻¹ *
        ∑ y : Fin m → R, Pr[evalAgainstOracle O.toPMF (hitTargetVecProg a y (B (a, y)))] := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    have hrun (H : K × X → R) :
        Pr[(saltedMultiPreimageExp m B).run fun q => pure (H q)] =
          (Fintype.card K : ℝ)⁻¹ * ∑ a : K, (Fintype.card (Fin m → R) : ℝ)⁻¹ *
            ∑ y : Fin m → R, Pr[(hitTargetVecProg a y (B (a, y))).run fun q => pure (H q)] := by
      unfold saltedMultiPreimageExp hitTargetVecProg
      simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
        Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
    simp_rw [hrun]
    rw [sum_mul_scalar_sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    simp_rw [evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    exact sum_mul_scalar_sum_comm (fun H => (O.toPMF H).toReal) (Fintype.card (Fin m → R) : ℝ)⁻¹ _
  rw [hsplit]
  refine avg_over_salts_le O _ (by positivity) (fun a => ?_) (fun a ha => ?_)
  · exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ =>
      Probability.PMF.toReal_apply_le_one _ _) (by positivity)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ hY_pos.ne'])
  · exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
      hitTargetVec_unfixed_le O ha y (hB (a, y))) (by positivity)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hY_pos.ne', one_mul])

/-- **BF-ROM Salted Multi-Target OWF Inversion Bound.** Against any `P`-bit-fixing oracle `O` on
`K x X -> R`, every `T`-query algorithm inverts one of `m` salted image targets
`y i := H (a, xs i)` with probability at most
`P / |K| + m * (T + 1) / |X| + m * (T + 1) / |R|`. -/
theorem bfrom_saltedMultiInvert_le [Nonempty X] {P m T : ℕ} (O : BitFixingOracle (K × X) R P)
    (B : K × (Fin m → R) → ProbOracleComp (fun _ : K × X => R) (Fin m × X))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedMultiInvertExp m) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card K : ℝ) +
        ((m * (T + 1) : ℕ) : ℝ) / (Fintype.card X : ℝ) +
        ((m * (T + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  have hXS_pos : (0 : ℝ) < Fintype.card (Fin m → X) := by
    exact_mod_cast Fintype.card_pos (α := Fin m → X)
  have hsplit : (Game.succProbability (bfromGame O (saltedMultiInvertExp m) B) : ℝ) =
      (Fintype.card K : ℝ)⁻¹ * ∑ a : K, (Fintype.card (Fin m → X) : ℝ)⁻¹ *
        ∑ xs : Fin m → X, ∑ H : K × X → R, (O.toPMF H).toReal *
          Pr[(hitTargetVecProg a (fun i => H (a, xs i)) (B (a, fun i => H (a, xs i)))).run
            fun q => pure (H q)] := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    have hrun (H : K × X → R) :
        Pr[(saltedMultiInvertExp m B).run fun q => pure (H q)] =
          (Fintype.card K : ℝ)⁻¹ * ∑ a : K, (Fintype.card (Fin m → X) : ℝ)⁻¹ *
            ∑ xs : Fin m → X,
              Pr[(hitTargetVecProg a (fun i => H (a, xs i)) (B (a, fun i => H (a, xs i)))).run
                fun q => pure (H q)] := by
      unfold saltedMultiInvertExp hitTargetVecProg
      simp only [run_bind, run_sample, ProbOracleComp.run_pi_query, pure_bind,
        ProbComp.probability_bind, ProbComp.eval_uniform,
        Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
    simp_rw [hrun]
    rw [sum_mul_scalar_sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun a _ =>
      sum_mul_scalar_sum_comm (fun H => (O.toPMF H).toReal) (Fintype.card (Fin m → X) : ℝ)⁻¹ _)
  rw [hsplit, add_assoc]
  refine avg_over_salts_le O _ (by positivity) (fun a => ?_) (fun a ha => ?_)
  · exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ =>
      (Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (Probability.PMF.toReal_apply_le_one _ _)).trans_eq (Probability.PMF.sum_toReal _))
      (by positivity)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ hXS_pos.ne'])
  · refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun xs _ =>
      hitTargetVec_splice_bound O ha xs B hB) (by positivity)).trans ?_
    rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hXS_pos.ne', one_mul]
    exact add_le_add (hitInputProg_avg_le O ha B hB) le_rfl

/-- **AI-ROM Salted Multi-Target Preimage Bound (general `(P, slack)` form).** -/
theorem airom_saltedMultiPreimage_le {S T P m : ℕ}
    (A : AIROMAdversary (K × X) R S (K × (Fin m → R)) (Fin m × X))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedMultiPreimageGame m A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card K : ℝ) +
            ((m * (T + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  rw [saltedMultiPreimageGame_eq]
  exact airom_to_bfrom_search_of_le (saltedMultiPreimageExp m)
    (fun _ hB => isQueryBounded_saltedMultiPreimageExp hB) A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedMultiPreimage_le O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Salted Multi-Target Preimage Bound (`(S + slack) * (T + 1) <= P` regime).** -/
theorem airom_saltedMultiPreimage_le_two {S T P m : ℕ}
    (A : AIROMAdversary (K × X) R S (K × (Fin m → R)) (Fin m × X))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedMultiPreimageGame m A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card K : ℝ) +
            ((m * (T + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  rw [saltedMultiPreimageGame_eq]
  exact airom_to_bfrom_search_two_of_le (saltedMultiPreimageExp m)
    (fun _ hB => isQueryBounded_saltedMultiPreimageExp hB) A hA hslack hregime fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedMultiPreimage_le O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Salted Multi-Target OWF Inversion Bound (general `(P, slack)` form).** -/
theorem airom_saltedMultiInvert_le [Nonempty X] {S T P m : ℕ}
    (A : AIROMAdversary (K × X) R S (K × (Fin m → R)) (Fin m × X))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedMultiInvertGame m A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + m + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card K : ℝ) +
            ((m * (T + 1) : ℕ) : ℝ) / (Fintype.card X : ℝ) +
            ((m * (T + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  rw [saltedMultiInvertGame_eq]
  exact airom_to_bfrom_search_of_le (saltedMultiInvertExp m)
    (fun _ hB => isQueryBounded_saltedMultiInvertExp hB) A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedMultiInvert_le O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Salted Multi-Target OWF Inversion Bound (`(S + slack) * (T + m + 1) <= P` regime).** -/
theorem airom_saltedMultiInvert_le_two [Nonempty X] {S T P m : ℕ}
    (A : AIROMAdversary (K × X) R S (K × (Fin m → R)) (Fin m × X))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + m + 1 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedMultiInvertGame m A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card K : ℝ) +
            ((m * (T + 1) : ℕ) : ℝ) / (Fintype.card X : ℝ) +
            ((m * (T + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  rw [saltedMultiInvertGame_eq]
  exact airom_to_bfrom_search_two_of_le (saltedMultiInvertExp m)
    (fun _ hB => isQueryBounded_saltedMultiInvertExp hB) A hA hslack hregime fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedMultiInvert_le O (A.online σ) (hA.online_bounded σ)

end SecurityBounds

/-! ### Asymptotic `Negligible` Security -/

/-- **Asymptotic `AI-ROM` Salted Multi-Target Preimage Security.** Any family of `(S n, T n)`-
`AI-ROM` adversaries with `((S n + (n + 1) : ℕ) : ℝ≥0) / |K n|` negligible and polynomially
bounded online queries `T` and target counts `m` has negligible success probability in
`saltedMultiPreimageGame` whenever `2 ^ n ≤ |R n|`. -/
theorem negligible_airom_saltedMultiPreimage
    {K X R : ℕ → Type} [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]
    {S T m : ℕ → ℕ}
    (hSK : Negligible (fun n => ((S n + (n + 1) : ℕ) : ℝ≥0) / (Fintype.card (K n) : ℝ≥0)))
    (hT : PolynomiallyBounded T) (hm : PolynomiallyBounded m)
    (hcardR : ∀ n, 2 ^ n ≤ Fintype.card (R n))
    (A : ∀ n, AIROMAdversary (K n × X n) (R n) (S n) (K n × (Fin (m n) → R n)) (Fin (m n) × X n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedMultiPreimageGame (m n) (A n))) := by
  let P : ℕ → ℕ := fun n => (S n + (n + 1)) * (T n + 1)
  have hT1 : PolynomiallyBounded (fun n => T n + 1) := hT.add (.const 1)
  have hMT : PolynomiallyBounded (fun n => m n * (T n + 1)) := hm.mul hT1
  have hle : ∀ n, Game.succProbability (saltedMultiPreimageGame (m n) (A n)) ≤
      (2 : ℝ≥0) * ((((S n + (n + 1) : ℕ) : ℝ≥0) / (Fintype.card (K n) : ℝ≥0)) *
        ((T n + 1 : ℕ) : ℝ≥0) +
        ((m n * (T n + 1) : ℕ) : ℝ≥0) / ((2 : ℝ≥0) ^ n)) +
      ((2 : ℝ≥0) ^ (n + 1))⁻¹ := fun n => by
    rw [← NNReal.coe_le_coe]
    have h := airom_saltedMultiPreimage_le_two (A n) (hA n) (P := P n) (slack := ((n + 1 : ℕ) : ℝ))
      (by positivity) (by dsimp only [P]; cast_linarith)
    have hR' : (2 : ℝ) ^ n ≤ (Fintype.card (R n) : ℝ) := by exact_mod_cast hcardR n
    have hK_eq : (P n : ℝ) / (Fintype.card (K n) : ℝ) =
        (((S n + (n + 1) : ℕ) : ℝ) / (Fintype.card (K n) : ℝ)) * ((T n + 1 : ℕ) : ℝ) := by
      dsimp only [P]
      push_cast
      ring
    have h2 : ((m n * (T n + 1) : ℕ) : ℝ) / (Fintype.card (R n) : ℝ) ≤
        ((m n * (T n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n := by gcongr
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, hK_eq] at h
    push_cast at h h2 ⊢
    linarith
  negligible using hle

/-- **Asymptotic `AI-ROM` Salted Multi-Target OWF Inversion Security.** Any family of `(S n, T n)`-
`AI-ROM` adversaries with `((S n + (n + 1) : ℕ) : ℝ≥0) / |K n|` negligible and polynomially
bounded online queries `T` and target counts `m` has negligible inversion probability in
`saltedMultiInvertGame` whenever `2 ^ n ≤ |X n|` and `2 ^ n ≤ |R n|`. -/
theorem negligible_airom_saltedMultiInvert
    {K X R : ℕ → Type} [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]
    {S T m : ℕ → ℕ}
    (hSK : Negligible (fun n => ((S n + (n + 1) : ℕ) : ℝ≥0) / (Fintype.card (K n) : ℝ≥0)))
    (hT : PolynomiallyBounded T) (hm : PolynomiallyBounded m)
    (hcardX : ∀ n, 2 ^ n ≤ Fintype.card (X n)) (hcardR : ∀ n, 2 ^ n ≤ Fintype.card (R n))
    (A : ∀ n, AIROMAdversary (K n × X n) (R n) (S n) (K n × (Fin (m n) → R n)) (Fin (m n) × X n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedMultiInvertGame (m n) (A n))) := by
  let P : ℕ → ℕ := fun n => (S n + (n + 1)) * (T n + m n + 1)
  have hTM1 : PolynomiallyBounded (fun n => T n + m n + 1) := (hT.add hm).add (.const 1)
  have hMT : PolynomiallyBounded (fun n => m n * (T n + 1)) := hm.mul (hT.add (.const 1))
  have hle : ∀ n, Game.succProbability (saltedMultiInvertGame (m n) (A n)) ≤
      (2 : ℝ≥0) * ((((S n + (n + 1) : ℕ) : ℝ≥0) / (Fintype.card (K n) : ℝ≥0)) *
        ((T n + m n + 1 : ℕ) : ℝ≥0) +
        ((2 * (m n * (T n + 1)) : ℕ) : ℝ≥0) / ((2 : ℝ≥0) ^ n)) +
      ((2 : ℝ≥0) ^ (n + 1))⁻¹ := fun n => by
    rw [← NNReal.coe_le_coe]
    have h := airom_saltedMultiInvert_le_two (A n) (hA n) (P := P n) (slack := ((n + 1 : ℕ) : ℝ))
      (by positivity) (by dsimp only [P]; cast_linarith)
    have hX' : (2 : ℝ) ^ n ≤ (Fintype.card (X n) : ℝ) := by exact_mod_cast hcardX n
    have hR' : (2 : ℝ) ^ n ≤ (Fintype.card (R n) : ℝ) := by exact_mod_cast hcardR n
    have hK_eq : (P n : ℝ) / (Fintype.card (K n) : ℝ) =
        (((S n + (n + 1) : ℕ) : ℝ) / (Fintype.card (K n) : ℝ)) *
          ((T n + m n + 1 : ℕ) : ℝ) := by
      dsimp only [P]
      push_cast
      ring
    have h2 : ((m n * (T n + 1) : ℕ) : ℝ) / (Fintype.card (X n) : ℝ) ≤
        ((m n * (T n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n := by gcongr
    have h3 : ((m n * (T n + 1) : ℕ) : ℝ) / (Fintype.card (R n) : ℝ) ≤
        ((m n * (T n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n := by gcongr
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, hK_eq] at h
    push_cast at h h2 h3 ⊢
    rw [show (2 : ℝ) * ((m n : ℝ) * ((T n : ℝ) + 1)) / (2 : ℝ) ^ n =
        (m n : ℝ) * ((T n : ℝ) + 1) / (2 : ℝ) ^ n +
          (m n : ℝ) * ((T n : ℝ) + 1) / (2 : ℝ) ^ n by ring]
    linarith
  negligible using hle

/-! ### Unsalted (`K = Unit`) Zero-Query Separation -/

section UnsaltedSeparation

variable {X R : Type} [Fintype X] [Nonempty X] [Fintype R] [DecidableEq R]

/-- Zero-query full-table preprocessing adversary for unsalted (`K = Unit`) multi-target OWF
inversion whenever `0 < m` and `|R -> X| <= 2 ^ S`. -/
@[expose] noncomputable def unsaltedMultiTargetAdversary {m S : ℕ} (hm : 0 < m)
    (hS : Fintype.card (R → X) ≤ 2 ^ S) :
    AIROMAdversary (Unit × X) R S (Unit × (Fin m → R)) (Fin m × X) :=
  open scoped Classical in
  let hcard : Fintype.card (R → X) ≤ Fintype.card (BitString S) := by
    simpa [Fintype.card_fun] using hS
  let emb : (R → X) ↪ BitString S := Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  let dec : BitString S → (R → X) := Function.invFun emb
  let preimageTable (H : Unit × X → R) : R → X :=
    Function.extend (fun x => H ((), x)) id fun _ => Classical.choice ‹Nonempty X›
  { preprocess := fun H => emb (preimageTable H)
    online := fun σ c => pure (⟨0, hm⟩, dec σ (c.2 ⟨0, hm⟩)) }

/-- `unsaltedMultiTargetAdversary` makes zero online oracle queries. -/
@[simp]
theorem unsaltedMultiTargetAdversary_isQueryBounded {m S : ℕ} (hm : 0 < m)
    (hS : Fintype.card (R → X) ≤ 2 ^ S) :
    (unsaltedMultiTargetAdversary hm hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted Zero-Query Separation.** When `K = Unit`, `0 < m`, and `|R -> X| <= 2 ^ S`, the
zero-query `unsaltedMultiTargetAdversary` wins `saltedMultiInvertGame m` with probability `1`. -/
theorem succProbability_saltedMultiInvertGame_unsaltedMultiTarget [DecidableEq X] [Nonempty R]
    {m S : ℕ} (hm : 0 < m) (hS : Fintype.card (R → X) ≤ 2 ^ S) :
    Game.succProbability (saltedMultiInvertGame m (unsaltedMultiTargetAdversary hm hS)) = 1 := by
  classical
  have hcard : Fintype.card (R → X) ≤ Fintype.card (BitString S) := by
    simpa [Fintype.card_fun] using hS
  let emb : (R → X) ↪ BitString S := Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  have hgame : saltedMultiInvertGame m (unsaltedMultiTargetAdversary hm hS) = PMF.pure true := by
    unfold saltedMultiInvertGame airomGame saltedMultiInvertExp unsaltedMultiTargetAdversary
    simp only [run_bind, run_sample, ProbOracleComp.run_pi_query, run_query, run_pure, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      Probability.PMF.uniformOfFintype_unit, PMF.pure_bind]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun xs _ => ?_).trans
      (PMF.bind_const _ _)
    have hinv := Function.leftInverse_invFun emb.injective
      (Function.extend (fun x => H ((), x)) id fun _ => Classical.choice ‹Nonempty X›)
    change PMF.pure (decide (H ((), Function.invFun (⇑emb) (emb
      (Function.extend (fun x => H ((), x)) id fun _ => Classical.choice ‹Nonempty X›))
      (H ((), xs ⟨0, hm⟩))) = H ((), xs ⟨0, hm⟩))) = PMF.pure true
    rw [hinv, Function.extend_def]
    have hex : ∃ x₀ : X, H ((), x₀) = H ((), xs ⟨0, hm⟩) := ⟨xs ⟨0, hm⟩, rfl⟩
    simp only [dite_eq_left hex, id_eq, Classical.choose_spec hex, decide_true]
  rw [hgame]
  simp [Game.succProbability]

end UnsaltedSeparation

end

/-! ### Checked Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

private def constAdversary {K X R : Type} {m S : ℕ} (i₀ : Fin m) (x₀ : X) :
    AIROMAdversary (K × X) R S (K × (Fin m → R)) (Fin m × X) where
  preprocess _ _ := false
  online _ _ := pure (i₀, x₀)

private theorem airomGame_succ_pos_of_witness {D R γ α : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] {S : ℕ}
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (A : AIROMAdversary D R S γ α) (H₀ : D → R)
    (hrun : (0 : ℝ) < Pr[(exp (A.online (A.preprocess H₀))).run fun q => pure (H₀ q)]) :
    (0 : ℝ) < (Game.succProbability (airomGame exp A) : ℝ) := by
  rw [Game.coe_succProbability, airomGame, Probability.PMF.bind_apply_toReal]
  have hH₀ : (0 : ℝ) < (uniformOracle D R H₀).toReal := by
    rw [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal]
    exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  exact lt_of_lt_of_le (mul_pos hH₀ hrun)
    (Finset.single_le_sum (f := fun H : D → R => ((uniformOracle D R) H).toReal *
      Pr[(exp (A.online (A.preprocess H))).run fun q => pure (H q)])
      (fun _ _ => by positivity) (Finset.mem_univ H₀))

variable {K X R : Type} [Fintype K] [Nonempty K] [DecidableEq K]
variable [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R] [DecidableEq R]

private theorem const_preimage_succ_pos {m S : ℕ} (i₀ : Fin m) (x₀ : X) :
    (0 : ℝ) < (Game.succProbability
      (saltedMultiPreimageGame m (constAdversary (K := K) (R := R) (S := S) i₀ x₀)) : ℝ) := by
  let a₀ : K := Classical.choice ‹Nonempty K›
  let r₀ : R := Classical.choice ‹Nonempty R›
  refine airomGame_succ_pos_of_witness (saltedMultiPreimageExp m) _ (fun _ => r₀) ?_
  unfold saltedMultiPreimageExp
  simp only [constAdversary, run_bind, run_sample, run_pure, run_query, pure_bind,
    ProbComp.probability_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    Probability.PMF.uniformOfFintype_apply_toReal]
  have hKpos : (0 : ℝ) < (Fintype.card K : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hYpos : (0 : ℝ) < (Fintype.card (Fin m → R) : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  refine lt_of_lt_of_le (mul_pos hKpos (mul_pos hYpos one_pos)) (le_trans ?_
    (Finset.single_le_sum (f := fun a : K => (Fintype.card K : ℝ)⁻¹ * ∑ y : Fin m → R,
      (Fintype.card (Fin m → R) : ℝ)⁻¹ * (PMF.pure (decide (r₀ = y i₀)) true).toReal)
      (fun _ _ => by positivity) (Finset.mem_univ a₀)))
  refine mul_le_mul_of_nonneg_left ?_ hKpos.le
  have hy0 : (Fintype.card (Fin m → R) : ℝ)⁻¹ * 1 =
      (Fintype.card (Fin m → R) : ℝ)⁻¹ * (PMF.pure (decide (r₀ = r₀)) true).toReal := by simp
  exact hy0 ▸ Finset.single_le_sum (f := fun y : Fin m → R =>
    (Fintype.card (Fin m → R) : ℝ)⁻¹ * (PMF.pure (decide (r₀ = y i₀)) true).toReal)
    (fun _ _ => by positivity) (Finset.mem_univ fun _ => r₀)

private theorem const_invert_succ_pos [Nonempty X] {m S : ℕ} (i₀ : Fin m) (x₀ : X) :
    (0 : ℝ) < (Game.succProbability
      (saltedMultiInvertGame m (constAdversary (K := K) (R := R) (S := S) i₀ x₀)) : ℝ) := by
  let r₀ : R := Classical.choice ‹Nonempty R›
  refine airomGame_succ_pos_of_witness (saltedMultiInvertExp m) _ (fun _ => r₀) ?_
  unfold saltedMultiInvertExp
  simp [constAdversary, ProbOracleComp.run_pi_query, ProbComp.eval_uniform]

end Witnesses

/-- Closed non-vacuity witness for `saltedMultiPreimageGame`: proves both `0 < succProbability`
and `succProbability < 1 / 2` on `K = R = BitString 10`, `X = BitString 4`, `m = 2`, `S = 2`,
`T = 1`. -/
private example :
    ∃ A : AIROMAdversary (BitString 10 × BitString 4) (BitString 10) 2
        (BitString 10 × (Fin 2 → BitString 10)) (Fin 2 × BitString 4),
      A.IsQueryBounded 1 ∧
      (0 : ℝ) < (Game.succProbability (saltedMultiPreimageGame 2 A) : ℝ) ∧
      (Game.succProbability (saltedMultiPreimageGame 2 A) : ℝ) < 1 / 2 := by
  let A := constAdversary (K := BitString 10) (X := BitString 4) (R := BitString 10)
    (m := 2) (S := 2) 0 (fun _ => false)
  have hA : A.IsQueryBounded 1 := AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1
  have hbound := airom_saltedMultiPreimage_le_two A hA (P := 8) (slack := 2)
    (by norm_num) (by norm_num)
  have hcard : Fintype.card (BitString 10) = 2 ^ 10 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hcard, h2pow] at hbound
  exact ⟨A, hA,
    const_preimage_succ_pos (K := BitString 10) (X := BitString 4) (R := BitString 10)
      (S := 2) 0 (fun _ => false),
    by linarith [show (2 : ℝ) * ((8 : ℝ) / ((2 ^ 10 : ℕ) : ℝ) +
      ((2 * (1 + 1) : ℕ) : ℝ) / ((2 ^ 10 : ℕ) : ℝ)) + 1 / 4 < 1 / 2 by norm_num]⟩

/-- Closed separation and non-vacuity witness for `saltedMultiInvertGame`: at `X = R = BitString 4`,
`m = 2`, `S = 64`, `T = 0`, unsalted (`K = Unit`) OWF inversion breaks with `0` queries and
probability `1`, whereas with salt `K = BitString 12`, some `(64, 0)`-adversary has
`0 < succProbability` (non-vacuity) and every `(64, 0)`-adversary satisfies
`succProbability < 3 / 4`. -/
private example :
    (∃ (hS : Fintype.card (BitString 4 → BitString 4) ≤ 2 ^ 64),
      (unsaltedMultiTargetAdversary (m := 2) (by decide) hS).IsQueryBounded 0 ∧
      Game.succProbability (saltedMultiInvertGame 2
        (unsaltedMultiTargetAdversary (m := 2) (by decide) hS)) = 1) ∧
    (∃ A₀ : AIROMAdversary (BitString 12 × BitString 4) (BitString 4) 64
        (BitString 12 × (Fin 2 → BitString 4)) (Fin 2 × BitString 4),
      A₀.IsQueryBounded 0 ∧
      (0 : ℝ) < (Game.succProbability (saltedMultiInvertGame 2 A₀) : ℝ)) ∧
    (∀ A : AIROMAdversary (BitString 12 × BitString 4) (BitString 4) 64
        (BitString 12 × (Fin 2 → BitString 4)) (Fin 2 × BitString 4),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedMultiInvertGame 2 A) : ℝ) < 3 / 4) := by
  refine ⟨?_, ?_, ?_⟩
  · have hS : Fintype.card (BitString 4 → BitString 4) ≤ 2 ^ 64 := by
      calc Fintype.card (BitString 4 → BitString 4) = (2 ^ 4) ^ (2 ^ 4) := by
            simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        _ ≤ 2 ^ 64 := by norm_num
    exact ⟨hS, unsaltedMultiTargetAdversary_isQueryBounded (by decide) hS,
      succProbability_saltedMultiInvertGame_unsaltedMultiTarget (by decide) hS⟩
  · let A₀ := constAdversary (K := BitString 12) (X := BitString 4) (R := BitString 4)
      (m := 2) (S := 64) 0 (fun _ => false)
    exact ⟨A₀, AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0,
      const_invert_succ_pos (K := BitString 12) (X := BitString 4) (R := BitString 4)
        (S := 64) 0 (fun _ => false)⟩
  · intro A hA
    have hbound := airom_saltedMultiInvert_le_two A hA (P := 201) (slack := 3)
      (by norm_num) (by norm_num)
    have hcardK : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
    have hcard4 : Fintype.card (BitString 4) = 2 ^ 4 := by simp [BitString]
    have h2pow : (2 : ℝ) ^ (-(3 : ℝ)) = 1 / 8 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hcardK, hcard4, h2pow] at hbound
    linarith [show (2 : ℝ) * ((201 : ℝ) / ((2 ^ 12 : ℕ) : ℝ) +
      ((2 * (0 + 1) : ℕ) : ℝ) / ((2 ^ 4 : ℕ) : ℝ) +
      ((2 * (0 + 1) : ℕ) : ℝ) / ((2 ^ 4 : ℕ) : ℝ)) + 1 / 8 < 3 / 4 by norm_num]

/-- Joint satisfiability witness for both asymptotic `Negligible` theorems, including
super-polynomial advice `S n = 2 ^ n` defeated by salting `K n = BitString (2 * n)` over
`X n = R n = BitString n`. -/
private example :
    ∃ A : ∀ n, AIROMAdversary (BitString (2 * n) × BitString n) (BitString n) (2 ^ n)
        (BitString (2 * n) × (Fin (n + 1) → BitString n)) (Fin (n + 1) × BitString n),
      (∀ n, (A n).IsQueryBounded n) ∧
      Negligible (fun n => Game.succProbability (saltedMultiPreimageGame (n + 1) (A n))) ∧
      Negligible (fun n => Game.succProbability (saltedMultiInvertGame (n + 1) (A n))) := by
  let A : ∀ n, AIROMAdversary (BitString (2 * n) × BitString n) (BitString n) (2 ^ n)
      (BitString (2 * n) × (Fin (n + 1) → BitString n)) (Fin (n + 1) × BitString n) := fun _ =>
    constAdversary 0 (fun _ => false)
  have hA : ∀ n, (A n).IsQueryBounded n := fun _ =>
    AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ _
  have hm : PolynomiallyBounded (fun n => n + 1) := PolynomiallyBounded.id.add (.const 1)
  have hSK : Negligible (fun n =>
      ((2 ^ n + (n + 1) : ℕ) : ℝ≥0) / (Fintype.card (BitString (2 * n)) : ℝ≥0)) := by
    have hle : ∀ n, ((2 ^ n + (n + 1) : ℕ) : ℝ≥0) / (Fintype.card (BitString (2 * n)) : ℝ≥0) ≤
        ((2 : ℝ≥0) ^ n)⁻¹ + ((n + 1 : ℕ) : ℝ≥0) / ((2 : ℝ≥0) ^ n) := fun n => by
      have hcardK : (Fintype.card (BitString (2 * n)) : ℝ≥0) = (2 : ℝ≥0) ^ (2 * n) := by
        simp [BitString]
      have hpow : (2 : ℝ≥0) ^ n ≤ (2 : ℝ≥0) ^ (2 * n) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [hcardK, Nat.cast_add, add_div]
      refine add_le_add ?_ (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow)
      rw [two_mul, pow_add, show ((2 ^ n : ℕ) : ℝ≥0) = (2 : ℝ≥0) ^ n by push_cast; rfl,
        div_mul_cancel_left₀ (by positivity)]
    negligible using hle
  have hcard : ∀ n, 2 ^ n ≤ Fintype.card (BitString n) := fun n => by simp [BitString]
  exact ⟨A, hA,
    negligible_airom_saltedMultiPreimage hSK PolynomiallyBounded.id hm hcard A hA,
    negligible_airom_saltedMultiInvert hSK PolynomiallyBounded.id hm hcard hcard A hA⟩

end Cslib.Crypto.AIROM.SaltedMultiTarget
