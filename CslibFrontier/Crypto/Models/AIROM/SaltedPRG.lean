/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
import CslibFrontier.Foundations.Data.Finset.ScalarSum
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Random Oracle PRG Distinguishing Bounds in `AI-ROM`

This module extends `CslibFrontier.Crypto.Models.AIROM` with distinguishing bounds for a salted
random oracle pseudorandom generator (PRG) `G(a, s) = H(a, s)` over oracle domain `A x D -> R`,
where a public salt `a : A` is sampled uniformly at random online alongside either a real output
`H(a, s)` (`s <- $t D`) or an independent uniform output `y <- $t R`, while offline preprocessing
sees the entire salted oracle `H : A x D -> R`.

It complements `CslibFrontier.Crypto.Models.AIROM` (the presampling engine, preimage search,
OWF inversion, full-table attack, and asymptotic `Negligible` lifts) by
proving concrete `BF-ROM` and `AI-ROM` distinguishing bounds for salted PRGs via the
Coretti-Dodis-Guo-Steinberger presampling theorem (`airom_to_bfrom_distinguish_of_le`) and
single-point sensitivity (`pointUpdate_sensitivity_le`), together with a zero-query fixed-advice
attack on the unsalted PRG showing that salting is necessary for security against large advice.

## Model

* A salted PRG `AI-ROM` adversary `AIROMAdversary (A x D) R S (A x R) Bool` compresses the full
  salted oracle `H : A x D -> R` into `S` advice bits `sigma`, then receives `(sigma, a, y)` online
  and makes at most `T` oracle queries across all salts `A x D` (cross-salt queries are permitted).
* Against a `P`-bit-fixing oracle `O : BitFixingOracle (A x D) R P`, the slice of fixed seeds for
  salt `a` is `O.fixed.filter (fun p => p.1 = a)`. These slices partition `O.fixed`, so their
  cardinalities sum to `O.fixed.card <= P`, giving average fixed-seed count at most `P / |A|`.
* The `BF-ROM` bound `(P / |A| + T) / |D|` lifts through `airom_to_bfrom_distinguish_of_le`
  (since PRG distinguishing is a decision game rather than a search game, presampling adds a
  linear loss `2 * log 2 * (S + slack) * (T + 1) / P`). Optimizing `P` yields the balanced bound
  `T / |D| + 3 * sqrt((S + slack) * (T + 1) / (|A| * |D|)) + 1 / (|A| * |D|) + 2 ^ (-slack)`.
* Notice that the bounds hold for arbitrary finite nonempty `A, D, R`, including every
  length-expanding configuration `|D| < |R|`. For the unsalted separation witness, `|R| <= S`
  bits of advice suffice to store the image set of `H : D -> R`, distinguishing `H(s)` from uniform
  with zero online queries and advantage at least `1 - |D| / |R|`.

## Main definitions

* `Cslib.Crypto.AIROM.roPRGRealExp`, `Cslib.Crypto.AIROM.roPRGIdealExp`,
  `Cslib.Crypto.AIROM.roPRGRealGame`, `Cslib.Crypto.AIROM.roPRGIdealGame`: unsalted PRG
  experiments and `AI-ROM` games over `D -> R`.
* `Cslib.Crypto.AIROM.saltedPRGRealExp`, `Cslib.Crypto.AIROM.saltedPRGIdealExp`,
  `Cslib.Crypto.AIROM.saltedPRGRealGame`, `Cslib.Crypto.AIROM.saltedPRGIdealGame`: salted PRG
  experiments and `AI-ROM` games over `A x D -> R`.
* `Cslib.Crypto.AIROM.liftUnitSaltPRGAdversary`: embeds an unsalted PRG adversary into `A = Unit`.
* `Cslib.Crypto.AIROM.unsaltedPRGImageAdversary`: zero-query image-table distinguisher when
  `Fintype.card R <= S`.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedPRG_slice_le`, `Cslib.Crypto.AIROM.bfrom_saltedPRG_le`,
  `Cslib.Crypto.AIROM.bfromMaxAdvantage_saltedPRG_le`: per-salt and uniform-salt `(P, T)`-`BF-ROM`
  distinguishing bounds `(|slice(a)| + T) / |D|` and `(P / |A| + T) / |D|`.
* `Cslib.Crypto.AIROM.airom_saltedPRG_exp_le`, `Cslib.Crypto.AIROM.airom_saltedPRG_le`,
  `Cslib.Crypto.AIROM.airom_saltedPRG_le_balanced`,
  `Cslib.Crypto.AIROM.airom_saltedPRG_le_defeat`: concrete `(S, T)`-`AI-ROM` distinguishing bounds,
  including the preprocessing-defeat regime `(S + slack) * (T + 1) <= |A|`.
* `Cslib.Crypto.AIROM.negligible_airom_saltedPRG`: asymptotic `Negligible` PRG security even for
  unbounded/exponential advice `S n`, provided `T` is polynomially bounded, `2 ^ n <= |D n|`, and
  `(S n + (n + 1)) * (T n + 1) <= |A n|`.
* `Cslib.Crypto.AIROM.saltedPRGRealGame_liftUnitSalt`,
  `Cslib.Crypto.AIROM.saltedPRGIdealGame_liftUnitSalt`: exact game equivalence at `A = Unit`.
* `Cslib.Crypto.AIROM.succProbability_roPRGRealGame_imageAdversary`,
  `Cslib.Crypto.AIROM.succProbability_roPRGIdealGame_imageAdversary_le`,
  `Cslib.Crypto.AIROM.advantage_roPRG_imageAdversary_ge`: zero-query break of the unsalted PRG with
  advantage at least `1 - |D| / |R|` whenever `|R| <= S`.

## References

* [S. Coretti, Y. Dodis, S. Guo, J. P. Steinberger, *Random Oracles and
  Non-Uniformity*][CorettiDodisGuoSteinberger2018] (background on presampling and salting in the
  `AI-ROM`; no specific PRG theorem locator claimed)
-/

public section

namespace Cslib.Crypto.AIROM

open Cslib.ForMathlib.Finset (sum_mul_scalar_sum_comm)
open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Unsalted and Salted Random-Oracle PRG Experiments and Games -/

/-- Unsalted random-oracle PRG real experiment: sample a uniform seed `s <- $t D`, compute
`y := H s`, and pass `y` to the distinguisher `B`. -/
@[expose] noncomputable def roPRGRealExp {D R : Type} [Fintype D] [Nonempty D]
    (B : R → ProbOracleComp (fun _ : D => R) Bool) :
    ProbOracleComp (fun _ : D => R) Bool := do
  let s ← ProbOracleComp.sample ($ᵗ D)
  let y ← ProbOracleComp.query s
  B y

/-- Unsalted random-oracle PRG ideal experiment: sample a uniform challenge `y <- $t R` and pass
`y` to the distinguisher `B`. -/
@[expose] noncomputable def roPRGIdealExp {D R : Type} [Fintype R] [Nonempty R]
    (B : R → ProbOracleComp (fun _ : D => R) Bool) :
    ProbOracleComp (fun _ : D => R) Bool := do
  let y ← ProbOracleComp.sample ($ᵗ R)
  B y

/-- `roPRGRealExp` amplifies a `T`-query distinguisher to a `(T + 1)`-query experiment. -/
theorem isQueryBounded_roPRGRealExp {D R : Type} [Fintype D] [Nonempty D] {T : ℕ}
    {B : R → ProbOracleComp (fun _ : D => R) Bool} (hB : ∀ y, (B y).IsQueryBounded T) :
    (roPRGRealExp B).IsQueryBounded (T + 1) := by
  unfold roPRGRealExp
  refine ((IsQueryBounded.sample ($ᵗ D)).bind fun s =>
    (IsQueryBounded.query s).bind fun y => hB y).mono (by omega)

/-- `roPRGIdealExp` preserves the query budget `T` (and hence `T + 1`). -/
theorem isQueryBounded_roPRGIdealExp {D R : Type} [Fintype R] [Nonempty R] {T : ℕ}
    {B : R → ProbOracleComp (fun _ : D => R) Bool} (hB : ∀ y, (B y).IsQueryBounded T) :
    (roPRGIdealExp B).IsQueryBounded T := by
  unfold roPRGIdealExp
  simpa using (IsQueryBounded.sample ($ᵗ R)).bind fun y => hB y

/-- The unsalted `AI-ROM` PRG real game. -/
@[expose] noncomputable def roPRGRealGame {D R : Type} [Fintype D] [Nonempty D] [DecidableEq D]
    [Fintype R] [Nonempty R] {S : ℕ} (A : AIROMAdversary D R S R Bool) : Game :=
  airomGame roPRGRealExp A

/-- The unsalted `AI-ROM` PRG ideal game. -/
@[expose] noncomputable def roPRGIdealGame {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] {S : ℕ} (A : AIROMAdversary D R S R Bool) : Game :=
  airomGame roPRGIdealExp A

/-- Unfold `roPRGRealGame` into `airomGame roPRGRealExp`. -/
@[simp, scoped grind =]
theorem roPRGRealGame_eq {D R : Type} [Fintype D] [Nonempty D] [DecidableEq D]
    [Fintype R] [Nonempty R] {S : ℕ} (A : AIROMAdversary D R S R Bool) :
    roPRGRealGame A = airomGame roPRGRealExp A := rfl

/-- Unfold `roPRGIdealGame` into `airomGame roPRGIdealExp`. -/
@[simp, scoped grind =]
theorem roPRGIdealGame_eq {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] {S : ℕ} (A : AIROMAdversary D R S R Bool) :
    roPRGIdealGame A = airomGame roPRGIdealExp A := rfl

/-- Salted random-oracle PRG real experiment over oracle `A x D -> R`: sample a uniform salt
`a <- $t A` and seed `s <- $t D`, compute `y := H (a, s)`, and pass `(a, y)` to `B`. -/
@[expose] noncomputable def saltedPRGRealExp {A D R : Type}
    [Fintype A] [Nonempty A] [Fintype D] [Nonempty D]
    (B : A × R → ProbOracleComp (fun _ : A × D => R) Bool) :
    ProbOracleComp (fun _ : A × D => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ A)
  let s ← ProbOracleComp.sample ($ᵗ D)
  let y ← ProbOracleComp.query (a, s)
  B (a, y)

/-- Salted random-oracle PRG ideal experiment over oracle `A x D -> R`: sample a uniform salt
`a <- $t A` and uniform challenge `y <- $t R`, and pass `(a, y)` to `B`. -/
@[expose] noncomputable def saltedPRGIdealExp {A D R : Type}
    [Fintype A] [Nonempty A] [Fintype R] [Nonempty R]
    (B : A × R → ProbOracleComp (fun _ : A × D => R) Bool) :
    ProbOracleComp (fun _ : A × D => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ A)
  let y ← ProbOracleComp.sample ($ᵗ R)
  B (a, y)

/-- `saltedPRGRealExp` amplifies a `T`-query distinguisher to a `(T + 1)`-query experiment. -/
theorem isQueryBounded_saltedPRGRealExp {A D R : Type}
    [Fintype A] [Nonempty A] [Fintype D] [Nonempty D] {T : ℕ}
    {B : A × R → ProbOracleComp (fun _ : A × D => R) Bool} (hB : ∀ p, (B p).IsQueryBounded T) :
    (saltedPRGRealExp B).IsQueryBounded (T + 1) := by
  simpa [saltedPRGRealExp, add_comm] using (IsQueryBounded.sample ($ᵗ A)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ D)).bind fun s =>
      (IsQueryBounded.query (a, s)).bind fun y => hB (a, y)

/-- `saltedPRGIdealExp` preserves the query budget `T` (and hence `T + 1`). -/
theorem isQueryBounded_saltedPRGIdealExp {A D R : Type}
    [Fintype A] [Nonempty A] [Fintype R] [Nonempty R] {T : ℕ}
    {B : A × R → ProbOracleComp (fun _ : A × D => R) Bool} (hB : ∀ p, (B p).IsQueryBounded T) :
    (saltedPRGIdealExp B).IsQueryBounded T := by
  unfold saltedPRGIdealExp
  simpa using (IsQueryBounded.sample ($ᵗ A)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ R)).bind fun y => hB (a, y)

/-- The salted `AI-ROM` PRG real game. -/
@[expose] noncomputable def saltedPRGRealGame {A D R : Type}
    [Fintype A] [Nonempty A] [DecidableEq A] [Fintype D] [Nonempty D] [DecidableEq D]
    [Fintype R] [Nonempty R] {S : ℕ} (adv : AIROMAdversary (A × D) R S (A × R) Bool) : Game :=
  airomGame saltedPRGRealExp adv

/-- The salted `AI-ROM` PRG ideal game. -/
@[expose] noncomputable def saltedPRGIdealGame {A D R : Type}
    [Fintype A] [Nonempty A] [DecidableEq A] [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] {S : ℕ} (adv : AIROMAdversary (A × D) R S (A × R) Bool) : Game :=
  airomGame saltedPRGIdealExp adv

/-- Unfold `saltedPRGRealGame` into `airomGame saltedPRGRealExp`. -/
@[simp, scoped grind =]
theorem saltedPRGRealGame_eq {A D R : Type}
    [Fintype A] [Nonempty A] [DecidableEq A] [Fintype D] [Nonempty D] [DecidableEq D]
    [Fintype R] [Nonempty R] {S : ℕ} (adv : AIROMAdversary (A × D) R S (A × R) Bool) :
    saltedPRGRealGame adv = airomGame saltedPRGRealExp adv := rfl

/-- Unfold `saltedPRGIdealGame` into `airomGame saltedPRGIdealExp`. -/
@[simp, scoped grind =]
theorem saltedPRGIdealGame_eq {A D R : Type}
    [Fintype A] [Nonempty A] [DecidableEq A] [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] {S : ℕ} (adv : AIROMAdversary (A × D) R S (A × R) Bool) :
    saltedPRGIdealGame adv = airomGame saltedPRGIdealExp adv := rfl

/-! ### `BF-ROM` Salted PRG Distinguishing Bounds -/

section BFROMBounds

private theorem sum_card_salt_slice {A D R : Type} [Fintype A] [DecidableEq A] {P : ℕ}
    (O : BitFixingOracle (A × D) R P) :
    ∑ a : A, (O.fixed.filter fun p => p.1 = a).card = O.fixed.card := by
  rw [← Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := O.fixed) (t := Finset.univ)
    fun _ _ => Finset.mem_univ _]

/-- Real-salt slice of the salted PRG experiment: fix salt `a`, sample seed `s <- $t D`, compute
`y := H (a, s)`, and pass `(a, y)` to `B`. -/
@[expose] noncomputable def saltedPRGRealSlice {A D R : Type}
    [Fintype D] [Nonempty D] (a : A)
    (B : A × R → ProbOracleComp (fun _ : A × D => R) Bool) :
    ProbOracleComp (fun _ : A × D => R) Bool := do
  let s ← ProbOracleComp.sample ($ᵗ D)
  let y ← ProbOracleComp.query (a, s)
  B (a, y)

/-- Ideal-salt slice of the salted PRG experiment: fix salt `a`, sample `y <- $t R`, and pass
`(a, y)` to `B`. -/
@[expose] noncomputable def saltedPRGIdealSlice {A D R : Type}
    [Fintype R] [Nonempty R] (a : A)
    (B : A × R → ProbOracleComp (fun _ : A × D => R) Bool) :
    ProbOracleComp (fun _ : A × D => R) Bool := do
  let y ← ProbOracleComp.sample ($ᵗ R)
  B (a, y)

variable {A D R : Type}
  [Fintype A] [Nonempty A] [DecidableEq A]
  [Fintype D] [Nonempty D] [DecidableEq D]
  [Fintype R] [Nonempty R]

private theorem prob_evalAgainstOracle_sample_uniform {ι α : Type}
    [Fintype ι] [Nonempty ι] [Fintype α] [DecidableEq α] {P : ℕ}
    (O : BitFixingOracle α R P)
    (f : ι → ProbOracleComp (fun _ : α => R) Bool) :
    Pr[evalAgainstOracle O.toPMF (ProbOracleComp.sample ($ᵗ ι) >>= f)] =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, Pr[evalAgainstOracle O.toPMF (f i)] := by
  rw [evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  have hrun (H : α → R) :
      Pr[(ProbOracleComp.sample ($ᵗ ι) >>= f).run fun p => pure (H p)] =
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, Pr[(f i).run fun p => pure (H p)] := by
    simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal]
    rw [← Finset.mul_sum]
  simp_rw [hrun, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  exact sum_mul_scalar_sum_comm (fun H => (O.toPMF H).toReal) (Fintype.card ι : ℝ)⁻¹ _

omit [Nonempty A] [Nonempty D] in
private theorem saltedPRG_term_diff_unfixed {P : ℕ} (O : BitFixingOracle (A × D) R P) (a : A)
    (s : D) (hs : (a, s) ∉ O.fixed)
    (B : A × R → ProbOracleComp (fun _ : A × D => R) Bool) :
    |(∑ H : A × D → R, (O.toPMF H).toReal * Pr[(B (a, H (a, s))).run fun p => pure (H p)]) -
      Pr[evalAgainstOracle O.toPMF (saltedPRGIdealSlice a B)]| ≤
      (Fintype.card R : ℝ)⁻¹ * ∑ y : R, ∑ H : A × D → R, (O.toPMF H).toReal *
        |Pr[(B (a, y)).run fun p => pure (Function.update H (a, s) y p)] -
          Pr[(B (a, y)).run fun p => pure (H p)]| := by
  classical
  have hprob := congrArg (fun ν : PMF (A × D → R) =>
    Pr[ν.bind fun H => ProbComp.eval ((B (a, H (a, s))).run fun p => pure (H p))])
    (O.toPMF_bind_update_uniform hs).symm
  simp only [pmf_norm, Function.update_self, Probability.PMF.bind_apply_toReal,
    Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum] at hprob
  rw [hprob, sum_mul_scalar_sum_comm (fun H => (O.toPMF H).toReal) (Fintype.card R : ℝ)⁻¹ _,
    saltedPRGIdealSlice, prob_evalAgainstOracle_sample_uniform, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun y _ => ?_)) (by positivity)
  simpa only [evalAgainstOracle, Probability.PMF.bind_apply_toReal] using
    abs_sum_mul_sub_le (fun H => (O.toPMF H).toReal) _ _ fun _ => ENNReal.toReal_nonneg

omit [Nonempty A] in
/-- Per-salt `BF-ROM` distinguishing bound for the salted PRG: for a fixed salt `a : A`, the
distinguishing advantage against a `P`-bit-fixing oracle `O` is at most
`(|{p in O.fixed | p.1 = a}| + T) / |D|`. -/
theorem bfrom_saltedPRG_slice_le {P T : ℕ} (O : BitFixingOracle (A × D) R P) (a : A)
    (B : A × R → ProbOracleComp (fun _ : A × D => R) Bool)
    (hB : ∀ y : R, (B (a, y)).IsQueryBounded T) :
    (Game.advantage (evalAgainstOracle O.toPMF (saltedPRGRealSlice a B))
      (evalAgainstOracle O.toPMF (saltedPRGIdealSlice a B)) : ℝ) ≤
      (((O.fixed.filter fun p => p.1 = a).card : ℝ) + (T : ℝ)) / (Fintype.card D : ℝ) := by
  have hD_pos : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos (α := D)
  let realTerm (s : D) : ℝ :=
    ∑ H : A × D → R, (O.toPMF H).toReal * Pr[(B (a, H (a, s))).run fun p => pure (H p)]
  let idealVal : ℝ := Pr[evalAgainstOracle O.toPMF (saltedPRGIdealSlice a B)]
  let sens (s : D) : ℝ :=
    (Fintype.card R : ℝ)⁻¹ * ∑ y : R, ∑ H : A × D → R, (O.toPMF H).toReal *
      |Pr[(B (a, y)).run fun p => pure (Function.update H (a, s) y p)] -
        Pr[(B (a, y)).run fun p => pure (H p)]|
  have hreal : Pr[evalAgainstOracle O.toPMF (saltedPRGRealSlice a B)] =
      (Fintype.card D : ℝ)⁻¹ * ∑ s : D, realTerm s := by
    rw [saltedPRGRealSlice, prob_evalAgainstOracle_sample_uniform]
    congr 1; exact Finset.sum_congr rfl fun s _ => by
      simp only [realTerm, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
        run_bind, run_query, pure_bind]
  have hslice : |Pr[evalAgainstOracle O.toPMF (saltedPRGRealSlice a B)] - idealVal| ≤
      (Fintype.card D : ℝ)⁻¹ * ∑ s : D, |realTerm s - idealVal| := by
    nth_rw 1 [hreal, show idealVal = (Fintype.card D : ℝ)⁻¹ * ∑ _s : D, idealVal by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hD_pos.ne', one_mul]]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  have hterm (s : D) :
      |realTerm s - idealVal| ≤ (if (a, s) ∈ O.fixed then (1 : ℝ) else 0) + sens s := by
    by_cases hs : (a, s) ∈ O.fixed
    · rw [ite_eq_left hs]
      have h1 : |realTerm s - idealVal| ≤ 1 := by
        simpa only [realTerm, idealVal, Game.coe_advantage, Game.coe_succProbability,
          ← Probability.PMF.bind_apply_toReal] using
          NNReal.coe_le_one.mpr
            (Game.advantage_le_one _ (evalAgainstOracle O.toPMF (saltedPRGIdealSlice a B)))
      exact h1.trans (le_add_of_nonneg_right (by dsimp only [sens]; positivity))
    · simpa [hs] using saltedPRG_term_diff_unfixed O a s hs B
  have hcard : (Finset.univ.filter fun s : D => (a, s) ∈ O.fixed).card =
      (O.fixed.filter fun p => p.1 = a).card :=
    Finset.card_nbij' (fun s => (a, s)) Prod.snd
      (fun _ hs => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).2, rfl⟩)
      (fun p hp => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2 ▸ (Finset.mem_filter.mp hp).1⟩)
      (fun _ _ => rfl) (fun p hp => Prod.ext (Finset.mem_filter.mp hp).2.symm rfl)
  have hsens : ∑ s : D, sens s ≤ (T : ℝ) := by
    have hfull := expected_pointUpdate_sensitivity_le O.toPMF hB
    rw [Fintype.sum_prod_type] at hfull
    dsimp only [sens]
    exact (Finset.single_le_sum (f := fun a' => ∑ s : D, (Fintype.card R : ℝ)⁻¹ * ∑ y : R,
        ∑ H : A × D → R, (O.toPMF H).toReal *
          |Pr[(B (a, y)).run fun q => pure (Function.update H (a', s) y q)] -
            Pr[(B (a, y)).run fun q => pure (H q)]|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ a)).trans hfull
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
  calc |Pr[evalAgainstOracle O.toPMF (saltedPRGRealSlice a B)] - idealVal|
      ≤ (Fintype.card D : ℝ)⁻¹ * ∑ s : D, ((if (a, s) ∈ O.fixed then (1 : ℝ) else 0) + sens s) :=
        hslice.trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun s _ => hterm s) (by positivity))
    _ = (((O.fixed.filter fun p => p.1 = a).card : ℝ) + ∑ s : D, sens s) /
          (Fintype.card D : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_boole, hcard, inv_mul_eq_div]
    _ ≤ (((O.fixed.filter fun p => p.1 = a).card : ℝ) + (T : ℝ)) / (Fintype.card D : ℝ) := by
        gcongr

/-- **`BF-ROM` Salted PRG Distinguishing Bound.** Against any `P`-bit-fixing oracle `O` on
`A x D -> R`, every `T`-query online algorithm distinguishes `H(a, s)` from uniform `y <- $t R`
with advantage at most `(P / |A| + T) / |D|`. -/
theorem bfrom_saltedPRG_le {P T : ℕ} (O : BitFixingOracle (A × D) R P)
    (B : A × R → ProbOracleComp (fun _ : A × D => R) Bool) (hB : ∀ p, (B p).IsQueryBounded T) :
    (Game.advantage (bfromGame O saltedPRGRealExp B) (bfromGame O saltedPRGIdealExp B) : ℝ) ≤
      ((P : ℝ) / (Fintype.card A : ℝ) + (T : ℝ)) / (Fintype.card D : ℝ) := by
  have hA_pos : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, bfromGame_eq,
    bfromGame_eq, saltedPRGRealExp, saltedPRGIdealExp,
    prob_evalAgainstOracle_sample_uniform, prob_evalAgainstOracle_sample_uniform,
    ← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
  calc (Fintype.card A : ℝ)⁻¹ * |∑ a : A, (Pr[evalAgainstOracle O.toPMF (saltedPRGRealSlice a B)] -
          Pr[evalAgainstOracle O.toPMF (saltedPRGIdealSlice a B)])|
      ≤ (Fintype.card A : ℝ)⁻¹ * ∑ a : A,
          |Pr[evalAgainstOracle O.toPMF (saltedPRGRealSlice a B)] -
            Pr[evalAgainstOracle O.toPMF (saltedPRGIdealSlice a B)]| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (Fintype.card A : ℝ)⁻¹ * ∑ a : A,
          (((O.fixed.filter fun p => p.1 = a).card : ℝ) + (T : ℝ)) / (Fintype.card D : ℝ) := by
        gcongr with a
        simpa only [Game.coe_advantage, Game.coe_succProbability] using
          bfrom_saltedPRG_slice_le O a B (fun y => hB (a, y))
    _ = ((O.fixed.card : ℝ) / (Fintype.card A : ℝ) + (T : ℝ)) / (Fintype.card D : ℝ) := by
        have hsum : ∑ a : A, ((O.fixed.filter fun p => p.1 = a).card : ℝ) = (O.fixed.card : ℝ) := by
          exact_mod_cast sum_card_salt_slice O
        rw [← Finset.sum_div, Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        field_simp [hA_pos.ne']
    _ ≤ ((P : ℝ) / (Fintype.card A : ℝ) + (T : ℝ)) / (Fintype.card D : ℝ) := by
        gcongr
        exact_mod_cast O.card_le

/-- Upper bound on `bfromMaxAdvantage` for the salted PRG experiments. -/
theorem bfromMaxAdvantage_saltedPRG_le (P T : ℕ) :
    (bfromMaxAdvantage (A × D) R P T saltedPRGRealExp saltedPRGIdealExp : ℝ) ≤
      ((P : ℝ) / (Fintype.card A : ℝ) + (T : ℝ)) / (Fintype.card D : ℝ) := by
  let bound : ℝ≥0 :=
    ((P : ℝ≥0) / (Fintype.card A : ℝ≥0) + (T : ℝ≥0)) / (Fintype.card D : ℝ≥0)
  have hle : bfromMaxAdvantage (A × D) R P T saltedPRGRealExp saltedPRGIdealExp ≤ bound :=
    bfromMaxAdvantage_le fun O B hB => by
      rw [← NNReal.coe_le_coe]
      simpa [bound] using bfrom_saltedPRG_le O B hB
  simpa [bound] using NNReal.coe_le_coe.mpr hle

end BFROMBounds

/-! ### `AI-ROM` Salted PRG Distinguishing Bounds and Asymptotic Security -/

section AIROMBounds

variable {A D R : Type}
  [Fintype A] [Nonempty A] [DecidableEq A]
  [Fintype D] [Nonempty D] [DecidableEq D]
  [Fintype R] [Nonempty R]

/-- **`AI-ROM` Salted PRG Distinguishing Bound (sharp exponential presampling form).**
For any `(S, T)`-`AI-ROM` adversary against `A x D -> R`, any `P >= 1`, and any `slack > 0`,
the distinguishing advantage between `saltedPRGRealGame` and `saltedPRGIdealGame` is at most
`(P / |A| + T) / |D| + 2 * (1 - exp(-(log 2 * (S + slack) * (T + 1) / P))) + 2 ^ (-slack)`. -/
theorem airom_saltedPRG_exp_le {S T P : ℕ}
    (adv : AIROMAdversary (A × D) R S (A × R) Bool) (hadv : adv.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedPRGRealGame adv) (saltedPRGIdealGame adv) : ℝ) ≤
      ((P : ℝ) / (Fintype.card A : ℝ) + (T : ℝ)) / (Fintype.card D : ℝ) +
        2 * (1 - Real.exp (-(Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack) := by
  rw [saltedPRGRealGame_eq, saltedPRGIdealGame_eq]
  exact airom_to_bfrom_distinguish_exp_of_le saltedPRGRealExp saltedPRGIdealExp
    (fun _ hB => isQueryBounded_saltedPRGRealExp hB)
    (fun _ hB => (isQueryBounded_saltedPRGIdealExp hB).mono (Nat.le_succ T))
    adv hadv hP hslack fun O σ => bfrom_saltedPRG_le O (adv.online σ) (hadv.online_bounded σ)

/-- **`AI-ROM` Salted PRG Distinguishing Bound (linear presampling form).** -/
theorem airom_saltedPRG_le {S T P : ℕ}
    (adv : AIROMAdversary (A × D) R S (A × R) Bool) (hadv : adv.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedPRGRealGame adv) (saltedPRGIdealGame adv) : ℝ) ≤
      ((P : ℝ) / (Fintype.card A : ℝ) + (T : ℝ)) / (Fintype.card D : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  rw [saltedPRGRealGame_eq, saltedPRGIdealGame_eq]
  exact airom_to_bfrom_distinguish_of_le saltedPRGRealExp saltedPRGIdealExp
    (fun _ hB => isQueryBounded_saltedPRGRealExp hB)
    (fun _ hB => (isQueryBounded_saltedPRGIdealExp hB).mono (Nat.le_succ T))
    adv hadv hP hslack fun O σ => bfrom_saltedPRG_le O (adv.online σ) (hadv.online_bounded σ)

/-- **`AI-ROM` Salted PRG Distinguishing Bound (balanced `P` form).**
Choosing `P = ceil(sqrt((S + slack) * (T + 1) * |A| * |D|))` eliminates the presampling
parameter `P` and yields
`T / |D| + 3 * sqrt((S + slack) * (T + 1) / (|A| * |D|)) + 1 / (|A| * |D|) + 2 ^ (-slack)`. -/
theorem airom_saltedPRG_le_balanced {S T : ℕ}
    (adv : AIROMAdversary (A × D) R S (A × R) Bool) (hadv : adv.IsQueryBounded T)
    {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedPRGRealGame adv) (saltedPRGIdealGame adv) : ℝ) ≤
      (T : ℝ) / (Fintype.card D : ℝ) +
        3 * Real.sqrt (((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) /
          ((Fintype.card A : ℝ) * (Fintype.card D : ℝ))) +
        1 / ((Fintype.card A : ℝ) * (Fintype.card D : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  set a : ℝ := ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ)
  set b : ℝ := (Fintype.card A : ℝ) * (Fintype.card D : ℝ)
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  set x : ℝ := Real.sqrt (a * b)
  have hx_pos : 0 < x := Real.sqrt_pos.mpr (mul_pos ha_pos hb_pos)
  set P : ℕ := Nat.ceil x
  have hP_ge : 1 ≤ P := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hx_pos)
  have hx_le : x ≤ (P : ℝ) := Nat.le_ceil x
  have hP_le : (P : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx_pos.le).le
  have hmain := airom_saltedPRG_le adv hadv hP_ge hslack
  have hterm1 : (P : ℝ) / b ≤ Real.sqrt (a / b) + 1 / b := by
    calc (P : ℝ) / b ≤ (x + 1) / b := by gcongr
      _ = x / b + 1 / b := add_div x 1 b
      _ = Real.sqrt (a / b) + 1 / b := by
          congr 1
          rw [show x / b = Real.sqrt (a * b) / Real.sqrt (b ^ 2) by
            rw [Real.sqrt_sq hb_pos.le], ← Real.sqrt_div (mul_nonneg ha_pos.le hb_pos.le)]
          congr 1
          field_simp [hb_pos.ne']
  have hterm2 : a / (P : ℝ) ≤ Real.sqrt (a / b) := by
    calc a / (P : ℝ) ≤ a / x := by gcongr
      _ = Real.sqrt (a / b) := by
          rw [show a / x = Real.sqrt (a ^ 2) / Real.sqrt (a * b) by
            rw [Real.sqrt_sq ha_pos.le], ← Real.sqrt_div (sq_nonneg a)]
          congr 1
          field_simp [ha_pos.ne', hb_pos.ne']
  have hlog : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp two_pos).mpr
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have hlog_term : 2 * Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) ≤
      2 * Real.sqrt (a / b) := by
    have haP_nn : 0 ≤ a / (P : ℝ) := div_nonneg ha_pos.le (Nat.cast_nonneg P)
    calc 2 * Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)
        = (2 * Real.log 2) * (a / (P : ℝ)) := by
            dsimp only [a]
            ring
      _ ≤ 2 * (a / (P : ℝ)) := by nlinarith
      _ ≤ 2 * Real.sqrt (a / b) := by linarith
  have hsplit : ((P : ℝ) / (Fintype.card A : ℝ) + (T : ℝ)) / (Fintype.card D : ℝ) =
      (P : ℝ) / b + (T : ℝ) / (Fintype.card D : ℝ) := by
    dsimp only [b]
    rw [add_div, div_div]
  linarith

/-- **`AI-ROM` Salted PRG Preprocessing-Defeat Bound.** Whenever the salt space satisfies
`(S + slack) * (T + 1) <= |A|`, the dependence on advice `S` and query count `T` vanishes from
the square-root term, yielding `T / |D| + 3 / sqrt(|D|) + 1 / (|A| * |D|) + 2 ^ (-slack)`. -/
theorem airom_saltedPRG_le_defeat {S T : ℕ}
    (adv : AIROMAdversary (A × D) R S (A × R) Bool) (hadv : adv.IsQueryBounded T)
    {slack : ℝ} (hslack : 0 < slack)
    (hA : ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) ≤ (Fintype.card A : ℝ)) :
    (Game.advantage (saltedPRGRealGame adv) (saltedPRGIdealGame adv) : ℝ) ≤
      (T : ℝ) / (Fintype.card D : ℝ) +
        3 / Real.sqrt (Fintype.card D : ℝ) +
        1 / ((Fintype.card A : ℝ) * (Fintype.card D : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  have hA_pos : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have hD_pos : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos (α := D)
  have hfrac : ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) /
      ((Fintype.card A : ℝ) * (Fintype.card D : ℝ)) ≤ 1 / (Fintype.card D : ℝ) := by
    rw [div_le_div_iff₀ (mul_pos hA_pos hD_pos) hD_pos]
    nlinarith
  have hsqrt : 3 * Real.sqrt (((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) /
      ((Fintype.card A : ℝ) * (Fintype.card D : ℝ))) ≤ 3 / Real.sqrt (Fintype.card D : ℝ) := by
    have h1 : Real.sqrt (((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) /
        ((Fintype.card A : ℝ) * (Fintype.card D : ℝ))) ≤ 1 / Real.sqrt (Fintype.card D : ℝ) := by
      simpa only [Real.sqrt_div zero_le_one, Real.sqrt_one] using Real.sqrt_le_sqrt hfrac
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3)
  linarith [airom_saltedPRG_le_balanced adv hadv hslack]

end AIROMBounds

/-- **Asymptotic `AI-ROM` Salted PRG Security.** Any family of `(S n, T n)`-`AI-ROM` adversaries
with polynomially bounded online query count `T` has negligible distinguishing advantage between
`saltedPRGRealGame` and `saltedPRGIdealGame` whenever `2 ^ n <= |D n|` and the salt size absorbs
preprocessing via `(S n + (n + 1)) * (T n + 1) <= |A n|` (with no polynomial bound required on
`S n`). -/
theorem negligible_airom_saltedPRG
    {A D R : ℕ → Type}
    [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)] [∀ n, DecidableEq (A n)]
    [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)] [∀ n, DecidableEq (D n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)]
    {S T : ℕ → ℕ} (hT : PolynomiallyBounded T)
    (hcardD : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (D n))
    (hcardA : ∀ᶠ n in Filter.atTop, (S n + (n + 1)) * (T n + 1) ≤ Fintype.card (A n))
    (adv : ∀ n, AIROMAdversary (A n × D n) (R n) (S n) (A n × R n) Bool)
    (hadv : ∀ n, (adv n).IsQueryBounded (T n)) :
    Negligible (fun n =>
      Game.advantage (saltedPRGRealGame (adv n)) (saltedPRGIdealGame (adv n))) := by
  have hle : ∀ᶠ n in Filter.atTop,
      Game.advantage (saltedPRGRealGame (adv n)) (saltedPRGIdealGame (adv n)) ≤
        (T n : ℝ≥0) / (2 : ℝ≥0) ^ n +
          3 * ((2 : ℝ≥0) ^ (n / 2))⁻¹ +
          ((2 : ℝ≥0) ^ n)⁻¹ +
          ((2 : ℝ≥0) ^ (n + 1))⁻¹ := (hcardD.and hcardA).mono fun n ⟨hd, ha⟩ => by
    rw [← NNReal.coe_le_coe]
    have hslack : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hA_cond : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T n + 1 : ℕ) : ℝ) ≤
        (Fintype.card (A n) : ℝ) := by
      exact_mod_cast ha
    have hb := airom_saltedPRG_le_defeat (adv n) (hadv n) hslack hA_cond
    have hD_ge : (2 : ℝ) ^ n ≤ (Fintype.card (D n) : ℝ) := by exact_mod_cast hd
    have hA_ge : (1 : ℝ) ≤ (Fintype.card (A n) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := A n)
    have hsqrt_ge : (2 : ℝ) ^ (n / 2) ≤ Real.sqrt (Fintype.card (D n) : ℝ) := by
      refine (Real.le_sqrt (by positivity) (by positivity)).mpr ?_
      calc ((2 : ℝ) ^ (n / 2)) ^ 2 = (2 : ℝ) ^ (2 * (n / 2)) := by rw [← pow_mul, mul_comm]
        _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (Fintype.card (D n) : ℝ) := hD_ge
    have h1 : (T n : ℝ) / (Fintype.card (D n) : ℝ) ≤ (T n : ℝ) / (2 : ℝ) ^ n := by gcongr
    have h2 : 3 / Real.sqrt (Fintype.card (D n) : ℝ) ≤ 3 * ((2 : ℝ) ^ (n / 2))⁻¹ := by
      rw [← div_eq_mul_inv]
      gcongr
    have h3 : 1 / ((Fintype.card (A n) : ℝ) * (Fintype.card (D n) : ℝ)) ≤ ((2 : ℝ) ^ n)⁻¹ := by
      rw [one_div]
      refine inv_anti₀ (by positivity) ?_
      nlinarith
    have h4 : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) = ((2 : ℝ) ^ (n + 1))⁻¹ := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
    simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_pow,
      NNReal.coe_natCast, NNReal.coe_ofNat]
    linarith
  have hbase : Negligible (fun n : ℕ => ((2 : ℝ≥0) ^ n)⁻¹) := by negligible
  have hhalf : Negligible (fun n : ℕ => ((2 : ℝ≥0) ^ (n / 2))⁻¹) := hbase.div_const (by omega)
  have h1 : Negligible (fun n : ℕ => (T n : ℝ≥0) / (2 : ℝ≥0) ^ n) := by negligible
  have h2 : Negligible (fun n : ℕ => 3 * ((2 : ℝ≥0) ^ (n / 2))⁻¹) := hhalf.const_mul 3
  have h4 : Negligible (fun n : ℕ => ((2 : ℝ≥0) ^ (n + 1))⁻¹) := by negligible
  negligible eventually hle

/-! ### Unsalted Embedding and Zero-Query Fixed-Advice Separation -/

/-- Embed an unsalted PRG `AIROMAdversary` into the trivial salt space `A = Unit`. -/
@[expose] noncomputable def liftUnitSaltPRGAdversary {D R : Type} {S : ℕ}
    (adv : AIROMAdversary D R S R Bool) : AIROMAdversary (Unit × D) R S (Unit × R) Bool where
  preprocess H := adv.preprocess fun d => H ((), d)
  online σ p := ProbOracleComp.simulate (fun d => ProbOracleComp.query ((), d)) (adv.online σ p.2)

/-- `liftUnitSaltPRGAdversary` preserves the online query bound `T`. -/
theorem liftUnitSaltPRGAdversary_isQueryBounded {D R : Type} {S T : ℕ}
    {adv : AIROMAdversary D R S R Bool} (hadv : adv.IsQueryBounded T) :
    (liftUnitSaltPRGAdversary adv).IsQueryBounded T :=
  AIROMAdversary.isQueryBounded_of_forall fun σ p =>
    (hadv.online_bounded σ p.2).simulate fun _ => IsQueryBounded.query _

/-- Running `saltedPRGRealGame` at `A = Unit` on a lifted adversary matches `roPRGRealGame`. -/
theorem saltedPRGRealGame_liftUnitSalt {D R : Type} [Fintype D] [Nonempty D] [DecidableEq D]
    [Fintype R] [Nonempty R] {S : ℕ} (adv : AIROMAdversary D R S R Bool) :
    saltedPRGRealGame (liftUnitSaltPRGAdversary adv) = roPRGRealGame adv := by
  rw [saltedPRGRealGame_eq, roPRGRealGame_eq, airomGame, airomGame, uniformOracle, uniformOracle]
  let e : (Unit × D → R) ≃ (D → R) := Equiv.arrowCongr (Equiv.punitProd D) (Equiv.refl R)
  refine Probability.PMF.uniformOfFintype_bind_bijective e.bijective fun H => ?_
  have hunit : ($ᵗ Unit : ProbComp Unit).eval = PMF.pure () := by
    ext u
    cases u
    simp [ProbComp.eval_uniform, PMF.uniformOfFintype_apply, PMF.pure_apply]
  unfold saltedPRGRealExp roPRGRealExp liftUnitSaltPRGAdversary
  simp only [run_bind, run_sample, run_query, run_simulate, ProbComp.eval_bind,
    hunit, PMF.pure_bind]
  rfl

/-- Running `saltedPRGIdealGame` at `A = Unit` on a lifted adversary matches `roPRGIdealGame`. -/
theorem saltedPRGIdealGame_liftUnitSalt {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] {S : ℕ} (adv : AIROMAdversary D R S R Bool) :
    saltedPRGIdealGame (liftUnitSaltPRGAdversary adv) = roPRGIdealGame adv := by
  rw [saltedPRGIdealGame_eq, roPRGIdealGame_eq, airomGame, airomGame, uniformOracle, uniformOracle]
  let e : (Unit × D → R) ≃ (D → R) := Equiv.arrowCongr (Equiv.punitProd D) (Equiv.refl R)
  refine Probability.PMF.uniformOfFintype_bind_bijective e.bijective fun H => ?_
  have hunit : ($ᵗ Unit : ProbComp Unit).eval = PMF.pure () := by
    ext u
    cases u
    simp [ProbComp.eval_uniform, PMF.uniformOfFintype_apply, PMF.pure_apply]
  unfold saltedPRGIdealExp roPRGIdealExp liftUnitSaltPRGAdversary
  simp only [run_bind, run_sample, run_query, run_simulate, ProbComp.eval_bind,
    hunit, PMF.pure_bind]
  rfl

private noncomputable def finsetBitStringEmb {R : Type} [Fintype R] {S : ℕ}
    (hS : Fintype.card R ≤ S) : Finset R ↪ BitString S :=
  open scoped Classical in
  let hcard : Fintype.card (Finset R) ≤ Fintype.card (BitString S) := by
    simpa [BitString, Fintype.card_finset, Fintype.card_bool] using
      Nat.pow_le_pow_right (by omega : 0 < 2) hS
  Classical.choice (Function.Embedding.nonempty_of_card_le hcard)

/-- Zero-query fixed-advice distinguisher for the unsalted PRG: whenever `|R| <= S`, the offline
preprocessing step stores the image finset `Finset.univ.image H : Finset R` in `S` advice bits,
and the online stage accepts iff the challenge `y` lies in that image. -/
noncomputable def unsaltedPRGImageAdversary {D R : Type} [Fintype D] [Fintype R]
    [DecidableEq R] {S : ℕ} (hS : Fintype.card R ≤ S) :
    AIROMAdversary D R S R Bool :=
  let emb := finsetBitStringEmb hS
  { preprocess := fun H => emb (Finset.univ.image H)
    online := fun σ y => pure (decide (y ∈ Function.invFun emb σ)) }

/-- `unsaltedPRGImageAdversary` makes zero online oracle queries. -/
@[simp]
theorem unsaltedPRGImageAdversary_isQueryBounded {D R : Type} [Fintype D] [Fintype R]
    [DecidableEq R] {S : ℕ} (hS : Fintype.card R ≤ S) :
    (unsaltedPRGImageAdversary (D := D) hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- In the unsalted real PRG game, `unsaltedPRGImageAdversary` accepts with probability `1`. -/
theorem succProbability_roPRGRealGame_imageAdversary {D R : Type} [Fintype D] [Nonempty D]
    [DecidableEq D] [Fintype R] [Nonempty R] [DecidableEq R] {S : ℕ} (hS : Fintype.card R ≤ S) :
    Game.succProbability (roPRGRealGame (unsaltedPRGImageAdversary (D := D) hS)) = 1 := by
  let emb := finsetBitStringEmb hS
  have hgame : roPRGRealGame (unsaltedPRGImageAdversary (D := D) hS) = PMF.pure true := by
    unfold roPRGRealGame airomGame roPRGRealExp unsaltedPRGImageAdversary
    simp only [run_bind, run_sample, run_query, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun s _ => ?_).trans
      (PMF.bind_const _ _)
    have hinv := Function.leftInverse_invFun emb.injective (Finset.univ.image H)
    change PMF.pure (decide (H s ∈ Function.invFun emb (emb (Finset.univ.image H)))) = PMF.pure true
    rw [hinv, decide_eq_true (Finset.mem_image_of_mem H (Finset.mem_univ s))]
  rw [hgame]
  simp [Game.succProbability]

/-- In the unsalted ideal PRG game, `unsaltedPRGImageAdversary` accepts with probability at most
`|D| / |R|`. -/
theorem succProbability_roPRGIdealGame_imageAdversary_le {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] [DecidableEq R] {S : ℕ} (hS : Fintype.card R ≤ S) :
    (Game.succProbability (roPRGIdealGame (unsaltedPRGImageAdversary (D := D) hS)) : ℝ) ≤
      (Fintype.card D : ℝ) / (Fintype.card R : ℝ) := by
  let emb := finsetBitStringEmb hS
  rw [Game.coe_succProbability, roPRGIdealGame_eq, airomGame, Probability.PMF.bind_apply_toReal]
  calc ∑ H : D → R, ((uniformOracle D R) H).toReal *
          Pr[(roPRGIdealExp ((unsaltedPRGImageAdversary hS).online
            ((unsaltedPRGImageAdversary hS).preprocess H))).run fun x => pure (H x)]
      ≤ ∑ H : D → R, ((uniformOracle D R) H).toReal *
          ((Fintype.card D : ℝ) / (Fintype.card R : ℝ)) := by
        refine Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hinv := Function.leftInverse_invFun emb.injective (Finset.univ.image H)
        unfold roPRGIdealExp unsaltedPRGImageAdversary
        simp only [run_bind, run_sample, run_pure, ProbComp.probability_bind,
          ProbComp.eval_uniform, ProbComp.eval_pure, Probability.PMF.uniformOfFintype_apply_toReal]
        rw [← Finset.mul_sum, show (∑ y : R, Pr[PMF.pure (decide (y ∈ Function.invFun emb
          (emb (Finset.univ.image H))))]) = ((Finset.univ.image H).card : ℝ) by
          rw [hinv]
          trans ∑ y : R, if y ∈ Finset.univ.image H then (1 : ℝ) else 0
          · exact Finset.sum_congr rfl fun y _ => by
              by_cases hy : y ∈ Finset.univ.image H <;> simp [hy]
          · simp, inv_mul_eq_div]
        gcongr
        have hc : (Finset.univ.image H).card ≤ Fintype.card D :=
          (Finset.card_image_le).trans_eq Finset.card_univ
        exact_mod_cast hc
    _ = (Fintype.card D : ℝ) / (Fintype.card R : ℝ) := by
        rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

/-- **Unsalted Zero-Query Fixed-Advice Separation.** Whenever `|R| <= S`, the zero-query
`unsaltedPRGImageAdversary` distinguishes the unsalted PRG from uniform with advantage at least
`1 - |D| / |R|`. -/
theorem advantage_roPRG_imageAdversary_ge {D R : Type} [Fintype D] [Nonempty D] [DecidableEq D]
    [Fintype R] [Nonempty R] [DecidableEq R] {S : ℕ} (hS : Fintype.card R ≤ S) :
    1 - (Fintype.card D : ℝ) / (Fintype.card R : ℝ) ≤
      (Game.advantage (roPRGRealGame (unsaltedPRGImageAdversary (D := D) hS))
        (roPRGIdealGame (unsaltedPRGImageAdversary (D := D) hS)) : ℝ) := by
  rw [Game.coe_advantage, succProbability_roPRGRealGame_imageAdversary hS, NNReal.coe_one]
  have hideal := succProbability_roPRGIdealGame_imageAdversary_le (D := D) hS
  have hle1 : (Game.succProbability (roPRGIdealGame (unsaltedPRGImageAdversary (D := D) hS)) : ℝ) ≤
      1 := NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
  rw [abs_of_nonneg (sub_nonneg.mpr hle1)]
  linarith

/-! ### Checked Concrete Non-Vacuity and Separation Witnesses -/

/-- Concrete separation between unsalted and salted length-expanding PRGs on
`BitString 12 -> BitString 13` with advice `S = 8192 = |BitString 13|`:
* Without salting (equivalently at `A = Unit`), `unsaltedPRGImageAdversary` uses `0` queries and
  achieves advantage `>= 1 / 2`.
* With a 22-bit salt `A = BitString 22`, every `(8192, 1)`-`AI-ROM` adversary has advantage
  `< 1 / 16`. -/
private example
    (adv : AIROMAdversary (BitString 22 × BitString 12) (BitString 13) 8192
      (BitString 22 × BitString 13) Bool)
    (hadv : adv.IsQueryBounded 1) :
    (∃ (u : AIROMAdversary (BitString 12) (BitString 13) 8192 (BitString 13) Bool),
      u.IsQueryBounded 0 ∧
      (1 : ℝ) / 2 ≤ (Game.advantage (roPRGRealGame u) (roPRGIdealGame u) : ℝ) ∧
      (1 : ℝ) / 2 ≤ (Game.advantage (saltedPRGRealGame (liftUnitSaltPRGAdversary u))
        (saltedPRGIdealGame (liftUnitSaltPRGAdversary u)) : ℝ)) ∧
    (Game.advantage (saltedPRGRealGame adv) (saltedPRGIdealGame adv) : ℝ) < 1 / 16 := by
  have hS : Fintype.card (BitString 13) ≤ 8192 := by simp [BitString]
  have hD : Fintype.card (BitString 12) = 4096 := by simp [BitString]
  have hR : Fintype.card (BitString 13) = 8192 := by simp [BitString]
  have hA : Fintype.card (BitString 22) = 2 ^ 22 := by simp [BitString]
  refine ⟨⟨unsaltedPRGImageAdversary hS, unsaltedPRGImageAdversary_isQueryBounded hS, ?_, ?_⟩, ?_⟩
  · have h := advantage_roPRG_imageAdversary_ge (D := BitString 12) hS
    rw [hD, hR] at h
    linarith
  · rw [saltedPRGRealGame_liftUnitSalt, saltedPRGIdealGame_liftUnitSalt]
    have h := advantage_roPRG_imageAdversary_ge (D := BitString 12) hS
    rw [hD, hR] at h
    linarith
  · have hb := airom_saltedPRG_le_defeat adv hadv (slack := 8) (by norm_num) (by
      rw [hA]
      norm_num)
    have hsqrt : Real.sqrt (Fintype.card (BitString 12) : ℝ) = 64 := by
      rw [hD, show ((4096 : ℕ) : ℝ) = (64 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h2pow : (2 : ℝ) ^ (-(8 : ℝ)) = 1 / 256 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hsqrt, hD, hA, h2pow] at hb
    linarith

/-- Non-triviality witness: `saltedPRGRealExp` and `saltedPRGIdealExp` are genuinely distinct
experiments at `A = Unit`, `D = BitString 1`, `R = BitString 2`. -/
private example :
    (saltedPRGRealExp (A := Unit) (D := BitString 1) (R := BitString 2)) ≠ saltedPRGIdealExp := by
  intro heq
  have hS : Fintype.card (BitString 2) ≤ 4 := by simp [BitString]
  let u := liftUnitSaltPRGAdversary (unsaltedPRGImageAdversary (D := BitString 1) hS)
  have hgame : saltedPRGRealGame u = saltedPRGIdealGame u := by
    simp [saltedPRGRealGame_eq, saltedPRGIdealGame_eq, airomGame, heq]
  have hzero : (Game.advantage (saltedPRGRealGame u) (saltedPRGIdealGame u) : ℝ) = 0 := by
    rw [hgame, Game.coe_advantage, sub_self, abs_zero]
  rw [saltedPRGRealGame_liftUnitSalt, saltedPRGIdealGame_liftUnitSalt] at hzero
  have hge := advantage_roPRG_imageAdversary_ge (D := BitString 1) hS
  have hD : Fintype.card (BitString 1) = 2 := by simp [BitString]
  have hR : Fintype.card (BitString 2) = 4 := by simp [BitString]
  rw [hD, hR] at hge
  linarith

end Cslib.Crypto.AIROM
