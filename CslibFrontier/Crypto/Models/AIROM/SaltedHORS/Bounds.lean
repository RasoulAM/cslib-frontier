/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Models.AIROM.SaltedHORS.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedHORS.Reduction
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete and Asymptotic `AI-ROM` Security Bounds for Salted HORS

Lifts the unconditional `(P, T)`-`BF-ROM` bound in
`CslibFrontier.Crypto.Models.AIROM.SaltedHORS.Reduction` to concrete `(S_adv, T)`-`AI-ROM` bounds
(exponential presampling, multiplicative-factor-2 regime, balanced square-root bounds via
`SaltedSlice.airom_sqrt_of_two_mul_le` and `SaltedSlice.airom_sqrt_of_exp_le`, and junk-free
pure-ROM `S_adv = 0` corollaries without `P` or `slack`) as well as asymptotic `Negligible` lifts
via `Filter.Eventually` with no redundant salt-size lower bound.

## Main results

* `Cslib.Crypto.AIROM.SaltedHORS.airom_saltedHorsUncovered_le`,
  `Cslib.Crypto.AIROM.SaltedHORS.airom_saltedHorsUncovered_le_two`,
  `Cslib.Crypto.AIROM.SaltedHORS.airom_saltedHorsUncovered_sqrt_two_mul_le`,
  `Cslib.Crypto.AIROM.SaltedHORS.airom_saltedHorsUncovered_sqrt_exp_le`,
  `Cslib.Crypto.AIROM.SaltedHORS.airom_saltedHorsUncovered_zero_advice_le`: unconditional
  concrete `AI-ROM` and pure-ROM bounds for `saltedHorsUncoveredGame`.
* `Cslib.Crypto.AIROM.SaltedHORS.airom_saltedHors_le`,
  `Cslib.Crypto.AIROM.SaltedHORS.airom_saltedHors_le_two`,
  `Cslib.Crypto.AIROM.SaltedHORS.airom_saltedHors_sqrt_two_mul_le`,
  `Cslib.Crypto.AIROM.SaltedHORS.airom_saltedHors_sqrt_exp_le`,
  `Cslib.Crypto.AIROM.SaltedHORS.airom_saltedHors_zero_advice_le`: matching standard `EUF-r-CMA`
  corollaries under `IsSubsetResilient S r`.
* `Cslib.Crypto.AIROM.SaltedHORS.negligible_airom_saltedHorsUncovered`,
  `Cslib.Crypto.AIROM.SaltedHORS.negligible_airom_saltedHors`: asymptotic `Negligible` `EUF-r-CMA`
  theorems without redundant `hSalt` lower bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedHORS

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Concrete `AI-ROM` and Pure-ROM Bounds -/

section Concrete

variable {Salt K R Msg State : Type} {t k : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype R] [Nonempty R] [DecidableEq R]
  [DecidableEq Msg]

omit [DecidableEq Salt] [DecidableEq K] [DecidableEq R] in
private theorem effective_sk_pos :
    0 < ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ) * (Fintype.card R : ℝ)) /
      ((Fintype.card K : ℝ) + (Fintype.card R : ℝ)) := by
  have hSalt : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  positivity

omit [DecidableEq Salt] [DecidableEq K] [DecidableEq R] in
private theorem div_effective_sk_eq (x : ℝ) :
    x / (((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ) * (Fintype.card R : ℝ)) /
      ((Fintype.card K : ℝ) + (Fintype.card R : ℝ))) =
    x / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
      x / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) := by
  have hSalt : (Fintype.card Salt : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hK : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hR : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hSalt, hK, hR]
  ring

/-- **General Exponential `AI-ROM` Salted HORS Bound (uncovered-index `EUF-r-CMA`).**
Requires `1 <= P` and `0 < slack`; valid for all `t, k, r, S_adv, T : Nat`. -/
public theorem airom_saltedHorsUncovered_le {S_adv r T P : ℕ}
    (S : Msg → Fin k → Fin t)
    (A : AIROMAdversary (Salt × Fin t × K) R S_adv
      (HorsChallenge Salt t k K R State) (HorsQuery Msg k K State))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedHorsUncoveredGame S r A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S_adv : ℝ) + slack) *
          ((t + (r + 1) * T + k : ℕ) : ℝ) / (P : ℝ)) *
        ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
          (((r + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) +
          (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
          (((r + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  unfold saltedHorsUncoveredGame
  exact airom_to_bfrom_search_of_le (saltedHorsUncoveredExp S r)
    (fun _ hB => isQueryBounded_saltedHorsUncoveredExp S hB) A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedHorsUncovered_le S O (A.online σ) (hA.online_bounded σ)

/-- **Regime-2 `AI-ROM` Salted HORS Bound (uncovered-index `EUF-r-CMA`).**
Valid whenever `(S_adv + slack) * (t + (r + 1) * T + k) <= P` (including `T_exp = 0, P = 0`). -/
public theorem airom_saltedHorsUncovered_le_two {S_adv r T P : ℕ}
    (S : Msg → Fin k → Fin t)
    (A : AIROMAdversary (Salt × Fin t × K) R S_adv
      (HorsChallenge Salt t k K R State) (HorsQuery Msg k K State))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S_adv : ℝ) + slack) * ((t + (r + 1) * T + k : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedHorsUncoveredGame S r A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
          (((r + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) +
          (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
          (((r + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  let bound : ℝ≥0 :=
    (P : ℝ≥0) / ((Fintype.card Salt : ℝ≥0) * (Fintype.card K : ℝ≥0)) +
      (((r + 1) * T + 1 : ℕ) : ℝ≥0) / (Fintype.card K : ℝ≥0) +
      (P : ℝ≥0) / ((Fintype.card Salt : ℝ≥0) * (Fintype.card R : ℝ≥0)) +
      (((r + 1) * T + 1 : ℕ) : ℝ≥0) / (Fintype.card R : ℝ≥0)
  have hbf : (bfromMaxSucc (Salt × Fin t × K) R P T
      (saltedHorsUncoveredExp (State := State) S r) : ℝ) ≤ (bound : ℝ) := by
    have hle : bfromMaxSucc (Salt × Fin t × K) R P T
        (saltedHorsUncoveredExp (State := State) S r) ≤ bound :=
      bfromMaxSucc_le fun O B hB => by
        rw [← NNReal.coe_le_coe]
        simpa [bound] using bfrom_saltedHorsUncovered_le S O B hB
    exact_mod_cast hle
  unfold saltedHorsUncoveredGame
  refine (airom_to_bfrom_search_two (saltedHorsUncoveredExp S r)
    (fun _ hB => isQueryBounded_saltedHorsUncoveredExp S hB) A hA hslack hregime).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hbf zero_le_two)
    (le_refl ((2 : ℝ) ^ (-slack)))).trans_eq ?_
  simp only [bound, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast,
    NNReal.coe_one, Nat.cast_add, Nat.cast_mul, Nat.cast_one]

/-- **Balanced Square-Root `AI-ROM` Salted HORS Bound (multiplicative form).**
Obtained from `airom_saltedHorsUncovered_le_two` via `SaltedSlice.airom_sqrt_of_two_mul_le`,
with effective salt-key size `SK = (|Salt| * |K| * |R|) / (|K| + |R|)` and no free parameter `P`. -/
public theorem airom_saltedHorsUncovered_sqrt_two_mul_le {S_adv r T : ℕ}
    (S : Msg → Fin k → Fin t)
    (A : AIROMAdversary (Salt × Fin t × K) R S_adv
      (HorsChallenge Salt t k K R State) (HorsQuery Msg k K State))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let SK : ℝ := ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ) * (Fintype.card R : ℝ)) /
      ((Fintype.card K : ℝ) + (Fintype.card R : ℝ))
    let num : ℝ := ((S_adv : ℝ) + slack) * ((t + (r + 1) * T + k : ℕ) : ℝ)
    let rest : ℝ := (((r + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) +
      (((r + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)
    (Game.succProbability (saltedHorsUncoveredGame S r A) : ℝ) ≤
      2 * (Real.sqrt (num / SK) + 1 / SK + rest) + (2 : ℝ) ^ (-slack) := by
  intro SK num rest
  refine airom_sqrt_of_two_mul_le (SK := SK) (num := num) (rest := rest)
    effective_sk_pos (by positivity)
    (NNReal.coe_le_one.mpr (Game.succProbability_le_one _))
    (by positivity) fun P _ hnum => ?_
  refine (airom_saltedHorsUncovered_le_two S A hA hslack hnum).trans_eq ?_
  have hP := div_effective_sk_eq (Salt := Salt) (K := K) (R := R) (P : ℝ)
  dsimp only [SK, rest]
  linarith

/-- **Sharp Balanced Square-Root `AI-ROM` Salted HORS Bound (exponential-distinguishing form).**
Applies `airom_to_bfrom_distinguish_exp_of_le` against the constant-`false` experiment and optimizes
`P` via `SaltedSlice.airom_sqrt_of_exp_le`, achieving leading constant `1` on `1 / SK + rest`. -/
public theorem airom_saltedHorsUncovered_sqrt_exp_le {S_adv r T : ℕ}
    (S : Msg → Fin k → Fin t)
    (A : AIROMAdversary (Salt × Fin t × K) R S_adv
      (HorsChallenge Salt t k K R State) (HorsQuery Msg k K State))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let SK : ℝ := ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ) * (Fintype.card R : ℝ)) /
      ((Fintype.card K : ℝ) + (Fintype.card R : ℝ))
    let num : ℝ := ((S_adv : ℝ) + slack) * ((t + (r + 1) * T + k : ℕ) : ℝ)
    let rest : ℝ := (((r + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) +
      (((r + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)
    (Game.succProbability (saltedHorsUncoveredGame S r A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (num / SK) + 1 / SK + rest + (2 : ℝ) ^ (-slack) := by
  intro SK num rest
  refine airom_sqrt_of_exp_le (SK := SK) (num := num) (rest := rest)
    effective_sk_pos (by positivity) fun P hP => ?_
  have hfalse (G : Game) : Game.advantage G (PMF.pure false) = Game.succProbability G := by
    simp [Game.advantage, Game.succProbability]
  have hgame_false : airomGame (fun _ => (pure false : ProbOracleComp _ Bool)) A =
      PMF.pure false := by
    simp [airomGame, PMF.bind_const]
  have hbfrom_false (O : BitFixingOracle (Salt × Fin t × K) R P) (σ : BitString S_adv) :
      bfromGame O (fun _ => (pure false : ProbOracleComp _ Bool)) (A.online σ) =
        PMF.pure false := by
    simp [bfromGame, evalAgainstOracle_pure]
  have hd := airom_to_bfrom_distinguish_exp_of_le
    (saltedHorsUncoveredExp S r) (fun _ => pure false)
    (fun _ hB => isQueryBounded_saltedHorsUncoveredExp S hB)
    (fun _ _ => .pure false _)
    A hA hP hslack (ε := (P : ℝ) / SK + rest) fun O σ => by
      rw [hbfrom_false, hfalse, Game.coe_succProbability]
      refine (bfrom_saltedHorsUncovered_le S O (A.online σ) (hA.online_bounded σ)).trans_eq ?_
      have hPeq := div_effective_sk_eq (Salt := Salt) (K := K) (R := R) (P : ℝ)
      dsimp only [SK, rest]
      linarith
  rw [hgame_false, hfalse] at hd
  simpa only [saltedHorsUncoveredGame, num, SK, rest, mul_assoc] using hd

/-- **Junk-Free Pure-ROM (`S_adv = 0`) Salted HORS Bound (uncovered-index `EUF-r-CMA`).**
Contains no `P`, no `slack`, and no division by `P`. -/
public theorem airom_saltedHorsUncovered_zero_advice_le {r T : ℕ}
    (S : Msg → Fin k → Fin t)
    (A : AIROMAdversary (Salt × Fin t × K) R 0
      (HorsChallenge Salt t k K R State) (HorsQuery Msg k K State))
    (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedHorsUncoveredGame S r A) : ℝ) ≤
      (((r + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (((r + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  let O₀ : BitFixingOracle (Salt × Fin t × K) R 0 :=
    ⟨∅, le_rfl, fun _ => Classical.choice ‹Nonempty R›⟩
  rw [saltedHorsUncoveredGame, airomGame_zero_advice_eq_bfromGame _ A _ Fin.elim0]
  simpa using bfrom_saltedHorsUncovered_le S O₀ (A.online Fin.elim0) (hA.online_bounded Fin.elim0)

/-- **General Exponential `AI-ROM` Salted HORS Standard `EUF-r-CMA` Bound.**
Under `IsSubsetResilient S r`, lifts `airom_saltedHorsUncovered_le` to `saltedHorsGame`. -/
public theorem airom_saltedHors_le {S_adv r T P : ℕ}
    {S : Msg → Fin k → Fin t} (hres : IsSubsetResilient S r)
    (A : AIROMAdversary (Salt × Fin t × K) R S_adv
      (HorsChallenge Salt t k K R State) (HorsQuery Msg k K State))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedHorsGame S r A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S_adv : ℝ) + slack) *
          ((t + (r + 1) * T + k : ℕ) : ℝ) / (P : ℝ)) *
        ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
          (((r + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) +
          (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
          (((r + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  rw [saltedHorsGame_eq_uncovered_of_isSubsetResilient hres]
  exact airom_saltedHorsUncovered_le S A hA hP hslack

/-- **Regime-2 `AI-ROM` Salted HORS Standard `EUF-r-CMA` Bound.** -/
public theorem airom_saltedHors_le_two {S_adv r T P : ℕ}
    {S : Msg → Fin k → Fin t} (hres : IsSubsetResilient S r)
    (A : AIROMAdversary (Salt × Fin t × K) R S_adv
      (HorsChallenge Salt t k K R State) (HorsQuery Msg k K State))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S_adv : ℝ) + slack) * ((t + (r + 1) * T + k : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedHorsGame S r A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
          (((r + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) +
          (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
          (((r + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  rw [saltedHorsGame_eq_uncovered_of_isSubsetResilient hres]
  exact airom_saltedHorsUncovered_le_two S A hA hslack hregime

/-- **Balanced Square-Root `AI-ROM` Salted HORS Standard `EUF-r-CMA` Bound (multiplicative).** -/
public theorem airom_saltedHors_sqrt_two_mul_le {S_adv r T : ℕ}
    {S : Msg → Fin k → Fin t} (hres : IsSubsetResilient S r)
    (A : AIROMAdversary (Salt × Fin t × K) R S_adv
      (HorsChallenge Salt t k K R State) (HorsQuery Msg k K State))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let SK : ℝ := ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ) * (Fintype.card R : ℝ)) /
      ((Fintype.card K : ℝ) + (Fintype.card R : ℝ))
    let num : ℝ := ((S_adv : ℝ) + slack) * ((t + (r + 1) * T + k : ℕ) : ℝ)
    let rest : ℝ := (((r + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) +
      (((r + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)
    (Game.succProbability (saltedHorsGame S r A) : ℝ) ≤
      2 * (Real.sqrt (num / SK) + 1 / SK + rest) + (2 : ℝ) ^ (-slack) := by
  rw [saltedHorsGame_eq_uncovered_of_isSubsetResilient hres]
  exact airom_saltedHorsUncovered_sqrt_two_mul_le S A hA hslack

/-- **Sharp Balanced Square-Root `AI-ROM` Salted HORS Standard `EUF-r-CMA` Bound.** -/
public theorem airom_saltedHors_sqrt_exp_le {S_adv r T : ℕ}
    {S : Msg → Fin k → Fin t} (hres : IsSubsetResilient S r)
    (A : AIROMAdversary (Salt × Fin t × K) R S_adv
      (HorsChallenge Salt t k K R State) (HorsQuery Msg k K State))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let SK : ℝ := ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ) * (Fintype.card R : ℝ)) /
      ((Fintype.card K : ℝ) + (Fintype.card R : ℝ))
    let num : ℝ := ((S_adv : ℝ) + slack) * ((t + (r + 1) * T + k : ℕ) : ℝ)
    let rest : ℝ := (((r + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) +
      (((r + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)
    (Game.succProbability (saltedHorsGame S r A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (num / SK) + 1 / SK + rest + (2 : ℝ) ^ (-slack) := by
  rw [saltedHorsGame_eq_uncovered_of_isSubsetResilient hres]
  exact airom_saltedHorsUncovered_sqrt_exp_le S A hA hslack

/-- **Junk-Free Pure-ROM (`S_adv = 0`) Salted HORS Standard `EUF-r-CMA` Bound.** -/
public theorem airom_saltedHors_zero_advice_le {r T : ℕ}
    {S : Msg → Fin k → Fin t} (hres : IsSubsetResilient S r)
    (A : AIROMAdversary (Salt × Fin t × K) R 0
      (HorsChallenge Salt t k K R State) (HorsQuery Msg k K State))
    (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedHorsGame S r A) : ℝ) ≤
      (((r + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (((r + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  rw [saltedHorsGame_eq_uncovered_of_isSubsetResilient hres]
  exact airom_saltedHorsUncovered_zero_advice_le S A hA

end Concrete

/-! ### Asymptotic `Negligible` `EUF-r-CMA` Lifts -/

/-- **Asymptotic Unconditional `AI-ROM` Salted HORS `EUF-r-CMA` Security.**
For polynomially bounded `t, k, r, T`, arbitrary advice `S_adv` with negligible
`S_adv n / (|Salt n| * |K n|)` and `S_adv n / (|Salt n| * |R n|)`, and eventually
`2 ^ n <= |K n|` and `2 ^ n <= |R n|`, every adversary family has negligible uncovered-index forgery
probability. No redundant salt-size lower bound is required. -/
public theorem negligible_airom_saltedHorsUncovered
    {Salt K R Msg State : ℕ → Type} {t k : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]
    [∀ n, DecidableEq (Msg n)]
    {S_adv r T : ℕ → ℕ}
    (ht : PolynomiallyBounded t) (hk : PolynomiallyBounded k)
    (hr : PolynomiallyBounded r) (hT : PolynomiallyBounded T)
    (hSK : Negligible (fun n =>
      (S_adv n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hSR : Negligible (fun n =>
      (S_adv n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (R n) : ℝ≥0))))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hR : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (R n))
    (S : ∀ n, Msg n → Fin (k n) → Fin (t n))
    (A : ∀ n, AIROMAdversary (Salt n × Fin (t n) × K n) (R n) (S_adv n)
      (HorsChallenge (Salt n) (t n) (k n) (K n) (R n) (State n))
      (HorsQuery (Msg n) (k n) (K n) (State n)))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedHorsUncoveredGame (S n) (r n) (A n))) := by
  let Texp : ℕ → ℕ := fun n => t n + (r n + 1) * T n + k n
  let Qtot : ℕ → ℕ := fun n => (r n + 1) * T n + 1
  let polyS : ℕ → ℕ := fun n => 2 * Texp n
  let polyD : ℕ → ℕ := fun n => 4 * ((n + 1) * Texp n + Qtot n)
  have hTexp : PolynomiallyBounded Texp := (ht.add ((hr.add (.const 1)).mul hT)).add hk
  have hQtot : PolynomiallyBounded Qtot := ((hr.add (.const 1)).mul hT).add (.const 1)
  have hpolyS : PolynomiallyBounded polyS := (PolynomiallyBounded.const 2).mul hTexp
  have hpolyD : PolynomiallyBounded polyD := (PolynomiallyBounded.const 4).mul
    (((PolynomiallyBounded.id.add (.const 1)).mul hTexp).add hQtot)
  have hneg : Negligible (fun n =>
      (polyS n : ℝ≥0) * ((S_adv n : ℝ≥0) /
          ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))) +
        (polyS n : ℝ≥0) * ((S_adv n : ℝ≥0) /
          ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (R n) : ℝ≥0))) +
        (polyD n : ℝ≥0) / (2 : ℝ≥0) ^ n + ((2 : ℝ≥0) ^ (n + 1))⁻¹) :=
    (((hSK.polynomiallyBounded_mul hpolyS).add (hSR.polynomiallyBounded_mul hpolyS)).add
      (by negligible)).add (by negligible)
  refine negligible_of_eventually_le hneg ?_
  filter_upwards [hK, hR, hA] with n hKn hRn hAn
  let P : ℕ := (S_adv n + (n + 1)) * Texp n
  have hb := airom_saltedHorsUncovered_le_two (r := r n) (S n) (A n) hAn (P := P)
    (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)
    (le_of_eq (by
      simp only [P, Texp]
      push_cast
      ring))
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
  have hSalt1 : (1 : ℝ) ≤ (Fintype.card (Salt n) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Salt n)
  have hKn' : (2 : ℝ) ^ n ≤ (Fintype.card (K n) : ℝ) := by exact_mod_cast hKn
  have hRn' : (2 : ℝ) ^ n ≤ (Fintype.card (R n) : ℝ) := by exact_mod_cast hRn
  have hSKn : (2 : ℝ) ^ n ≤ (Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ) := by nlinarith
  have hSRn : (2 : ℝ) ^ n ≤ (Fintype.card (Salt n) : ℝ) * (Fintype.card (R n) : ℝ) := by nlinarith
  have hsplit C : 2 * ((P : ℝ) / C) =
      (polyS n : ℝ) * ((S_adv n : ℝ) / C) + 2 * (((n + 1) * Texp n : ℕ) : ℝ) / C := by
    simp only [P, polyS]
    push_cast
    ring
  have hrest :
      2 * (((n + 1) * Texp n : ℕ) : ℝ) /
          ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) +
        2 * (((n + 1) * Texp n : ℕ) : ℝ) /
          ((Fintype.card (Salt n) : ℝ) * (Fintype.card (R n) : ℝ)) +
        2 * ((Qtot n : ℝ) / (Fintype.card (K n) : ℝ)) +
        2 * ((Qtot n : ℝ) / (Fintype.card (R n) : ℝ)) ≤ (polyD n : ℝ) / (2 : ℝ) ^ n :=
    (show _ ≤ 2 * (((n + 1) * Texp n : ℕ) : ℝ) / (2 : ℝ) ^ n +
        2 * (((n + 1) * Texp n : ℕ) : ℝ) / (2 : ℝ) ^ n +
        2 * ((Qtot n : ℝ) / (2 : ℝ) ^ n) + 2 * ((Qtot n : ℝ) / (2 : ℝ) ^ n) by gcongr).trans_eq
      (by
        dsimp only [polyD]
        push_cast
        ring)
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_inv, NNReal.coe_pow,
    NNReal.coe_natCast, NNReal.coe_ofNat]
  linarith [hsplit ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)),
    hsplit ((Fintype.card (Salt n) : ℝ) * (Fintype.card (R n) : ℝ))]

/-- **Asymptotic Standard `AI-ROM` Salted HORS `EUF-r-CMA` Security.**
Under eventual `IsSubsetResilient (S n) (r n)`, lifts `negligible_airom_saltedHorsUncovered`
directly to `saltedHorsGame`. No redundant salt-size lower bound is required. -/
public theorem negligible_airom_saltedHors
    {Salt K R Msg State : ℕ → Type} {t k : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]
    [∀ n, DecidableEq (Msg n)]
    {S_adv r T : ℕ → ℕ}
    (ht : PolynomiallyBounded t) (hk : PolynomiallyBounded k)
    (hr : PolynomiallyBounded r) (hT : PolynomiallyBounded T)
    (hSK : Negligible (fun n =>
      (S_adv n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hSR : Negligible (fun n =>
      (S_adv n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (R n) : ℝ≥0))))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hR : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (R n))
    (S : ∀ n, Msg n → Fin (k n) → Fin (t n))
    (hres : ∀ᶠ n in Filter.atTop, IsSubsetResilient (S n) (r n))
    (A : ∀ n, AIROMAdversary (Salt n × Fin (t n) × K n) (R n) (S_adv n)
      (HorsChallenge (Salt n) (t n) (k n) (K n) (R n) (State n))
      (HorsQuery (Msg n) (k n) (K n) (State n)))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedHorsGame (S n) (r n) (A n))) := by
  refine negligible_of_eventually_le
    (negligible_airom_saltedHorsUncovered ht hk hr hT hSK hSR hK hR S A hA) ?_
  filter_upwards [hres] with n hresn
  rw [saltedHorsGame_eq_uncovered_of_isSubsetResilient hresn]

end Cslib.Crypto.AIROM.SaltedHORS
