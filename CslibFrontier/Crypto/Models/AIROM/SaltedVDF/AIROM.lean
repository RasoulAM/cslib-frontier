/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Defs
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Reduction
import CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Unconditional
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete and Asymptotic `AI-ROM` Bounds for Salted Wesolowski VDF

Lifts the `(P, T)`-`BF-ROM` bounds from `Unconditional` and `Reduction` through
`Cslib.Crypto.AIROM.airom_to_bfrom_search_of_le` and
`Cslib.Crypto.AIROM.airom_sqrt_of_two_mul_le` to concrete `(S, T)`-`AI-ROM`, junk-free pure-`ROM`
(`S = 0`), and asymptotic `Filter.Eventually` `Negligible` theorems:

1. **Unconditional prime-challenge order-divisor hitting (`saltedVdfDivisorHitGame`)**: concrete
   general (`hP : 1 <= P`, `0 < slack`), factor-2, balanced square-root, junk-free `S = 0`
   pure-`ROM`, and asymptotic `Negligible` bounds.
2. **Unconditional zero-RO-query group soundness (`saltedVdfSoundnessGame`, `T = 0`)**: concrete
   general, factor-2, and junk-free `S = 0` pure-`ROM` bounds when
   `2 ^ (steps time) < lOf c < orderOf g` (`g != 1`).
3. **Conditional adaptive-root reduction steps (`saltedVdfSoundnessGame`, all `T : Nat`)**: concrete
   general, factor-2, junk-free `S = 0` pure-`ROM`, and asymptotic `Negligible` reduction steps
   at the direct presampling budget `P(n) := (S n + n + 1) * (T n + 1)`. These conditional
   theorems are intermediate reduction steps, not standalone computational VDF soundness theorems:
   they assume a bound directly on the proof-built two-stage adaptive-root game
   (`saltedVdfAdaptiveRootGame`) without an adversary efficiency class or inverter efficiency
   witness.

## Main results

* `Cslib.Crypto.AIROM.SaltedVDF.airom_saltedVdfDivisorHit_le`,
  `Cslib.Crypto.AIROM.SaltedVDF.airom_saltedVdfDivisorHit_le_two`,
  `Cslib.Crypto.AIROM.SaltedVDF.airom_saltedVdfDivisorHit_sqrt_le`,
  `Cslib.Crypto.AIROM.SaltedVDF.airom_saltedVdfDivisorHit_zero_le`,
  `Cslib.Crypto.AIROM.SaltedVDF.negligible_airom_saltedVdfDivisorHit`: unconditional `AI-ROM` and
  pure-`ROM` prime-challenge non-divisor bounds.
* `Cslib.Crypto.AIROM.SaltedVDF.airom_saltedVdfSoundness_zero_queries_le`,
  `Cslib.Crypto.AIROM.SaltedVDF.airom_saltedVdfSoundness_zero_queries_le_two`,
  `Cslib.Crypto.AIROM.SaltedVDF.airom_saltedVdfSoundness_zero_queries_zero_advice_le`:
  unconditional zero-query group soundness bounds.
* `Cslib.Crypto.AIROM.SaltedVDF.airom_saltedVdfSoundness_le_of_root_le`,
  `Cslib.Crypto.AIROM.SaltedVDF.airom_saltedVdfSoundness_le_two_of_root_le`,
  `Cslib.Crypto.AIROM.SaltedVDF.airom_saltedVdfSoundness_zero_advice_le_of_root_le`,
  `Cslib.Crypto.AIROM.SaltedVDF.negligible_airom_saltedVdfSoundness_of_root_le`: conditional
  adaptive-root `AI-ROM` and pure-`ROM` reduction steps.
-/

namespace Cslib.Crypto.AIROM.SaltedVDF

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Unconditional Concrete `AI-ROM` Prime-Divisor Bounds -/

section ConcreteUnconditional

variable {Salt G Time Chall : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [CommGroup G] [Fintype G] [DecidableEq G]
  [Fintype Time] [DecidableEq Time] [Fintype Chall] [Nonempty Chall]

/-- **Concrete `AI-ROM` Prime-Challenge Non-Divisor Bound.** Valid for all `1 <= P` and
`0 < slack`. -/
public theorem airom_saltedVdfDivisorHit_le {S T P : ℕ}
    (steps : Time → ℕ) (lOf : Chall → ℕ)
    (hinj : Function.Injective lOf) (hprime : ∀ c, (lOf c).Prime)
    (A : SaltedVdfAdversary Salt G Time Chall S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedVdfDivisorHitGame steps lOf A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) +
            (((T + 1) * Nat.log 2 (Fintype.card G) : ℕ) : ℝ) / (Fintype.card Chall : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedVdfDivisorHitExperiment steps lOf)
    (fun _ hB => isQueryBounded_saltedVdfDivisorHitExperiment steps lOf hB) A hA hP hslack
    fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedVdfDivisorHit_le steps lOf hinj hprime O (A.online σ) (hA.online_bounded σ)

/-- **Factor-2 `AI-ROM` Prime-Challenge Non-Divisor Bound** in the standard regime
`(S + slack) * (T + 1) <= P`. -/
public theorem airom_saltedVdfDivisorHit_le_two {S T P : ℕ}
    (steps : Time → ℕ) (lOf : Chall → ℕ)
    (hinj : Function.Injective lOf) (hprime : ∀ c, (lOf c).Prime)
    (A : SaltedVdfAdversary Salt G Time Chall S) (hA : A.IsQueryBounded T)
    {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedVdfDivisorHitGame steps lOf A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) +
            (((T + 1) * Nat.log 2 (Fintype.card G) : ℕ) : ℝ) / (Fintype.card Chall : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  obtain ⟨hP, hexp⟩ := exp_log_two_le_two hslack (Nat.succ_pos T) hregime
  exact (airom_saltedVdfDivisorHit_le steps lOf hinj hprime A hA hP hslack).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp (by positivity)) le_rfl)

/-- **Balanced Square-Root `AI-ROM` Prime-Challenge Non-Divisor Bound.** Optimizes the presampling
budget `P` via `Cslib.Crypto.AIROM.airom_sqrt_of_two_mul_le`. -/
public theorem airom_saltedVdfDivisorHit_sqrt_le {S T : ℕ}
    (steps : Time → ℕ) (lOf : Chall → ℕ)
    (hinj : Function.Injective lOf) (hprime : ∀ c, (lOf c).Prime)
    (A : SaltedVdfAdversary Salt G Time Chall S) (hA : A.IsQueryBounded T)
    {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedVdfDivisorHitGame steps lOf A) : ℝ) ≤
      2 * (Real.sqrt (((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (Fintype.card Salt : ℝ)) +
            1 / (Fintype.card Salt : ℝ) +
            (((T + 1) * Nat.log 2 (Fintype.card G) : ℕ) : ℝ) / (Fintype.card Chall : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_sqrt_of_two_mul_le (by positivity) (by positivity)
    (NNReal.coe_le_one.mpr (Game.succProbability_le_one _)) (by positivity)
    fun _ _ hreg => airom_saltedVdfDivisorHit_le_two steps lOf hinj hprime A hA hslack hreg

/-- **Pure-ROM (`S = 0`) Prime-Challenge Non-Divisor Corollary.** Junk-free bound without `P` or
`slack`. -/
public theorem airom_saltedVdfDivisorHit_zero_le {T : ℕ}
    (steps : Time → ℕ) (lOf : Chall → ℕ)
    (hinj : Function.Injective lOf) (hprime : ∀ c, (lOf c).Prime)
    (A : SaltedVdfAdversary Salt G Time Chall 0) (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedVdfDivisorHitGame steps lOf A) : ℝ) ≤
      (((T + 1) * Nat.log 2 (Fintype.card G) : ℕ) : ℝ) / (Fintype.card Chall : ℝ) := by
  let v₀ : SaltedVdfDomain Salt G Time → Chall := fun _ => Classical.choice ‹Nonempty Chall›
  rw [saltedVdfDivisorHitGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ Fin.elim0]
  simpa only [Nat.cast_zero, zero_div, zero_add] using
    bfrom_saltedVdfDivisorHit_le (P := 0) steps lOf hinj hprime ⟨∅, le_rfl, v₀⟩
      (A.online Fin.elim0) (hA.online_bounded Fin.elim0)

/-- **Concrete `AI-ROM` Zero-RO-Query Group Soundness Bound.** Valid for all `1 <= P` and
`0 < slack`. -/
public theorem airom_saltedVdfSoundness_zero_queries_le {S P : ℕ}
    (steps : Time → ℕ) (lOf : Chall → ℕ) (hinj : Function.Injective lOf)
    (hgt : ∀ time : Time, ∀ c : Chall, 2 ^ steps time < lOf c)
    (hlt : ∀ g : G, g ≠ 1 → ∀ c : Chall, lOf c < orderOf g)
    (A : SaltedVdfAdversary Salt G Time Chall S) (hA : A.IsQueryBounded 0)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedVdfSoundnessGame steps lOf A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card Chall : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedVdfSoundnessExperiment steps lOf)
    (fun _ hB => isQueryBounded_saltedVdfSoundnessExperiment steps lOf hB) A hA hP hslack
    fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedVdfSoundness_zero_queries_le steps lOf hinj hgt hlt O (A.online σ)
          (hA.online_bounded σ)

/-- **Factor-2 `AI-ROM` Zero-RO-Query Group Soundness Bound** when `S + slack <= P`. -/
public theorem airom_saltedVdfSoundness_zero_queries_le_two {S P : ℕ}
    (steps : Time → ℕ) (lOf : Chall → ℕ) (hinj : Function.Injective lOf)
    (hgt : ∀ time : Time, ∀ c : Chall, 2 ^ steps time < lOf c)
    (hlt : ∀ g : G, g ≠ 1 → ∀ c : Chall, lOf c < orderOf g)
    (A : SaltedVdfAdversary Salt G Time Chall S) (hA : A.IsQueryBounded 0)
    {slack : ℝ} (hslack : 0 < slack) (hregime : (S : ℝ) + slack ≤ (P : ℝ)) :
    (Game.succProbability (saltedVdfSoundnessGame steps lOf A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card Chall : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  have hreg1 : ((S : ℝ) + slack) * ((1 : ℕ) : ℝ) ≤ (P : ℝ) := by simpa using hregime
  obtain ⟨hP, hexp⟩ := exp_log_two_le_two hslack Nat.one_pos hreg1
  exact (airom_saltedVdfSoundness_zero_queries_le steps lOf hinj hgt hlt A hA hP hslack).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp (by positivity)) le_rfl)

/-- **Pure-ROM (`S = 0`) Zero-RO-Query Group Soundness Corollary.** Junk-free bound `<= 1 / |Chall|`
without `P` or `slack`. -/
public theorem airom_saltedVdfSoundness_zero_queries_zero_advice_le
    (steps : Time → ℕ) (lOf : Chall → ℕ) (hinj : Function.Injective lOf)
    (hgt : ∀ time : Time, ∀ c : Chall, 2 ^ steps time < lOf c)
    (hlt : ∀ g : G, g ≠ 1 → ∀ c : Chall, lOf c < orderOf g)
    (A : SaltedVdfAdversary Salt G Time Chall 0) (hA : A.IsQueryBounded 0) :
    (Game.succProbability (saltedVdfSoundnessGame steps lOf A) : ℝ) ≤
      1 / (Fintype.card Chall : ℝ) := by
  let v₀ : SaltedVdfDomain Salt G Time → Chall := fun _ => Classical.choice ‹Nonempty Chall›
  rw [saltedVdfSoundnessGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ Fin.elim0]
  simpa only [Nat.cast_zero, zero_div, zero_add] using
    bfrom_saltedVdfSoundness_zero_queries_le (P := 0) steps lOf hinj hgt hlt ⟨∅, le_rfl, v₀⟩
      (A.online Fin.elim0) (hA.online_bounded Fin.elim0)

end ConcreteUnconditional

/-! ### Conditional Concrete `AI-ROM` Adaptive-Root Reduction Steps -/

section ConcreteConditional

variable {Salt G Time Chall : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [CommGroup G] [Fintype G] [DecidableEq G]
  [Fintype Time] [DecidableEq Time] [Fintype Chall] [Nonempty Chall]

/-- Reduction step (not a standalone computational soundness theorem): after
`bfrom_saltedVdfSoundness_le`, lifts the `(P, T)`-`BF-ROM` adaptive-root reduction through
bit-fixing presampling for any `1 <= P` and `0 < slack`, assuming `hRoot` directly on the
proof-built two-stage game `saltedVdfAdaptiveRootGame` (no adversary efficiency class or inverter
efficiency witness). -/
public theorem airom_saltedVdfSoundness_le_of_root_le {S T P : ℕ}
    (steps : Time → ℕ) (lOf : Chall → ℕ)
    (A : SaltedVdfAdversary Salt G Time Chall S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack eps_root : ℝ} (hslack : 0 < slack)
    (hRoot : ∀ (O : BitFixingOracle (SaltedVdfDomain Salt G Time) Chall P) (σ : BitString S),
      (Game.succProbability (saltedVdfAdaptiveRootGame steps lOf T O (A.online σ)) : ℝ) ≤
        eps_root) :
    (Game.succProbability (saltedVdfSoundnessGame steps lOf A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) * eps_root) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedVdfSoundnessExperiment steps lOf)
    (fun _ hB => isQueryBounded_saltedVdfSoundnessExperiment steps lOf hB) A hA hP hslack
    fun O σ => by
      rw [← Game.coe_succProbability]
      exact (bfrom_saltedVdfSoundness_le steps lOf O (A.online σ) (hA.online_bounded σ)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hRoot O σ) (by positivity)))

/-- Reduction step (not a standalone computational soundness theorem): specializes
`airom_saltedVdfSoundness_le_of_root_le` to `(S + slack) * (T + 1) <= P`, assuming `hRoot` directly
on `saltedVdfAdaptiveRootGame`. -/
public theorem airom_saltedVdfSoundness_le_two_of_root_le {S T P : ℕ}
    (steps : Time → ℕ) (lOf : Chall → ℕ)
    (A : SaltedVdfAdversary Salt G Time Chall S) (hA : A.IsQueryBounded T)
    {slack eps_root : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) ≤ (P : ℝ))
    (hRoot : ∀ (O : BitFixingOracle (SaltedVdfDomain Salt G Time) Chall P) (σ : BitString S),
      (Game.succProbability (saltedVdfAdaptiveRootGame steps lOf T O (A.online σ)) : ℝ) ≤
        eps_root) :
    (Game.succProbability (saltedVdfSoundnessGame steps lOf A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) * eps_root) +
        (2 : ℝ) ^ (-slack) := by
  obtain ⟨hP, hexp⟩ := exp_log_two_le_two hslack (Nat.succ_pos T) hregime
  have hε : 0 ≤ eps_root := le_trans (NNReal.coe_nonneg _)
    (hRoot ⟨∅, Nat.zero_le P, fun _ => Classical.choice ‹Nonempty Chall›⟩ (fun _ => false))
  exact (airom_saltedVdfSoundness_le_of_root_le steps lOf A hA hP hslack hRoot).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp (by positivity)) le_rfl)

/-- **Pure-ROM (`S = 0`) Adaptive-Root Reduction Step.** Junk-free bound without `P` or `slack`,
reducing `saltedVdfSoundnessGame` at `S = 0` directly to `saltedVdfAdaptiveRootGame` on an empty
bit-fixing oracle. -/
public theorem airom_saltedVdfSoundness_zero_advice_le_of_root_le {T : ℕ}
    (steps : Time → ℕ) (lOf : Chall → ℕ)
    (A : SaltedVdfAdversary Salt G Time Chall 0) (hA : A.IsQueryBounded T) {eps_root : ℝ}
    (hRoot : ∀ (O : BitFixingOracle (SaltedVdfDomain Salt G Time) Chall 0),
      (Game.succProbability (saltedVdfAdaptiveRootGame steps lOf T O (A.online Fin.elim0)) : ℝ) ≤
        eps_root) :
    (Game.succProbability (saltedVdfSoundnessGame steps lOf A) : ℝ) ≤
      ((T + 1 : ℕ) : ℝ) * eps_root := by
  let v₀ : SaltedVdfDomain Salt G Time → Chall := fun _ => Classical.choice ‹Nonempty Chall›
  rw [saltedVdfSoundnessGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ Fin.elim0]
  have hb := bfrom_saltedVdfSoundness_le (P := 0) steps lOf ⟨∅, le_rfl, v₀⟩
    (A.online Fin.elim0) (hA.online_bounded Fin.elim0)
  rw [Nat.cast_zero, zero_div, zero_add] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (hRoot ⟨∅, le_rfl, v₀⟩) (by positivity))

end ConcreteConditional

/-! ### Sharp `Filter.Eventually` Asymptotic `Negligible` Lifts -/

section Asymptotic

variable {Salt G Time Chall : ℕ → Type} {S T : ℕ → ℕ}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, CommGroup (G n)] [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
  [∀ n, Fintype (Time n)] [∀ n, DecidableEq (Time n)]
  [∀ n, Fintype (Chall n)] [∀ n, Nonempty (Chall n)]

/-- **Asymptotic `AI-ROM` Prime-Challenge Non-Divisor Security.** Sufficient positive hypotheses:
polynomially bounded `T`, negligible `S n / |Salt n|`, negligible
`Nat.log 2 |G n| / |Chall n|`, and eventually injective prime challenges `lOf n` with
`T n`-query-bounded `A n`. Requires no redundant lower bound on `|Salt n|` (handles `S n = 0`
even on `Salt n = Unit`). -/
public theorem negligible_airom_saltedVdfDivisorHit
    (steps : ∀ n, Time n → ℕ) (lOf : ∀ n, Chall n → ℕ)
    (hT : PolynomiallyBounded T)
    (hSaltS : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hDiv : Negligible fun n =>
      (Nat.log 2 (Fintype.card (G n)) : ℝ≥0) / (Fintype.card (Chall n) : ℝ≥0))
    (hlInj : ∀ᶠ n in Filter.atTop, Function.Injective (lOf n))
    (hlPrime : ∀ᶠ n in Filter.atTop, ∀ c, (lOf n c).Prime)
    (A : ∀ n, SaltedVdfAdversary (Salt n) (G n) (Time n) (Chall n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible fun n => Game.succProbability (saltedVdfDivisorHitGame (steps n) (lOf n) (A n)) := by
  let divTerm : ℕ → ℝ≥0 := fun n =>
    (Nat.log 2 (Fintype.card (G n)) : ℝ≥0) / (Fintype.card (Chall n) : ℝ≥0)
  have hle : ∀ᶠ n in Filter.atTop,
      Game.succProbability (saltedVdfDivisorHitGame (steps n) (lOf n) (A n)) ≤
        2 * ((((n + 2) * (T n + 1) : ℕ) : ℝ≥0) * ((S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)) +
          ((T n + 1 : ℕ) : ℝ≥0) * divTerm n) + (2 : ℝ≥0)⁻¹ ^ (n + 1) := by
    filter_upwards [hlInj, hlPrime, hA] with n hinj hpr hAn
    rw [← NNReal.coe_le_coe]
    by_cases hS0 : S n = 0
    · have hzero : ∀ (s : ℕ) (As : SaltedVdfAdversary (Salt n) (G n) (Time n) (Chall n) s),
          As.IsQueryBounded (T n) → s = 0 →
          (Game.succProbability (saltedVdfDivisorHitGame (steps n) (lOf n) As) : ℝ) ≤
            ((T n + 1 : ℕ) : ℝ) * (divTerm n : ℝ) := by
        rintro _ As hAs rfl
        simpa [divTerm, mul_div_assoc] using
          airom_saltedVdfDivisorHit_zero_le (steps n) (lOf n) hinj hpr As hAs
      have hz := hzero (S n) (A n) hAn hS0
      have hpos : (0 : ℝ) ≤ ((T n + 1 : ℕ) : ℝ) * (divTerm n : ℝ) ∧
          (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ (n + 1) := ⟨by positivity, by positivity⟩
      push_cast at hz hpos ⊢
      simp only [hS0, Nat.cast_zero, zero_div, mul_zero, zero_add]
      linarith
    · have hSpos : 1 ≤ S n := Nat.pos_of_ne_zero hS0
      set P : ℕ := (S n + n + 1) * (T n + 1)
      have hb := airom_saltedVdfDivisorHit_le_two (P := P) (steps n) (lOf n) hinj hpr (A n) hAn
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) (le_of_eq (by simp [P, add_assoc]))
      have hP_le : P ≤ (n + 2) * (T n + 1) * S n := by
        have h1 : S n + n + 1 ≤ (n + 2) * S n := by nlinarith
        exact (Nat.mul_le_mul_right _ h1).trans_eq (by ring)
      have hP_div : (P : ℝ) / (Fintype.card (Salt n) : ℝ) ≤
          (((n + 2) * (T n + 1) : ℕ) : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hP_le) (by positivity)
      have hmul : (((T n + 1) * Nat.log 2 (Fintype.card (G n)) : ℕ) : ℝ) /
            (Fintype.card (Chall n) : ℝ) = ((T n + 1 : ℕ) : ℝ) * (divTerm n : ℝ) := by
        simp [divTerm, mul_div_assoc]
      have h2pow : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) = ((2 : ℝ)⁻¹) ^ (n + 1) := by
        rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]
      push_cast at hb hP_div hmul h2pow ⊢
      linarith
  have h1 := hSaltS.polynomiallyBounded_mul
    ((PolynomiallyBounded.id.add (.const 2)).mul (hT.add (.const 1)))
  have h2 := hDiv.polynomiallyBounded_mul (hT.add (.const 1))
  negligible eventually hle

/-- Reduction step (not a standalone computational soundness theorem): lifts the adaptive-root
reduction at the direct presampling budget `P(n) := (S n + n + 1) * (T n + 1)`. Sufficient
positive hypotheses: polynomially bounded `T`, negligible `S n / |Salt n|`, negligible `eps`,
eventually `T n`-query-bounded `A n`, and `hRoot` bounding the proof-built
`saltedVdfAdaptiveRootGame` at budget `P(n)` by `eps n`. Requires no redundant lower bound on
`|Salt n|` (handles `S n = 0` via the zero-advice pure-`ROM` corollary). -/
public theorem negligible_airom_saltedVdfSoundness_of_root_le
    (steps : ∀ n, Time n → ℕ) (lOf : ∀ n, Chall n → ℕ)
    (hT : PolynomiallyBounded T)
    (hSaltS : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    {ε : ℕ → ℝ≥0} (hε : Negligible ε)
    (A : ∀ n, SaltedVdfAdversary (Salt n) (G n) (Time n) (Chall n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hRoot : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedVdfDomain (Salt n) (G n) (Time n)) (Chall n)
          ((S n + n + 1) * (T n + 1)))
        (σ : BitString (S n)),
        Game.succProbability (saltedVdfAdaptiveRootGame (steps n) (lOf n) (T n) O
          ((A n).online σ)) ≤ ε n) :
    Negligible fun n => Game.succProbability (saltedVdfSoundnessGame (steps n) (lOf n) (A n)) := by
  have hle : ∀ᶠ n in Filter.atTop,
      Game.succProbability (saltedVdfSoundnessGame (steps n) (lOf n) (A n)) ≤
        2 * ((((n + 2) * (T n + 1) : ℕ) : ℝ≥0) * ((S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)) +
          ((T n + 1 : ℕ) : ℝ≥0) * ε n) + (2 : ℝ≥0)⁻¹ ^ (n + 1) := by
    filter_upwards [hA, hRoot] with n hAn hRn
    rw [← NNReal.coe_le_coe]
    by_cases hS0 : S n = 0
    · have hzero : ∀ (s : ℕ) (As : SaltedVdfAdversary (Salt n) (G n) (Time n) (Chall n) s),
          As.IsQueryBounded (T n) →
          (∀ (O : BitFixingOracle (SaltedVdfDomain (Salt n) (G n) (Time n)) (Chall n)
              ((s + n + 1) * (T n + 1))) (σ : BitString s),
            Game.succProbability (saltedVdfAdaptiveRootGame (steps n) (lOf n) (T n) O
              (As.online σ)) ≤ ε n) →
          s = 0 →
          (Game.succProbability (saltedVdfSoundnessGame (steps n) (lOf n) As) : ℝ) ≤
            ((T n + 1 : ℕ) : ℝ) * (ε n : ℝ) := by
        rintro _ As hAs hRs rfl
        refine airom_saltedVdfSoundness_zero_advice_le_of_root_le (steps n) (lOf n) As hAs
          (eps_root := (ε n : ℝ)) fun O => NNReal.coe_le_coe.mpr ?_
        have htoPMF : O.toPMF =
            (⟨∅, Nat.zero_le _, O.vals⟩ : BitFixingOracle
              (SaltedVdfDomain (Salt n) (G n) (Time n)) (Chall n)
              ((0 + n + 1) * (T n + 1))).toPMF := by
          rw [BitFixingOracle.toPMF_of_fixed_eq_empty O
              (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero O.card_le)),
            BitFixingOracle.toPMF_empty_eq_uniformOracle]
        simpa [saltedVdfAdaptiveRootGame, htoPMF] using hRs ⟨∅, Nat.zero_le _, O.vals⟩ Fin.elim0
      have hz := hzero (S n) (A n) hAn hRn hS0
      have hpos : (0 : ℝ) ≤ ((T n + 1 : ℕ) : ℝ) * (ε n : ℝ) ∧
          (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ (n + 1) := ⟨by positivity, by positivity⟩
      push_cast at hz hpos ⊢
      simp only [hS0, Nat.cast_zero, zero_div, mul_zero, zero_add]
      linarith
    · have hSpos : 1 ≤ S n := Nat.pos_of_ne_zero hS0
      set P : ℕ := (S n + n + 1) * (T n + 1)
      have hb := airom_saltedVdfSoundness_le_two_of_root_le (steps n) (lOf n) (A n) hAn
        (slack := ((n + 1 : ℕ) : ℝ)) (eps_root := (ε n : ℝ)) (by positivity)
        (le_of_eq (by simp [P, add_assoc])) fun O σ => NNReal.coe_le_coe.mpr (hRn O σ)
      have hP_le : P ≤ (n + 2) * (T n + 1) * S n := by
        have h1 : S n + n + 1 ≤ (n + 2) * S n := by nlinarith
        exact (Nat.mul_le_mul_right _ h1).trans_eq (by ring)
      have hP_div : (P : ℝ) / (Fintype.card (Salt n) : ℝ) ≤
          (((n + 2) * (T n + 1) : ℕ) : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hP_le) (by positivity)
      have h2pow : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) = ((2 : ℝ)⁻¹) ^ (n + 1) := by
        rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]
      push_cast at hb hP_div h2pow ⊢
      linarith
  have h1 := hSaltS.polynomiallyBounded_mul
    ((PolynomiallyBounded.id.add (.const 2)).mul (hT.add (.const 1)))
  have h2 := hε.polynomiallyBounded_mul (hT.add (.const 1))
  negligible eventually hle

end Asymptotic

end Cslib.Crypto.AIROM.SaltedVDF
