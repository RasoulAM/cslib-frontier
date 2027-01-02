/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Models.AIROM.SaltedWOTS.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Crypto.Models.AIROM.SaltedWOTS.Hybrid
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional `BF-ROM`, `AI-ROM`, Pure-ROM, and Asymptotic Bounds for Salted WOTS

Combines the chain-planting coupling (`ChainPlant`), round-1/round-2 and below-cut bounds
(`BelowCut`), target-watcher Event-B bound (`EventB`), and hybrid assembly (`Hybrid`) to prove
100% unconditional information-theoretic EUF-1-CMA security for salted step-indexed Winternitz
one-time signatures over any incomparable encoding `enc : Msg -> Fin L -> Fin w`.

## Main results

* `Cslib.Crypto.AIROM.SaltedWOTS.bfrom_saltedWots_le`,
  `Cslib.Crypto.AIROM.SaltedWOTS.bfrom_saltedWotsSign_le`: concrete `(P, T)`-`BF-ROM` bound
  `2 * P / (|Salt| * |X|) + (4 * T + 2 * L * (w - 1)) / |X|`.
* `Cslib.Crypto.AIROM.SaltedWOTS.airom_saltedWots_le`,
  `Cslib.Crypto.AIROM.SaltedWOTS.airom_saltedWotsSign_le`: general `(S, T)`-`AI-ROM` bounds
  (`hP : 1 <= P`, `hslack : 0 < slack`).
* `Cslib.Crypto.AIROM.SaltedWOTS.airom_saltedWots_le_two`,
  `Cslib.Crypto.AIROM.SaltedWOTS.airom_saltedWotsSign_le_two`: standard-regime bounds when
  `(S + slack) * (2 * T + 3 * L * (w - 1)) <= P`.
* `Cslib.Crypto.AIROM.SaltedWOTS.airom_saltedWots_sqrt_le`,
  `Cslib.Crypto.AIROM.SaltedWOTS.airom_saltedWotsSign_sqrt_le`: balanced square-root bounds via
  `Cslib.Crypto.AIROM.airom_sqrt_of_two_mul_le`.
* `Cslib.Crypto.AIROM.SaltedWOTS.pureRom_saltedWots_le`,
  `Cslib.Crypto.AIROM.SaltedWOTS.pureRom_saltedWotsSign_le`: junk-free `S = 0` pure-ROM bounds
  `(4 * T + 2 * L * (w - 1)) / |X|` without `P` or `slack`.
* `Cslib.Crypto.AIROM.SaltedWOTS.negligible_airom_saltedWots`,
  `Cslib.Crypto.AIROM.SaltedWOTS.negligible_airom_saltedWotsSign`: asymptotic `Negligible`
  EUF-1-CMA security without a redundant `2 ^ n <= |Salt n|` assumption.
-/

namespace Cslib.Crypto.AIROM.SaltedWOTS

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Main `(P, T)`-`BF-ROM` Unconditional Security Theorems -/

/-- **Unconditional `(P, T)`-`BF-ROM` EUF-1-CMA Bound for Salted WOTS** (allowing `0` or `1`
signing query on any nontrivial incomparable message space). -/
public theorem bfrom_saltedWots_le {Salt X Msg State : Type} {L w P T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X] [DecidableEq Msg] [Nontrivial Msg]
    (enc : Msg → Fin L → Fin w)
    (hinc : ∀ m₁ m₂ : Msg, m₁ ≠ m₂ → ∃ i : Fin L, enc m₁ i < enc m₂ i)
    (O : BitFixingOracle (WotsDom Salt X L w) X P)
    (B : WotsChallenge Salt X State L →
      ProbOracleComp (fun _ : WotsDom Salt X L w => X) (WotsQuery Msg X State L))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (wots1CmaExp enc) B) : ℝ) ≤
      2 * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) +
        ((4 * T + 2 * L * (w - 1) : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
  unfold wots1CmaExp
  exact (bfrom_saltedWotsAux_le false enc hinc
    (fun _ => exists_lt_pred_of_incomparable hinc) O B hB).trans_eq
    (by simp [Nat.mul_assoc])

/-- **Unconditional `(P, T)`-`BF-ROM` EUF-1-CMA Bound for Salted WOTS** (requiring `1` signing
query). Valid unconditionally at all boundaries including `L = 0`, `w = 0`, `w = 1`, `P = 0`,
and `T = 0`. -/
public theorem bfrom_saltedWotsSign_le {Salt X Msg State : Type} {L w P T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X] [DecidableEq Msg]
    (enc : Msg → Fin L → Fin w)
    (hinc : ∀ m₁ m₂ : Msg, m₁ ≠ m₂ → ∃ i : Fin L, enc m₁ i < enc m₂ i)
    (O : BitFixingOracle (WotsDom Salt X L w) X P)
    (B : WotsChallenge Salt X State L →
      ProbOracleComp (fun _ : WotsDom Salt X L w => X) (WotsQuery Msg X State L))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (wots1SignCmaExp enc) B) : ℝ) ≤
      2 * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) +
        ((4 * T + 2 * L * (w - 1) : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
  unfold wots1SignCmaExp
  exact (bfrom_saltedWotsAux_le true enc hinc (fun h => nomatch h) O B hB).trans_eq
    (by simp [Nat.mul_assoc])

/-! ### `AI-ROM`, Pure-ROM (`S = 0`), and Balanced Square-Root Bounds -/

section AIROMBounds

variable {Salt X Msg State : Type} {L w S T P : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype X] [Nonempty X] [DecidableEq X] [DecidableEq Msg]

/-- **General `(S, T)`-`AI-ROM` EUF-1-CMA Bound for Salted WOTS** (`hP : 1 <= P`, `slack > 0`). -/
public theorem airom_saltedWots_le [Nontrivial Msg]
    (enc : Msg → Fin L → Fin w)
    (hinc : ∀ m₁ m₂ : Msg, m₁ ≠ m₂ → ∃ i : Fin L, enc m₁ i < enc m₂ i)
    (A : AIROMAdversary (WotsDom Salt X L w) X S (WotsChallenge Salt X State L)
      (WotsQuery Msg X State L))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (wots1CmaGame enc A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 3 * L * (w - 1) : ℕ) : ℝ) / (P : ℝ)) *
          (2 * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) +
            ((4 * T + 2 * L * (w - 1) : ℕ) : ℝ) / (Fintype.card X : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (wots1CmaExp enc)
    (fun _ hB => isQueryBounded_wots1CmaExpAux false enc hB) A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedWots_le enc hinc O (A.online σ) (hA.online_bounded σ)

/-- **General `(S, T)`-`AI-ROM` EUF-1-CMA Bound for Salted WOTS** (requiring `1` signing query;
valid at all `L, w, S, T` and `hP : 1 <= P`, `slack > 0`). -/
public theorem airom_saltedWotsSign_le
    (enc : Msg → Fin L → Fin w)
    (hinc : ∀ m₁ m₂ : Msg, m₁ ≠ m₂ → ∃ i : Fin L, enc m₁ i < enc m₂ i)
    (A : AIROMAdversary (WotsDom Salt X L w) X S (WotsChallenge Salt X State L)
      (WotsQuery Msg X State L))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (wots1SignCmaGame enc A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 3 * L * (w - 1) : ℕ) : ℝ) / (P : ℝ)) *
          (2 * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) +
            ((4 * T + 2 * L * (w - 1) : ℕ) : ℝ) / (Fintype.card X : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (wots1SignCmaExp enc)
    (fun _ hB => isQueryBounded_wots1CmaExpAux true enc hB) A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedWotsSign_le enc hinc O (A.online σ) (hA.online_bounded σ)

private theorem airom_saltedWotsAux_le_two
    (requireSign : Bool) (enc : Msg → Fin L → Fin w)
    (hinc : ∀ m₁ m₂ : Msg, m₁ ≠ m₂ → ∃ i : Fin L, enc m₁ i < enc m₂ i)
    (hdom : requireSign = false → ∀ m : Msg, ∃ i : Fin L, (enc m i).val + 1 < w)
    (A : AIROMAdversary (WotsDom Salt X L w) X S (WotsChallenge Salt X State L)
      (WotsQuery Msg X State L))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((2 * T + 3 * L * (w - 1) : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (airomGame (wots1CmaExpAux requireSign enc) A) : ℝ) ≤
      2 * (2 * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) +
            ((4 * T + 2 * L * (w - 1) : ℕ) : ℝ) / (Fintype.card X : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  let bd : ℝ≥0 := 2 * (P : ℝ≥0) / ((Fintype.card Salt : ℝ≥0) * (Fintype.card X : ℝ≥0)) +
    ((4 * T + 2 * L * (w - 1) : ℕ) : ℝ≥0) / (Fintype.card X : ℝ≥0)
  have hbf : (bfromMaxSucc (WotsDom Salt X L w) X P T
      (wots1CmaExpAux (State := State) requireSign enc) : ℝ) ≤ (bd : ℝ) := by
    exact_mod_cast bfromMaxSucc_le fun O B hB => by
      rw [← NNReal.coe_le_coe]
      simpa only [bd, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat,
        NNReal.coe_natCast, Nat.mul_assoc] using
          bfrom_saltedWotsAux_le requireSign enc hinc hdom O B hB
  refine (airom_to_bfrom_search_two (wots1CmaExpAux requireSign enc)
    (fun _ hB => isQueryBounded_wots1CmaExpAux requireSign enc hB) A hA hslack hregime).trans ?_
  simpa only [bd, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat,
    NNReal.coe_natCast] using add_le_add (mul_le_mul_of_nonneg_left hbf zero_le_two) le_rfl

/-- **Standard-Regime `(S, T)`-`AI-ROM` EUF-1-CMA Bound for Salted WOTS.** -/
public theorem airom_saltedWots_le_two [Nontrivial Msg]
    (enc : Msg → Fin L → Fin w)
    (hinc : ∀ m₁ m₂ : Msg, m₁ ≠ m₂ → ∃ i : Fin L, enc m₁ i < enc m₂ i)
    (A : AIROMAdversary (WotsDom Salt X L w) X S (WotsChallenge Salt X State L)
      (WotsQuery Msg X State L))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((2 * T + 3 * L * (w - 1) : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (wots1CmaGame enc A) : ℝ) ≤
      2 * (2 * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) +
            ((4 * T + 2 * L * (w - 1) : ℕ) : ℝ) / (Fintype.card X : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_saltedWotsAux_le_two false enc hinc (fun _ => exists_lt_pred_of_incomparable hinc)
    A hA hslack hregime

/-- **Standard-Regime `(S, T)`-`AI-ROM` EUF-1-CMA Bound for Salted WOTS** (requiring `1` signing
query; valid at all `L, w, S, T, P`). -/
public theorem airom_saltedWotsSign_le_two
    (enc : Msg → Fin L → Fin w)
    (hinc : ∀ m₁ m₂ : Msg, m₁ ≠ m₂ → ∃ i : Fin L, enc m₁ i < enc m₂ i)
    (A : AIROMAdversary (WotsDom Salt X L w) X S (WotsChallenge Salt X State L)
      (WotsQuery Msg X State L))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((2 * T + 3 * L * (w - 1) : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (wots1SignCmaGame enc A) : ℝ) ≤
      2 * (2 * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) +
            ((4 * T + 2 * L * (w - 1) : ℕ) : ℝ) / (Fintype.card X : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_saltedWotsAux_le_two true enc hinc (fun h => nomatch h) A hA hslack hregime

private theorem airom_saltedWotsAux_sqrt_le
    (requireSign : Bool) (enc : Msg → Fin L → Fin w)
    (hinc : ∀ m₁ m₂ : Msg, m₁ ≠ m₂ → ∃ i : Fin L, enc m₁ i < enc m₂ i)
    (hdom : requireSign = false → ∀ m : Msg, ∃ i : Fin L, (enc m i).val + 1 < w)
    (A : AIROMAdversary (WotsDom Salt X L w) X S (WotsChallenge Salt X State L)
      (WotsQuery Msg X State L))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (airomGame (wots1CmaExpAux requireSign enc) A) : ℝ) ≤
      2 * (Real.sqrt (2 * ((S : ℝ) + slack) * ((2 * T + 3 * L * (w - 1) : ℕ) : ℝ) /
            ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ))) +
          2 / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) +
          ((4 * T + 2 * L * (w - 1) : ℕ) : ℝ) / (Fintype.card X : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  have hSalt : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have h := airom_sqrt_of_two_mul_le
    (adv := (Game.succProbability (airomGame (wots1CmaExpAux requireSign enc) A) : ℝ))
    (SK := (Fintype.card Salt : ℝ) * (Fintype.card X : ℝ) / 2)
    (num := ((S : ℝ) + slack) * ((2 * T + 3 * L * (w - 1) : ℕ) : ℝ))
    (rest := ((4 * T + 2 * L * (w - 1) : ℕ) : ℝ) / (Fintype.card X : ℝ))
    (slack := slack) (by positivity) (by positivity)
    (NNReal.coe_le_one.mpr (Game.succProbability_le_one _)) (by positivity)
    fun P _ hreg =>
      (airom_saltedWotsAux_le_two requireSign enc hinc hdom A hA hslack hreg).trans_eq (by ring)
  exact h.trans_eq (by
    rw [show ((S : ℝ) + slack) * ((2 * T + 3 * L * (w - 1) : ℕ) : ℝ) /
        ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ) / 2) =
      2 * ((S : ℝ) + slack) * ((2 * T + 3 * L * (w - 1) : ℕ) : ℝ) /
        ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) by ring,
      show 1 / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ) / 2) =
        2 / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) by ring])

/-- **Balanced Square-Root `(S, T)`-`AI-ROM` EUF-1-CMA Bound for Salted WOTS** (via
`airom_sqrt_of_two_mul_le`). -/
public theorem airom_saltedWots_sqrt_le [Nontrivial Msg]
    (enc : Msg → Fin L → Fin w)
    (hinc : ∀ m₁ m₂ : Msg, m₁ ≠ m₂ → ∃ i : Fin L, enc m₁ i < enc m₂ i)
    (A : AIROMAdversary (WotsDom Salt X L w) X S (WotsChallenge Salt X State L)
      (WotsQuery Msg X State L))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (wots1CmaGame enc A) : ℝ) ≤
      2 * (Real.sqrt (2 * ((S : ℝ) + slack) * ((2 * T + 3 * L * (w - 1) : ℕ) : ℝ) /
            ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ))) +
          2 / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) +
          ((4 * T + 2 * L * (w - 1) : ℕ) : ℝ) / (Fintype.card X : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_saltedWotsAux_sqrt_le false enc hinc (fun _ => exists_lt_pred_of_incomparable hinc)
    A hA hslack

/-- **Balanced Square-Root `(S, T)`-`AI-ROM` EUF-1-CMA Bound for Salted WOTS** (requiring `1`
signing query; valid at all `L, w, S, T`). -/
public theorem airom_saltedWotsSign_sqrt_le
    (enc : Msg → Fin L → Fin w)
    (hinc : ∀ m₁ m₂ : Msg, m₁ ≠ m₂ → ∃ i : Fin L, enc m₁ i < enc m₂ i)
    (A : AIROMAdversary (WotsDom Salt X L w) X S (WotsChallenge Salt X State L)
      (WotsQuery Msg X State L))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (wots1SignCmaGame enc A) : ℝ) ≤
      2 * (Real.sqrt (2 * ((S : ℝ) + slack) * ((2 * T + 3 * L * (w - 1) : ℕ) : ℝ) /
            ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ))) +
          2 / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) +
          ((4 * T + 2 * L * (w - 1) : ℕ) : ℝ) / (Fintype.card X : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_saltedWotsAux_sqrt_le true enc hinc (fun h => nomatch h) A hA hslack

/-- **Pure-ROM (`S = 0`) EUF-1-CMA Bound for Salted WOTS** (junk-free: no `P` or `slack`). -/
public theorem pureRom_saltedWots_le [Nontrivial Msg]
    (enc : Msg → Fin L → Fin w)
    (hinc : ∀ m₁ m₂ : Msg, m₁ ≠ m₂ → ∃ i : Fin L, enc m₁ i < enc m₂ i)
    (A : AIROMAdversary (WotsDom Salt X L w) X 0 (WotsChallenge Salt X State L)
      (WotsQuery Msg X State L))
    (hA : A.IsQueryBounded T) :
    (Game.succProbability (wots1CmaGame enc A) : ℝ) ≤
      ((4 * T + 2 * L * (w - 1) : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
  rw [wots1CmaGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A
    (fun _ => Classical.arbitrary X) Fin.elim0]
  simpa using bfrom_saltedWots_le enc hinc
    ⟨∅, Nat.zero_le 0, fun _ => Classical.arbitrary X⟩ (A.online Fin.elim0) (hA.online_bounded _)

/-- **Pure-ROM (`S = 0`) EUF-1-CMA Bound for Salted WOTS** (requiring `1` signing query;
junk-free and valid at all `L, w, T`). -/
public theorem pureRom_saltedWotsSign_le
    (enc : Msg → Fin L → Fin w)
    (hinc : ∀ m₁ m₂ : Msg, m₁ ≠ m₂ → ∃ i : Fin L, enc m₁ i < enc m₂ i)
    (A : AIROMAdversary (WotsDom Salt X L w) X 0 (WotsChallenge Salt X State L)
      (WotsQuery Msg X State L))
    (hA : A.IsQueryBounded T) :
    (Game.succProbability (wots1SignCmaGame enc A) : ℝ) ≤
      ((4 * T + 2 * L * (w - 1) : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
  rw [wots1SignCmaGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A
    (fun _ => Classical.arbitrary X) Fin.elim0]
  simpa using bfrom_saltedWotsSign_le enc hinc
    ⟨∅, Nat.zero_le 0, fun _ => Classical.arbitrary X⟩ (A.online Fin.elim0) (hA.online_bounded _)

end AIROMBounds

/-! ### Asymptotic `Negligible` EUF-1-CMA Security -/

section Asymptotic

private theorem negligible_of_airom_wots_bound {Salt X : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)]
    [∀ n, Fintype (X n)]
    {S T L w : ℕ → ℕ} {g : ℕ → Game}
    (hT : PolynomiallyBounded T) (hL : PolynomiallyBounded L) (hw : PolynomiallyBounded w)
    (hSX : Negligible (fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (X n) : ℝ≥0))))
    (hX : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (X n))
    (hbound : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (g n) : ℝ) ≤
        2 * (2 * ((((S n + (n + 1)) * (2 * T n + 3 * L n * (w n - 1)) : ℕ) : ℝ)) /
              ((Fintype.card (Salt n) : ℝ) * (Fintype.card (X n) : ℝ)) +
            ((4 * T n + 2 * L n * (w n - 1) : ℕ) : ℝ) / (Fintype.card (X n) : ℝ)) +
          (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    Negligible (fun n => Game.succProbability (g n)) := by
  let tExp : ℕ → ℕ := fun n => 2 * T n + 3 * L n * (w n - 1)
  let polyS : ℕ → ℕ := fun n => 4 * tExp n
  let polyX : ℕ → ℕ := fun n => 4 * (n + 1) * tExp n + 2 * (4 * T n + 2 * L n * (w n - 1))
  have htExp : PolynomiallyBounded tExp :=
    ((PolynomiallyBounded.const 2).mul hT).add
      (((PolynomiallyBounded.const 3).mul hL).mul
        (hw.mono (Filter.Eventually.of_forall fun n => Nat.sub_le (w n) 1)))
  have hpolyS : PolynomiallyBounded polyS := (PolynomiallyBounded.const 4).mul htExp
  have hpolyX : PolynomiallyBounded polyX :=
    (((PolynomiallyBounded.const 4).mul (PolynomiallyBounded.id.add (.const 1))).mul htExp).add
      ((PolynomiallyBounded.const 2).mul (((PolynomiallyBounded.const 4).mul hT).add
        (((PolynomiallyBounded.const 2).mul hL).mul
          (hw.mono (Filter.Eventually.of_forall fun n => Nat.sub_le (w n) 1)))))
  have hneg : Negligible (fun n =>
      (polyS n : ℝ≥0) * ((S n : ℝ≥0) /
          ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (X n) : ℝ≥0))) +
        (polyX n : ℝ≥0) / (2 : ℝ≥0) ^ n + ((2 : ℝ≥0) ^ (n + 1))⁻¹) :=
    ((hSX.polynomiallyBounded_mul hpolyS).add (by negligible)).add (by negligible)
  refine negligible_of_eventually_le hneg ?_
  filter_upwards [hX, hbound] with n hXn hb
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
  have hSalt1 : (1 : ℝ) ≤ Fintype.card (Salt n) := by exact_mod_cast Fintype.card_pos (α := Salt n)
  have hX' : (2 : ℝ) ^ n ≤ Fintype.card (X n) := by exact_mod_cast hXn
  have hSX' : (2 : ℝ) ^ n ≤ (Fintype.card (Salt n) : ℝ) * Fintype.card (X n) := by nlinarith
  have hsplit :
      2 * (2 * ((((S n + (n + 1)) * tExp n : ℕ) : ℝ)) /
            ((Fintype.card (Salt n) : ℝ) * (Fintype.card (X n) : ℝ))) =
        (polyS n : ℝ) * ((S n : ℝ) /
            ((Fintype.card (Salt n) : ℝ) * (Fintype.card (X n) : ℝ))) +
          4 * ((n + 1 : ℕ) : ℝ) * (tExp n : ℝ) /
            ((Fintype.card (Salt n) : ℝ) * (Fintype.card (X n) : ℝ)) := by
    simp only [polyS]
    push_cast
    ring
  have hrest :
      4 * ((n + 1 : ℕ) : ℝ) * (tExp n : ℝ) /
          ((Fintype.card (Salt n) : ℝ) * (Fintype.card (X n) : ℝ)) +
        2 * (((4 * T n + 2 * L n * (w n - 1) : ℕ) : ℝ) / (Fintype.card (X n) : ℝ)) ≤
      (polyX n : ℝ) / (2 : ℝ) ^ n := by
    calc _ ≤ 4 * ((n + 1 : ℕ) : ℝ) * (tExp n : ℝ) / (2 : ℝ) ^ n +
              2 * (((4 * T n + 2 * L n * (w n - 1) : ℕ) : ℝ) / (2 : ℝ) ^ n) := by gcongr
      _ = (polyX n : ℝ) / (2 : ℝ) ^ n := by
        dsimp only [polyX]
        push_cast
        ring
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_inv,
    NNReal.coe_natCast, NNReal.coe_ofNat]
  dsimp only [tExp] at hsplit hrest
  linarith

/-- **Asymptotic `AI-ROM` EUF-1-CMA Security for Salted WOTS** (allowing `0` or `1` signing query).
Requires no redundant `2 ^ n <= |Salt n|` assumption. -/
public theorem negligible_airom_saltedWots {Salt X Msg State : ℕ → Type} {L w S T : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, DecidableEq (Msg n)] [∀ n, Nontrivial (Msg n)]
    (hT : PolynomiallyBounded T) (hL : PolynomiallyBounded L) (hw : PolynomiallyBounded w)
    (hSX : Negligible (fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (X n) : ℝ≥0))))
    (hX : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (X n))
    (enc : ∀ n, Msg n → Fin (L n) → Fin (w n))
    (hinc : ∀ᶠ n in Filter.atTop, ∀ m₁ m₂, m₁ ≠ m₂ → ∃ i : Fin (L n), enc n m₁ i < enc n m₂ i)
    (A : ∀ n, AIROMAdversary (WotsDom (Salt n) (X n) (L n) (w n)) (X n) (S n)
      (WotsChallenge (Salt n) (X n) (State n) (L n))
      (WotsQuery (Msg n) (X n) (State n) (L n)))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (wots1CmaGame (enc n) (A n))) :=
  negligible_of_airom_wots_bound hT hL hw hSX hX <| by
    filter_upwards [hinc, hA] with n hincn hAn
    exact airom_saltedWots_le_two (enc n) hincn (A n) hAn
      (P := (S n + (n + 1)) * (2 * T n + 3 * L n * (w n - 1)))
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) (by
        push_cast
        ring_nf
        rfl)

/-- **Asymptotic `AI-ROM` EUF-1-CMA Security for Salted WOTS** (requiring `1` signing query).
Valid unconditionally with no `Nontrivial` or `2 ^ n <= |Salt n|` assumption. -/
public theorem negligible_airom_saltedWotsSign {Salt X Msg State : ℕ → Type} {L w S T : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, DecidableEq (Msg n)]
    (hT : PolynomiallyBounded T) (hL : PolynomiallyBounded L) (hw : PolynomiallyBounded w)
    (hSX : Negligible (fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (X n) : ℝ≥0))))
    (hX : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (X n))
    (enc : ∀ n, Msg n → Fin (L n) → Fin (w n))
    (hinc : ∀ᶠ n in Filter.atTop, ∀ m₁ m₂, m₁ ≠ m₂ → ∃ i : Fin (L n), enc n m₁ i < enc n m₂ i)
    (A : ∀ n, AIROMAdversary (WotsDom (Salt n) (X n) (L n) (w n)) (X n) (S n)
      (WotsChallenge (Salt n) (X n) (State n) (L n))
      (WotsQuery (Msg n) (X n) (State n) (L n)))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (wots1SignCmaGame (enc n) (A n))) :=
  negligible_of_airom_wots_bound hT hL hw hSX hX <| by
    filter_upwards [hinc, hA] with n hincn hAn
    exact airom_saltedWotsSign_le_two (enc n) hincn (A n) hAn
      (P := (S n + (n + 1)) * (2 * T n + 3 * L n * (w n - 1)))
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) (by
        push_cast
        ring_nf
        rfl)

end Asymptotic

/-! ### Closed Non-Vacuity and Boundary Witnesses -/

-- Concrete `T = 1` `BF-ROM` witness strictly below `1`.
private example :
    let O : BitFixingOracle (WotsDom (BitString 8) (BitString 6) 2 2) (BitString 6) 4 :=
      ⟨∅, Nat.zero_le 4, fun _ => fun _ => false⟩
    let B : WotsChallenge (BitString 8) (BitString 6) Unit 2 →
        ProbOracleComp (fun _ : WotsDom (BitString 8) (BitString 6) 2 2 => BitString 6)
          (WotsQuery (Fin 1 → Fin 2) (BitString 6) Unit 2) :=
      fun c => ProbOracleComp.query (c.salt, 0, 0, fun _ => false) >>= fun _ =>
        pure (.forge (fun _ => 0) c.pk)
    (Game.succProbability
      (bfromGame O (wots1CmaExp (wotsEnc (by decide : 1 * (2 - 1) < 2 ^ 1))) B) : ℝ) ≤
      1 / 4 := by
  intro O B
  have : Nontrivial (Fin 1 → Fin 2) := wotsMsg_nontrivial (by decide) (by decide)
  have h := bfrom_saltedWots_le (wotsEnc (by decide : 1 * (2 - 1) < 2 ^ 1))
    (fun _ _ hne => wotsEnc_incomparable (by decide : 1 * (2 - 1) < 2 ^ 1) hne) O B
    fun c => (IsQueryBounded.query (spec := fun _ : WotsDom (BitString 8) (BitString 6) 2 2 =>
      BitString 6) (c.salt, 0, 0, fun _ => false)).bind fun _ => .pure _ 0
  have hSalt : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  have hX : Fintype.card (BitString 6) = 2 ^ 6 := by simp [BitString]
  rw [hSalt, hX] at h
  exact (by convert h using 1 :
    (Game.succProbability
      (bfromGame O (wots1CmaExp (wotsEnc (by decide : 1 * (2 - 1) < 2 ^ 1))) B) : ℝ) ≤
      2 * (4 : ℝ) / (((2 ^ 8 : ℕ) : ℝ) * ((2 ^ 6 : ℕ) : ℝ)) +
        ((4 * 1 + 2 * 2 * (2 - 1) : ℕ) : ℝ) / ((2 ^ 6 : ℕ) : ℝ)).trans (by norm_num)

-- Concrete `T = 1` `AI-ROM` witness strictly below `1`.
private example :
    let A : AIROMAdversary (WotsDom (BitString 12) (BitString 8) 2 2) (BitString 8) 4
        (WotsChallenge (BitString 12) (BitString 8) Unit 2)
        (WotsQuery (Fin 1 → Fin 2) (BitString 8) Unit 2) :=
      { preprocess := fun _ _ => false
        online := fun _ c => ProbOracleComp.query (c.salt, 0, 0, fun _ => false) >>= fun _ =>
          pure (.forge (fun _ => 0) c.pk) }
    (Game.succProbability (wots1CmaGame (wotsEnc (by decide : 1 * (2 - 1) < 2 ^ 1)) A) : ℝ) ≤
      1 / 4 := by
  intro A
  have : Nontrivial (Fin 1 → Fin 2) := wotsMsg_nontrivial (by decide) (by decide)
  have h := airom_saltedWots_le_two (wotsEnc (by decide : 1 * (2 - 1) < 2 ^ 1))
    (fun _ _ hne => wotsEnc_incomparable (by decide : 1 * (2 - 1) < 2 ^ 1) hne)
    (P := 64) (slack := 4) A
    (AIROMAdversary.isQueryBounded_of_forall fun _ c =>
      (IsQueryBounded.query (spec := fun _ : WotsDom (BitString 12) (BitString 8) 2 2 =>
        BitString 8) (c.salt, 0, 0, fun _ => false)).bind fun _ => .pure _ 0)
    (by norm_num) (by norm_num)
  have hSalt : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
  have hX : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, hX, h2pow] at h
  exact h.trans (by norm_num)

-- Junk-free `S = 0` pure-ROM witness at `T = 1` strictly below `1`.
private example :
    let A : AIROMAdversary (WotsDom Unit (BitString 6) 2 2) (BitString 6) 0
        (WotsChallenge Unit (BitString 6) Unit 2)
        (WotsQuery (Fin 1 → Fin 2) (BitString 6) Unit 2) :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ c => ProbOracleComp.query (c.salt, 0, 0, fun _ => false) >>= fun _ =>
          pure (.forge (fun _ => 0) c.pk) }
    (Game.succProbability (wots1CmaGame (wotsEnc (by decide : 1 * (2 - 1) < 2 ^ 1)) A) : ℝ) ≤
      1 / 8 := by
  intro A
  have : Nontrivial (Fin 1 → Fin 2) := wotsMsg_nontrivial (by decide) (by decide)
  have h := pureRom_saltedWots_le (wotsEnc (by decide : 1 * (2 - 1) < 2 ^ 1))
    (fun _ _ hne => wotsEnc_incomparable (by decide : 1 * (2 - 1) < 2 ^ 1) hne) A
    (AIROMAdversary.isQueryBounded_of_forall fun _ c =>
      (IsQueryBounded.query (spec := fun _ : WotsDom Unit (BitString 6) 2 2 =>
        BitString 6) (c.salt, 0, 0, fun _ => false)).bind fun _ => .pure _ 0)
  have hX : Fintype.card (BitString 6) = 2 ^ 6 := by simp [BitString]
  rw [hX] at h
  exact h.trans (by norm_num)

-- Boundary witnesses: `L = 0`, `w = 0`, `w = 1`, `P = 0`, `T = 0`.
private example :
    let O : BitFixingOracle (WotsDom Unit (BitString 4) 0 0) (BitString 4) 0 :=
      ⟨∅, by simp, fun _ _ => false⟩
    let B : WotsChallenge Unit (BitString 4) Unit 0 →
        ProbOracleComp (fun _ : WotsDom Unit (BitString 4) 0 0 => BitString 4)
          (WotsQuery Unit (BitString 4) Unit 0) :=
      fun _ => pure (WotsQuery.sign (X := BitString 4) (L := 0) () ()) >>=
        fun _ => pure (WotsQuery.forge () Fin.elim0)
    (Game.succProbability (bfromGame O (wots1SignCmaExp (fun _ => Fin.elim0)) B) : ℝ) ≤ 0 := by
  intro O B
  simpa using bfrom_saltedWotsSign_le (fun _ => Fin.elim0)
    (fun m₁ m₂ h => absurd (Subsingleton.elim m₁ m₂) h) O B fun _ => .pure _ 0

private example :
    let O : BitFixingOracle (WotsDom Unit (BitString 4) 2 1) (BitString 4) 0 :=
      ⟨∅, by simp, fun _ _ => false⟩
    let B : WotsChallenge Unit (BitString 4) Unit 2 →
        ProbOracleComp (fun _ : WotsDom Unit (BitString 4) 2 1 => BitString 4)
          (WotsQuery (Fin 1 → Fin 1) (BitString 4) Unit 2) :=
      fun c => pure (.forge (fun _ => 0) c.pk)
    (Game.succProbability (bfromGame O (wots1SignCmaExp (fun _ _ => 0)) B) : ℝ) ≤ 0 := by
  intro O B
  simpa using bfrom_saltedWotsSign_le (fun _ _ => (0 : Fin 1))
    (fun m₁ m₂ h => absurd (Subsingleton.elim m₁ m₂) h) O B fun _ => .pure _ 0

end Cslib.Crypto.AIROM.SaltedWOTS
