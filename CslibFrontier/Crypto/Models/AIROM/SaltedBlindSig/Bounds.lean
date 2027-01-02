/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSig.Defs
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSig.Reduction
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete and Asymptotic `AI-ROM` Bounds for Salted FDH Blind Signatures

Lifts the `(P, T)`-`BF-ROM` reduction `bfrom_blindSig_le` through the bit-fixing presampling engine
(`Cslib.Crypto.AIROM.airom_to_bfrom_search_of_le`) to concrete `(S, T)`-`AI-ROM` and asymptotic
`Negligible` reduction steps for one-more unforgeability of salted FDH blind signatures, and proves
a junk-free pure-ROM (`S = 0`) corollary via `airomGame_zero_advice_eq_bfromGame`.

These are conditional reduction steps, not standalone computational security theorems: every bound
assumes a bound on the chosen-target one-more inversion experiment `ctiExp` against the explicit
trapdoor-free inverter `blindSigInverter`, for every `P`-bit-fixing oracle `O` (through the
inverter coins `blindSigCoins O`) and every advice string `sigma`. Computational one-more inversion
hardness of any concrete trapdoor bijection family is not formalized.

## Main results

* `Cslib.Crypto.AIROM.SaltedBlindSig.airom_blindSig_le_of_cti_le`,
  `Cslib.Crypto.AIROM.SaltedBlindSig.airom_blindSig_le_two_of_cti_le`: concrete `(S, T)`-`AI-ROM`
  reduction steps.
* `Cslib.Crypto.AIROM.SaltedBlindSig.rom_blindSig_le_of_cti_le`: junk-free `S = 0` pure-ROM
  corollary without `P` or `slack`.
* `Cslib.Crypto.AIROM.SaltedBlindSig.negligible_airom_blindSig_of_cti_le`: asymptotic `Negligible`
  reduction step at the bit-fixing budget `P n = (S n + n + 1) * ((q n + 1) * (T n + 1))`.
-/

namespace Cslib.Crypto.AIROM.SaltedBlindSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Concrete `AI-ROM` Bounds -/

section ConcreteAIROM

variable {PK Salt M G State : Type} [Mul G]
  [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M] [Fintype G] [Nonempty G] [DecidableEq G]

/-- Reduction step (not a standalone security theorem): lifts `bfrom_blindSig_le` through
bit-fixing presampling for every `1 <= P` and `0 < slack`, assuming `hInv` on the chosen-target
one-more inversion experiment against the explicit inverter `blindSigInverter q (A.online sigma)`,
which makes at most `(q + 1) * T + q` oracle queries. -/
public theorem airom_blindSig_le_of_cti_le {S q T P : ℕ} (f : PK → G ≃* G)
    (A : AIROMAdversary (Salt × M) G S (BlindSigChallenge PK Salt G State)
      (BlindSigQuery M G State))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps : ℝ} (hslack : 0 < slack)
    (hInv : ∀ (O : BitFixingOracle (Salt × M) G P) (σ : BitString S),
      (Game.succProbability (ctiExp (fun pk => (f pk).toEquiv) (blindSigCoins O)
        (blindSigInverter q (A.online σ))) : ℝ) ≤ eps) :
    (∀ σ k pk, (blindSigInverter q (A.online σ) k pk).IsQueryBounded ((q + 1) * T + q)) ∧
      (Game.succProbability (blindSigGame f q A) : ℝ) ≤
        Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 1) : ℕ) : ℝ) / (P : ℝ)) *
            ((P : ℝ) / (Fintype.card Salt : ℝ) + eps) +
          (2 : ℝ) ^ (-slack) :=
  ⟨fun σ => isQueryBounded_blindSigInverter (hA.online_bounded σ),
    airom_to_bfrom_search_of_le (blindSigExp f q) (fun _ hB => isQueryBounded_blindSigExp f hB)
      A hA hP hslack fun O σ => by
        rw [← Game.coe_succProbability]
        exact bfrom_blindSig_le_of_cti_le f O (A.online σ) (hInv O σ)⟩

/-- Reduction step (not a standalone security theorem): specializes
`airom_blindSig_le_of_cti_le` to the regime `(S + slack) * ((q + 1) * (T + 1)) <= P`, where the
presampling factor is at most `2`. -/
public theorem airom_blindSig_le_two_of_cti_le {S q T P : ℕ} (f : PK → G ≃* G)
    (A : AIROMAdversary (Salt × M) G S (BlindSigChallenge PK Salt G State)
      (BlindSigQuery M G State))
    (hA : A.IsQueryBounded T) {slack eps : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * (T + 1) : ℕ) : ℝ) ≤ (P : ℝ))
    (hInv : ∀ (O : BitFixingOracle (Salt × M) G P) (σ : BitString S),
      (Game.succProbability (ctiExp (fun pk => (f pk).toEquiv) (blindSigCoins O)
        (blindSigInverter q (A.online σ))) : ℝ) ≤ eps) :
    (∀ σ k pk, (blindSigInverter q (A.online σ) k pk).IsQueryBounded ((q + 1) * T + q)) ∧
      (Game.succProbability (blindSigGame f q A) : ℝ) ≤
        2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + eps) + (2 : ℝ) ^ (-slack) := by
  have hT_pos : (0 : ℝ) < (((q + 1) * (T + 1) : ℕ) : ℝ) := by positivity
  have hP_pos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hT_pos) hregime
  have hP : 1 ≤ P := Nat.one_le_iff_ne_zero.mpr fun h0 => by simp [h0] at hP_pos
  have hexp : Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 1) : ℕ) : ℝ) /
      (P : ℝ)) ≤ 2 := by
    calc _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr ((div_le_iff₀ hP_pos).mpr (by
            nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]))
      _ = 2 := Real.exp_log two_pos
  have hε : 0 ≤ eps := le_trans (NNReal.coe_nonneg _)
    (hInv ⟨∅, Nat.zero_le P, fun _ => Classical.choice ‹Nonempty G›⟩ (fun _ => false))
  obtain ⟨hq, hb⟩ := airom_blindSig_le_of_cti_le f A hA hP hslack hInv
  exact ⟨hq, hb.trans (add_le_add (mul_le_mul_of_nonneg_right hexp (by positivity)) le_rfl)⟩

/-- **Junk-Free Pure-ROM (`S = 0`) Corollary.** Without preprocessing advice, a one-more forger
wins with probability at most the chosen-target one-more inversion bound `eps` of the explicit
inverter, with no `P / |Salt|`, presampling factor, or `slack` term. The hypothesis ranges over
`0`-bit-fixing oracles, all of which induce the uniform random oracle. -/
public theorem rom_blindSig_le_of_cti_le {q : ℕ} (f : PK → G ≃* G)
    (A : AIROMAdversary (Salt × M) G 0 (BlindSigChallenge PK Salt G State)
      (BlindSigQuery M G State))
    {eps : ℝ}
    (hInv : ∀ (O : BitFixingOracle (Salt × M) G 0) (σ : BitString 0),
      (Game.succProbability (ctiExp (fun pk => (f pk).toEquiv) (blindSigCoins O)
        (blindSigInverter q (A.online σ))) : ℝ) ≤ eps) :
    (Game.succProbability (blindSigGame f q A) : ℝ) ≤ eps := by
  let σ0 : BitString 0 := fun _ => false
  let O0 : BitFixingOracle (Salt × M) G 0 := ⟨∅, le_rfl, fun _ => Classical.choice ‹Nonempty G›⟩
  rw [blindSigGame, airomGame_zero_advice_eq_bfromGame (P := 0) (blindSigExp f q) A O0.vals σ0]
  have h2 := bfrom_blindSig_le_of_cti_le f O0 (A.online σ0) (hInv O0 σ0)
  simpa only [Nat.cast_zero, zero_div, zero_add] using h2

end ConcreteAIROM

/-! ### Asymptotic `AI-ROM` Reduction Step -/

section Asymptotic

variable {PK Salt M G State : ℕ → Type} [∀ n, Mul (G n)]
  [∀ n, Fintype (PK n)] [∀ n, Nonempty (PK n)]
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
  [∀ n, Fintype (G n)] [∀ n, Nonempty (G n)] [∀ n, DecidableEq (G n)]

/-- Reduction step (not a standalone security theorem): deduces negligible one-more forgery
probability from a negligible bound `hInv` on the chosen-target one-more inversion experiment
against the explicit inverter at the bit-fixing budget
`P n = (S n + n + 1) * ((q n + 1) * (T n + 1))`, for polynomially bounded `q` and `T` and
superpolynomial salt spaces satisfying `Negligible fun n => (S n + 1) / |Salt n|`. -/
public theorem negligible_airom_blindSig_of_cti_le {S q T : ℕ → ℕ} {eps : ℕ → ℝ≥0}
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSalt : Negligible fun n => ((S n + 1 : ℕ) : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (heps : Negligible eps) (f : ∀ n, PK n → G n ≃* G n)
    (A : ∀ n, AIROMAdversary (Salt n × M n) (G n) (S n)
      (BlindSigChallenge (PK n) (Salt n) (G n) (State n)) (BlindSigQuery (M n) (G n) (State n)))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hInv : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (Salt n × M n) (G n) ((S n + n + 1) * ((q n + 1) * (T n + 1))))
        (σ : BitString (S n)),
        Game.succProbability (ctiExp (fun pk => (f n pk).toEquiv) (blindSigCoins O)
          (blindSigInverter (q n) ((A n).online σ))) ≤ eps n) :
    Negligible fun n => Game.succProbability (blindSigGame (f n) (q n) (A n)) := by
  let polyQ : ℕ → ℕ := fun n => (n + 1) * ((q n + 1) * (T n + 1))
  have hpolyQ : PolynomiallyBounded polyQ := by fun_prop
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (blindSigGame (f n) (q n) (A n)) : ℝ) ≤
        2 * ((polyQ n : ℝ) * (((S n + 1 : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ)) +
          (eps n : ℝ)) + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hA, hInv] with n hAn hInvn
    have hreg : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q n + 1) * (T n + 1) : ℕ) : ℝ) ≤
        (((S n + n + 1) * ((q n + 1) * (T n + 1)) : ℕ) : ℝ) := by
      push_cast
      linarith
    have hb := (airom_blindSig_le_two_of_cti_le (f n) (A n) hAn
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hreg
      fun O σ => NNReal.coe_le_coe.mpr (hInvn O σ)).2
    have hmul : S n + n + 1 ≤ (n + 1) * (S n + 1) := by nlinarith
    have hdiv : (((S n + n + 1) * ((q n + 1) * (T n + 1)) : ℕ) : ℝ) /
        (Fintype.card (Salt n) : ℝ) ≤
        (polyQ n : ℝ) * (((S n + 1 : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ)) := by
      have hmul' : (((S n + n + 1) * ((q n + 1) * (T n + 1)) : ℕ) : ℝ) ≤
          (polyQ n : ℝ) * ((S n + 1 : ℕ) : ℝ) := by
        calc (((S n + n + 1) * ((q n + 1) * (T n + 1)) : ℕ) : ℝ)
            ≤ ((((n + 1) * (S n + 1)) * ((q n + 1) * (T n + 1)) : ℕ) : ℝ) := by
              exact_mod_cast Nat.mul_le_mul_right ((q n + 1) * (T n + 1)) hmul
          _ = (polyQ n : ℝ) * ((S n + 1 : ℕ) : ℝ) := by
            simp only [polyQ]
            push_cast
            ring
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hmul' (Nat.cast_nonneg _)
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    linarith
  negligible eventually hle

end Asymptotic

end Cslib.Crypto.AIROM.SaltedBlindSig
