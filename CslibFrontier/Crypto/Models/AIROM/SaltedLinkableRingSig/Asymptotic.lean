/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.Bounds
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Positivity

/-!
# Asymptotic Salt-Freshness `AI-ROM` Lifting Steps for Salted Linkable Ring Signatures

These theorems fall short of standalone asymptotic LRS unforgeability or signer-anonymity
security: they are **salt-freshness lifting steps** that lift the concrete `AI-ROM` lifting steps of
`CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.Bounds` to `Negligible` statements over
families of parameters indexed by the security parameter `k`, with every hypothesis on the
adversary required only eventually (`Filter.Eventually`). No LRS reduction to a distinct hardness or
extraction experiment is proved; LRS unforgeability and anonymity reductions remain open, and
because `AIROMAdversary` is computationally unbounded, an explicit 1-query anonymity adversary can
recover `sk 0` by discrete logarithm to break `SaltFreshDistBound` with advantage `1 - O(1 / |G|)`.

* For the unforgeability experiment (a search game), the factor-`2` presampling form applies with
  the single linear budget `P k = (S k + k + 1) * T_exp k`; no polynomial-factor family is needed.
* For the anonymity experiment (a distinguishing game), the polynomial-factor budget family
  `P_d(k) = (k + 1) ^ (d + 1) * (S k + k + 1) * T_exp k` of
  `CslibFrontier.Crypto.Models.AIROM.PolyLift` applies.

## Main results

* `Cslib.Crypto.AIROM.negligible_airom_saltedLrsForge_of_saltFresh_le`: asymptotic salt-freshness
  lifting step for the unforgeability experiment.
* `Cslib.Crypto.AIROM.negligible_airom_saltedLrsAnon_of_saltFresh_le`: asymptotic salt-freshness
  lifting step for the anonymity experiment.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

variable {Salt K G R Tg M State : ℕ → Type} {N S T : ℕ → ℕ} [∀ k, NeZero (N k)]
  [∀ k, Ring (K k)] [∀ k, AddCommGroup (G k)] [∀ k, Module (K k) (G k)]
  [∀ k, Fintype (K k)] [∀ k, Nonempty (K k)]
  [∀ k, Fintype (Salt k)] [∀ k, Nonempty (Salt k)] [∀ k, DecidableEq (Salt k)]
  [∀ k, Fintype (Tg k)] [∀ k, DecidableEq (Tg k)] [∀ k, Fintype (G k)] [∀ k, DecidableEq (G k)]
  [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)] [∀ k, Fintype (R k)] [∀ k, Nonempty (R k)]

/-- Asymptotic salt-freshness lifting step (not a standalone unforgeability theorem): after
`airom_saltedLrsForge_le_two_of_saltFresh_le`, if `q`, `T`, and `N` are polynomially bounded,
`S k / |Salt k|` is negligible, and eventually the salt-fresh forging probability of the same game
and adversary at budget `(S k + k + 1) * T_exp k` is at most a negligible `eps k`, then the `AI-ROM`
forging probability is negligible. LRS unforgeability reductions remain open. -/
public theorem negligible_airom_saltedLrsForge_of_saltFresh_le [∀ k, DecidableEq (K k)] {q : ℕ → ℕ}
    (spec : ∀ k, SaltedLRSSpec (K k) (G k) (R k) (Tg k))
    (keyGen : ∀ k, ProbComp (Fin (N k) → K k)) (hq : PolynomiallyBounded q)
    (hT : PolynomiallyBounded T) (hN : PolynomiallyBounded N)
    (hSalt : Negligible fun k => (S k : ℝ≥0) / (Fintype.card (Salt k) : ℝ≥0))
    {ε : ℕ → ℝ≥0} (hε : Negligible ε)
    (A : ∀ k, SaltedLRSForgeAdversary (Salt k) (Tg k) (M k) (K k) (G k) (R k) (State k) (N k)
      (S k))
    (hA : ∀ᶠ k in Filter.atTop, (A k).IsQueryBounded (T k))
    (hfresh : ∀ᶠ k in Filter.atTop, ∀ σ : BitString (S k),
      SaltFreshSearchBound ((S k + k + 1) * ((q k + 1) * T k + (4 * q k + 2) * N k))
        (saltedLrsForgeBody (spec k) (keyGen k) (q k) ((A k).online σ)) (ε k)) :
    Negligible fun k =>
      Game.succProbability (saltedLrsForgeGame (spec k) (keyGen k) (q k) (A k)) := by
  have hle : ∀ᶠ k in Filter.atTop,
      (Game.succProbability (saltedLrsForgeGame (spec k) (keyGen k) (q k) (A k)) : ℝ) ≤
        2 * ((((q k + 1) * T k + (4 * q k + 2) * N k : ℕ) : ℝ) *
          (((k + 2 : ℕ) : ℝ) * ((S k : ℝ) / (Fintype.card (Salt k) : ℝ))) + (ε k : ℝ)) +
        ((2 : ℝ) ^ (k + 1))⁻¹ := by
    filter_upwards [hA, hfresh] with k hAk hfk
    by_cases hS : S k = 0
    · have h0 := airom_saltedLrsForge_le_of_advice_eq_zero_of_rom_le (spec k) (keyGen k) (A k) hS
        fun σ a => by
          simpa only [emptyOracle_toPMF_eq_uniform] using
            hfk σ ⟨∅, Nat.zero_le _, fun _ => Classical.arbitrary _⟩ a
              fun d hd => absurd hd (by simp)
      refine h0.trans ?_
      simp only [hS, Nat.cast_zero, zero_div, mul_zero, zero_add]
      exact (le_mul_of_one_le_left (NNReal.coe_nonneg _) one_le_two).trans
        (le_add_of_nonneg_right (by positivity))
    · have hreg : ((S k : ℝ) + ((k + 1 : ℕ) : ℝ)) *
          (((q k + 1) * T k + (4 * q k + 2) * N k : ℕ) : ℝ) =
          (((S k + k + 1) * ((q k + 1) * T k + (4 * q k + 2) * N k) : ℕ) : ℝ) := by
        push_cast
        ring
      have hb := airom_saltedLrsForge_le_two_of_saltFresh_le (spec k) (keyGen k) (A k) hAk
        (slack := ((k + 1 : ℕ) : ℝ)) (by positivity) hreg.le hfk
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
      have hmul : S k + k + 1 ≤ (k + 2) * S k :=
        calc S k + k + 1 = S k + (k + 1) := by ring
          _ ≤ S k + (k + 1) * S k :=
            Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hS)) _
          _ = (k + 2) * S k := by ring
      have hdiv : ((S k + k + 1 : ℕ) : ℝ) / (Fintype.card (Salt k) : ℝ) ≤
          ((k + 2 : ℕ) : ℝ) * ((S k : ℝ) / (Fintype.card (Salt k) : ℝ)) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hmul) (Nat.cast_nonneg _)
      have hterm : (((S k + k + 1) * ((q k + 1) * T k + (4 * q k + 2) * N k) : ℕ) : ℝ) /
            (Fintype.card (Salt k) : ℝ) ≤
          (((q k + 1) * T k + (4 * q k + 2) * N k : ℕ) : ℝ) *
            (((k + 2 : ℕ) : ℝ) * ((S k : ℝ) / (Fintype.card (Salt k) : ℝ))) := by
        rw [Nat.cast_mul, mul_comm, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
      refine hb.trans ?_
      gcongr
  negligible eventually hle

/-- Asymptotic salt-freshness lifting step (not a standalone anonymity theorem): after
`airom_saltedLrsAnon_le_of_saltFresh_le`, if `T` and `N` are polynomially bounded,
`S k / |Salt k|` is negligible, and for every `d` eventually the salt-fresh anonymity advantage of
the same game and adversary at budget `P_d(k)` is at most a negligible `eps d k`, then the `AI-ROM`
anonymity advantage is negligible. Because `AIROMAdversary` is computationally unbounded, a 1-query
adversary can recover `sk 0` by discrete logarithm and break `SaltFreshDistBound` with advantage
`1 - O(1 / |G|)`. LRS anonymity reductions remain open. -/
public theorem negligible_airom_saltedLrsAnon_of_saltFresh_le
    (spec : ∀ k, SaltedLRSSpec (K k) (G k) (R k) (Tg k))
    (keyGen : ∀ k, ProbComp (Fin (N k) → K k)) (hT : PolynomiallyBounded T)
    (hN : PolynomiallyBounded N)
    (hSalt : Negligible fun k => (S k : ℝ≥0) / (Fintype.card (Salt k) : ℝ≥0))
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ k, SaltedLRSAnonAdversary (Salt k) (Tg k) (M k) (K k) (G k) (R k) (State k) (N k)
      (S k))
    (hA : ∀ᶠ k in Filter.atTop, (A k).IsQueryBounded (T k))
    (hfresh : ∀ d : ℕ, ∀ᶠ k in Filter.atTop, ∀ σ : BitString (S k),
      SaltFreshDistBound ((k + 1) ^ (d + 1) * (S k + k + 1) * (2 * T k + 4 * N k))
        (saltedLrsAnonBody (spec k) (keyGen k) false ((A k).online σ))
        (saltedLrsAnonBody (spec k) (keyGen k) true ((A k).online σ)) (ε d k)) :
    Negligible fun k =>
      Game.advantage (saltedLrsAnonGame (spec k) (keyGen k) false (A k))
        (saltedLrsAnonGame (spec k) (keyGen k) true (A k)) := by
  refine negligible_of_airom_poly (T_exp := fun k => 2 * T k + 4 * N k) (c := 1)
    (by fun_prop) (fun k => by
      have hN := Nat.pos_of_ne_zero (NeZero.ne (N k))
      omega)
    hSalt hε (fun d => ?_) (fun d => ?_)
  · filter_upwards [hfresh d] with k hfk hS
    rw [NNReal.coe_one, one_mul]
    exact airom_saltedLrsAnon_le_of_advice_eq_zero_of_rom_le (spec k) (keyGen k) (A k) hS
      fun σ a => by
      simpa only [emptyOracle_toPMF_eq_uniform] using
        hfk σ ⟨∅, Nat.zero_le _, fun _ => Classical.arbitrary _⟩ a fun d hd => absurd hd (by simp)
  · filter_upwards [hA, hfresh d] with k hAk hfk _
    have hP : 1 ≤ (k + 1) ^ (d + 1) * (S k + k + 1) * (2 * T k + 4 * N k) := by
      have := Nat.pos_of_ne_zero (NeZero.ne (N k))
      exact Nat.succ_le_of_lt (by positivity)
    simpa only [NNReal.coe_one, one_mul, NNReal.coe_natCast] using
      airom_saltedLrsAnon_le_of_saltFresh_le (spec k) (keyGen k) (A k) hAk hP
        (slack := ((k + 1 : ℕ) : ℝ)) (by positivity) hfk

end Cslib.Crypto.AIROM
