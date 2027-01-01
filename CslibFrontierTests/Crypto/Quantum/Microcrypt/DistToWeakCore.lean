/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Crypto.Quantum.Microcrypt.DistToWeakCore
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontierTests.Crypto.Quantum.Microcrypt.SamplingOWPuzzCore

/-!
# Test Suite for Probability-Level `DistOWPuzz ⇒ Weak OWPuzz` Reduction Step

Concrete zero-hypothesis non-vacuity witnesses exercising the public theorems of
`CslibFrontier.Crypto.Quantum.Microcrypt.DistToWeakCore`:

1. Non-uniform correlated 1-bit puzzle (`Pr[a = p | p] = 3 / 4`, `Pr[a ≠ p | p] = 1 / 4`,
   `m = 1, kMax = 7, γ = 1 / 4, Δ = 2, η = 1 / 4`) witnessing `distInverterTVError_eq_sum_dist`,
   `hashWeakOWPuzz_completeness_le`, `hashPuzzleFailAt_le_mul_puzzleFailProb`,
   `distOWPuzz_to_weakOWPuzz_fixedK`, and `distOWPuzz_to_weakOWPuzz_core` (including both `t = 0`
   and `t = 1`).
2. Infinite-family asymptotic witnesses:
   - Concrete all-`false` breaker `constFalseBreaker` on the constant `biasedPuzzleS` ensemble
     genuinely discharging the antecedent of `isWeakOWPuzz_of_selfEstInverter_fail`
     (`distInverterTVError = 1 / 2 > (lam + 1)⁻¹` for `lam ≥ 2`) to deduce
     `Cslib.Crypto.Negligible` completeness error and `IsWeakOWPuzzAgainst Wconst 17`.
   - End-to-end `SamplingOWPuzzCore` chaining witness (`isWeakOWPuzz_of_zeroProbApproximator_fail`)
     reusing `xorBiasedEnsemble` and the explicit strictly positive polynomial schedule
     `xorPolySchedule` from `SamplingOWPuzzCore` with explicit exponent `35`.
   - Negative and positive quantifier-order separation witnesses on `unitBoolPuzzleEnsemble`
     separating `IsWeakOWPuzzAgainst unitBoolPuzzleEnsemble d (polyFailBreaker d)` (false) from
     `IsWeakOWPuzzAgainst unitBoolPuzzleEnsemble (d + 2) (polyFailBreaker d)` (true).
-/

-- This test module intentionally exports no declarations.
set_option linter.privateModule false
set_option autoImplicit false

namespace CslibFrontierTests.Crypto.Quantum.Microcrypt.DistToWeakCore

open Finset Cslib Cslib.Probability Cslib.Crypto.Quantum.Microcrypt
open CslibFrontierTests.Crypto.Quantum.Microcrypt.SamplingOWPuzzCore
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### 1. Concrete Correlated Non-Uniform 1-Bit Puzzle & Reduction Witnesses -/

/-- Correlated biased coin: matches `p` with probability `3 / 4` and flips `p` with probability
`1 / 4`. -/
private noncomputable def corrCoin34 (p : Bool) : PMF Bool :=
  PMF.coin ⟨if p then 3 / 4 else 1 / 4, by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩

/-- Non-uniform correlated 1-bit puzzle sampler `(p, a)` with `p ~ Uniform(Bool)` and
`a ~ corrCoin34 p`. -/
private noncomputable def biasedPuzzleS : PMF (Bool × Bool) :=
  (PMF.uniformOfFintype Bool).bind fun p => (corrCoin34 p).map (p, ·)

private theorem biasedPuzzleS_cond_apply_toReal (p b : Bool) :
    (PMF.conditionalSnd biasedPuzzleS p b).toReal = if b = p then 3 / 4 else 1 / 4 := by
  have hp : p ∈ (PMF.uniformOfFintype Bool).support := by
    simp only [PMF.mem_support_iff, PMF.uniformOfFintype_apply, ne_eq, ENNReal.inv_eq_zero,
      ENNReal.natCast_ne_top, not_false_eq_true]
  rw [biasedPuzzleS, PMF.conditionalSnd_bind_pair _ _ p hp, corrCoin34, PMF.coin_apply_toReal]
  cases p <;> cases b <;> norm_num

private theorem biasedPuzzleS_every_typical (ps : Fin 1 → Bool) (as : BitString 1) :
    IsTypicalAnswer biasedPuzzleS 1 (1 / 4) 2 ps as := by
  refine ⟨fun j => ?_, ?_⟩
  · rw [biasedPuzzleS_cond_apply_toReal]
    split_ifs <;> norm_num
  · have hH0 : 0 ≤ PMF.conditionalEntropy biasedPuzzleS := PMF.conditionalEntropy_nonneg _
    have hH1 : PMF.conditionalEntropy biasedPuzzleS ≤ 1 :=
      PMF.conditionalEntropy_bool_le_one biasedPuzzleS
    have hsurp0 : 0 ≤ PMF.surprisal (PMF.conditionalSnd biasedPuzzleS (ps 0)) (as 0) :=
      PMF.surprisal_nonneg _ _
    have hsurp2 : PMF.surprisal (PMF.conditionalSnd biasedPuzzleS (ps 0)) (as 0) ≤ 2 := by
      refine PMF.surprisal_le_of_mass_ge _ _ ?_
      rw [biasedPuzzleS_cond_apply_toReal,
        show (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 by
          rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two,
            Real.rpow_natCast]
          norm_num]
      split_ifs <;> norm_num
    rw [Fin.sum_univ_one, Nat.cast_one, one_mul, abs_le]
    constructor <;> linarith

open Classical in
/-- Exact accepting breaker for `hashWeakOWPuzz`: given any satisfiable puzzle `q`, outputs a
valid preimage via `Classical.choose`, achieving `puzzleFailProb = 0` when every honest draw is
typical. -/
private noncomputable def exactHashBreaker {P : Type*} [Fintype P] (S : PMF (P × Bool))
    (m kMax : ℕ) (γ Δ : ℝ) (q : HashPuzzle P m kMax) : PMF (BitString m) :=
  if h : ∃ a', hashPuzzleVer S m kMax γ Δ q a' then PMF.pure h.choose else PMF.pure (fun _ => false)

private theorem exactHashBreaker_failProb_zero (kMax : ℕ) :
    puzzleFailProb (hashWeakOWPuzz biasedPuzzleS 1 kMax (1 / 4) 2)
      (exactHashBreaker biasedPuzzleS 1 kMax (1 / 4) 2) = 0 := by
  rw [puzzleFailProb, hashWeakOWPuzz, hashPuzzleSampler]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_bind, PMF.bind_map,
    PMF.toOuterMeasure_bind_toReal]
  refine Finset.sum_eq_zero fun ω _ => ?_
  rw [Finset.sum_eq_zero, mul_zero]
  intro k _
  rw [Finset.sum_eq_zero, mul_zero]
  intro rows _
  have hex : ∃ a', hashPuzzleVer biasedPuzzleS 1 kMax (1 / 4) 2
      ⟨fun j => (ω j).1, k, rows, prefixLinearHash k rows (fun j => (ω j).2)⟩ a' :=
    ⟨fun j => (ω j).2, rfl, biasedPuzzleS_every_typical _ _⟩
  have hzero :
      (((exactHashBreaker biasedPuzzleS 1 kMax (1 / 4) 2
          ⟨fun j => (ω j).1, k, rows, prefixLinearHash k rows (fun j => (ω j).2)⟩).map
        fun a' => (⟨fun j => (ω j).1, k, rows,
          prefixLinearHash k rows (fun j => (ω j).2)⟩, a')).toOuterMeasure
        {pa | ¬ hashPuzzleVer biasedPuzzleS 1 kMax (1 / 4) 2 pa.1 pa.2}).toReal = 0 := by
    rw [exactHashBreaker, dite_eq_left hex, PMF.pure_map, PMF.toOuterMeasure_pure_apply]
    split_ifs with h
    · exact absurd hex.choose_spec h
    · exact ENNReal.toReal_zero
  rw [hzero, mul_zero]

/-- Concrete witness exercising `distInverterTVError_eq_sum_dist`,
`hashWeakOWPuzz_completeness_le`, `hashPuzzleFailAt_le_mul_puzzleFailProb`,
`distOWPuzz_to_weakOWPuzz_fixedK`, and `distOWPuzz_to_weakOWPuzz_core` (at both `t = 0` and
`t = 1`) on a correlated non-uniform 1-bit puzzle. Here `m = 1, t ∈ {0, 1}` exercises parameter
non-vacuity and the `t = 0` boundary (the RHS exceeds `1`); the non-trivial `< 1` regime is
witnessed asymptotically via `constFalseBreaker` in `witness_asymptotic_and_chaining`. -/
private theorem witness_concrete_reduction :
    let S := biasedPuzzleS
    let B := exactHashBreaker S 1 7 (1 / 4) 2
    let k1 : Fin 8 := ⟨1, by omega⟩
    let δtyp := puzzleCompletenessError (hashWeakOWPuzz S 1 7 (1 / 4) 2)
    let δlhl1 := 2 * δtyp +
      Real.sqrt ((2 : ℝ) ^ (1 : ℕ) *
        (2 * (2 : ℝ) ^ (-((1 : ℝ) * PMF.conditionalEntropy S - 2)))) / 2
    distInverterTVError S corrCoin34 = 0 ∧
      puzzleCompletenessError (hashWeakOWPuzz S 1 7 (1 / 4) 2) ≤
        1 * (1 / 4 : ℝ) +
          2 * Real.exp
            (-2 * (2 - 1 * (1 / 4 : ℝ)) ^ 2 / (1 * (Real.logb 2 (1 / 4 : ℝ)⁻¹) ^ 2)) ∧
      hashPuzzleFailAt S 1 7 (1 / 4) 2 B k1 = 0 ∧
      distInverterTVError S (fixedKInverter (by omega : 0 < 1) S k1 B) ≤
        2 * (hashPuzzleFailAt S 1 7 (1 / 4) 2 B k1 + δlhl1) +
          Real.sqrt ((hashPuzzleFailAt S 1 7 (1 / 4) 2 B k1 + δlhl1) / (1 : ℝ)) +
          Real.sqrt
            (max 0 ((1 : ℝ) * PMF.conditionalEntropy S + 2 - 1) * Real.log 2 / (2 * 1)) ∧
      distInverterTVError S (selfEstInverter (by omega : 0 < 1) S 0 12 B) ≤
        2 * (7 + 1 : ℝ) * Real.exp (-(0 : ℝ) / 32) +
        2 * ((7 + 1 : ℝ) * puzzleFailProb (hashWeakOWPuzz S 1 7 (1 / 4) 2) B +
          2 * δtyp + (1 / 4 : ℝ)) +
        Real.sqrt (((7 + 1 : ℝ) * puzzleFailProb (hashWeakOWPuzz S 1 7 (1 / 4) 2) B +
          2 * δtyp + (1 / 4 : ℝ)) / (1 : ℝ)) +
        Real.sqrt ((2 * 2 + (12 : ℝ) + 3) * Real.log 2 / (2 * (1 : ℝ))) ∧
      distInverterTVError S (selfEstInverter (by omega : 0 < 1) S 1 12 B) ≤
        2 * (7 + 1 : ℝ) * Real.exp (-(1 : ℝ) / 32) +
        2 * ((7 + 1 : ℝ) * puzzleFailProb (hashWeakOWPuzz S 1 7 (1 / 4) 2) B +
          2 * δtyp + (1 / 4 : ℝ)) +
        Real.sqrt (((7 + 1 : ℝ) * puzzleFailProb (hashWeakOWPuzz S 1 7 (1 / 4) 2) B +
          2 * δtyp + (1 / 4 : ℝ)) / (1 : ℝ)) +
        Real.sqrt ((2 * 2 + (12 : ℝ) + 3) * Real.log 2 / (2 * (1 : ℝ))) := by
  intro S B k1 δtyp δlhl1
  have htv0 : distInverterTVError S corrCoin34 = 0 := by
    rw [distInverterTVError_eq_sum_dist]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hp : p ∈ (PMF.uniformOfFintype Bool).support := by
      simp only [PMF.mem_support_iff, PMF.uniformOfFintype_apply, ne_eq, ENNReal.inv_eq_zero,
        ENNReal.natCast_ne_top, not_false_eq_true]
    rw [show S = biasedPuzzleS from rfl, biasedPuzzleS, PMF.conditionalSnd_bind_pair _ _ p hp,
      dist_self, mul_zero]
  have hfailAt0 : hashPuzzleFailAt S 1 7 (1 / 4) 2 B k1 = 0 := by
    have hle := hashPuzzleFailAt_le_mul_puzzleFailProb S 1 7 (1 / 4) 2 B k1
    rw [exactHashBreaker_failProb_zero 7, mul_zero] at hle
    exact le_antisymm hle ENNReal.toReal_nonneg
  have hlog4 : Real.logb 2 (1 / 4 : ℝ)⁻¹ = 2 := by
    rw [show (1 / 4 : ℝ)⁻¹ = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, Nat.cast_ofNat, mul_one]
  have hhb : 2 * (2 : ℝ) + 2 * Real.logb 2 (1 / 4 : ℝ)⁻¹ + 4 ≤ (12 : ℕ) := by
    rw [hlog4]
    norm_num
  have hfix := distOWPuzz_to_weakOWPuzz_fixedK (by omega : 0 < 1) S (γ := 1 / 4) (Δ := 2)
    (by norm_num) k1 B
  have hcore0 := distOWPuzz_to_weakOWPuzz_core (by omega : 0 < 1) S (t := 0)
    (γ := 1 / 4) (Δ := 2) (η := 1 / 4) (b := 12) (by norm_num) (by norm_num) B (by norm_num) hhb
  have hcore1 := distOWPuzz_to_weakOWPuzz_core (by omega : 0 < 1) S (t := 1)
    (γ := 1 / 4) (Δ := 2) (η := 1 / 4) (b := 12) (by norm_num) (by norm_num) B (by norm_num) hhb
  exact ⟨htv0,
    by simpa only [Nat.cast_one] using
      hashWeakOWPuzz_completeness_le S (by omega : 0 < 1) 7 (by norm_num) (by norm_num)
        (by norm_num),
    hfailAt0,
    by simpa only [hashLhlError, k1, one_ne_zero, ↓reduceIte, Nat.cast_one] using hfix,
    by simpa only [selfEstErrorBudget, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] using hcore0,
    by simpa only [selfEstErrorBudget, Nat.cast_one, Nat.cast_ofNat] using hcore1⟩

/-! ### 2. Infinite-Family Concrete Antecedent & `SamplingOWPuzzCore` Chaining Witnesses -/

private noncomputable def constBiasedEnsemble : OneBitPuzzleEnsemble where
  Puzz _ := Bool
  fintypePuzz _ := inferInstance
  samp _ := biasedPuzzleS

/-- Concrete failing breaker returning the all-`false` string on every hashed puzzle; its induced
`selfEstInverter` collapses to `PMF.pure false`, which has TV error `1 / 2` against
`biasedPuzzleS`, genuinely discharging the antecedent of `isWeakOWPuzz_of_selfEstInverter_fail`. -/
private noncomputable def constFalseBreaker (lam : ℕ)
    (_q : (hashWeakOWPuzzEnsemble constBiasedEnsemble 1).Puzz lam) :
    PMF ((hashWeakOWPuzzEnsemble constBiasedEnsemble 1).Ans lam) :=
  PMF.pure (fun _ => false)

private theorem selfEstInverter_constFalse {P : Type*} [Fintype P] {m kMax : ℕ}
    (hm : 0 < m) (S : PMF (P × Bool)) (t b : ℕ)
    (B : HashPuzzle P m kMax → PMF (BitString m))
    (hB : ∀ q, B q = PMF.pure (fun _ => false)) (pStar : P) :
    selfEstInverter hm S t b B pStar = PMF.pure false := by
  have hfix : ∀ k : Fin (kMax + 1), fixedKInverter hm S k B pStar = PMF.pure false := fun k => by
    simp only [fixedKInverter, hB, PMF.pure_map]
    simp_rw [PMF.bind_const]
  rw [selfEstInverter]
  simp_rw [hfix]
  exact PMF.bind_const _ _

private theorem distInverterTVError_biasedPuzzleS_constFalse :
    distInverterTVError biasedPuzzleS (fun _ => PMF.pure false) = 1 / 2 := by
  rw [distInverterTVError_eq_sum_dist, Fintype.sum_bool]
  have hmarg : ∀ p : Bool, ((biasedPuzzleS.map Prod.fst) p).toReal = 1 / 2 := fun p => by
    have hmap : biasedPuzzleS.map Prod.fst = PMF.uniformOfFintype Bool := by
      rw [biasedPuzzleS, PMF.map_bind]
      simp_rw [PMF.map_comp, Function.comp_def]
      change ((PMF.uniformOfFintype Bool).bind fun a =>
        (corrCoin34 a).map (Function.const Bool a)) = _
      simp_rw [PMF.map_const]
      exact PMF.bind_pure _
    rw [hmap, PMF.uniformOfFintype_apply, Fintype.card_bool]
    simp only [Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  have hd : ∀ p : Bool,
      dist (PMF.conditionalSnd biasedPuzzleS p) (PMF.pure false) = if p then 3 / 4 else 1 / 4 := by
    intro p
    rw [PMF.dist_bool (PMF.conditionalSnd biasedPuzzleS p) (PMF.pure false),
      biasedPuzzleS_cond_apply_toReal, PMF.pure_apply]
    cases p <;> norm_num
  rw [hmarg true, hmarg false, hd true, hd false]
  norm_num

/-- Concrete zero-hypothesis asymptotic witness:
1. Instantiates `isWeakOWPuzz_of_selfEstInverter_fail` on `constBiasedEnsemble` and
   `constFalseBreaker`, genuinely discharging its antecedent (`1 / (lam + 1) < 1 / 2` for
   `lam ≥ 2`) to conclude `Cslib.Crypto.Negligible` completeness error and
   `IsWeakOWPuzzAgainst Wconst 17 constFalseBreaker`.
2. Instantiates `isWeakOWPuzz_of_zeroProbApproximator_fail` on `xorBiasedEnsemble` with the
   explicit strictly positive polynomial schedule `xorPolySchedule` (`0 < xorPolySchedule lam`)
   from `CslibFrontierTests.Crypto.Quantum.Microcrypt.SamplingOWPuzzCore`, yielding explicit
   weak-OWPuzz security exponent `35 = 6 * (3 * 1 + 1) + 11`. -/
private theorem witness_asymptotic_and_chaining :
    let Wconst := hashWeakOWPuzzEnsemble constBiasedEnsemble 1
    let W := hashWeakOWPuzzEnsemble (prefixPuzzleEnsemble xorBiasedEnsemble) 4
    (Cslib.Crypto.Negligible fun lam =>
      Real.toNNReal (puzzleCompletenessError (Wconst.puzzle lam))) ∧
    IsWeakOWPuzzAgainst Wconst 17 constFalseBreaker ∧
    (∀ lam, 0 < xorPolySchedule lam) ∧
    (Cslib.Crypto.Negligible fun lam => Real.toNNReal (puzzleCompletenessError (W.puzzle lam))) ∧
    ∀ (B : ∀ lam, W.Puzz lam → PMF (W.Ans lam)),
      (∃ N : ℕ, ∀ lam, N ≤ lam →
        ¬ ApproximatesZeroProbAt (xorBiasedEnsemble.family lam)
            (zeroProbApproximator (xorHide (lam + 1))
              (selfEstInverter (by positivity : 0 < hashWeakRepCount 4 lam)
                (prefixPuzzleSampler (xorBiasedEnsemble.family lam)
                  (xorBiasedEnsemble.outLen_pos lam))
                (selfEstTrials lam) (selfEstBackoff 4 lam) (B lam))
              (xorPolySchedule lam))
            (1 / 4) (1 / 3) (2 * (1 / 2) / 3)) →
      IsWeakOWPuzzAgainst W 35 B := by
  intro Wconst W
  obtain ⟨hcomp_c, hweak_c⟩ := isWeakOWPuzz_of_selfEstInverter_fail constBiasedEnsemble 1
  have hante : ∃ N : ℕ, ∀ lam, N ≤ lam →
      1 / ((lam + 1 : ℝ) ^ 1) <
        distInverterTVError (constBiasedEnsemble.samp lam)
          (selfEstInverter (by positivity : 0 < 64 * (lam + 1) ^ (4 * 1 + 6))
            (constBiasedEnsemble.samp lam) (32 * (lam + 1))
            (16 * (lam + 1) ^ (2 * 1 + 5) + 2 * (lam + 1) + 6) (constFalseBreaker lam)) := by
    refine ⟨2, fun lam hlam => ?_⟩
    have hinv : selfEstInverter (by positivity : 0 < 64 * (lam + 1) ^ (4 * 1 + 6))
        (constBiasedEnsemble.samp lam) (32 * (lam + 1))
        (16 * (lam + 1) ^ (2 * 1 + 5) + 2 * (lam + 1) + 6) (constFalseBreaker lam) =
        fun _ => PMF.pure false := by
      funext pStar
      exact selfEstInverter_constFalse _ _ _ _ (constFalseBreaker lam) (fun _ => rfl) pStar
    rw [hinv]
    have htv : distInverterTVError (constBiasedEnsemble.samp lam) (fun _ => PMF.pure false) =
        1 / 2 := distInverterTVError_biasedPuzzleS_constFalse
    rw [htv, pow_one, div_lt_div_iff₀ (by positivity) (by norm_num)]
    have h3 : (3 : ℝ) ≤ (lam + 1 : ℝ) := by exact_mod_cast (by omega : 3 ≤ lam + 1)
    linarith
  have hout : ∀ lam, xorBiasedEnsemble.outLen lam ≤ (lam + 1) ^ 1 := fun lam => by
    simp only [xorBiasedEnsemble, pow_one, le_refl]
  have hac : ∀ lam, AntiConcentrates (xorBiasedEnsemble.family lam) (3 / 2) (1 / 2) :=
    fun lam => xorBiasedFamily_antiConcentrates (Nat.succ_pos lam)
  have hhide : ∀ lam, HasHiding (xorBiasedEnsemble.family lam) (xorHide (lam + 1)) 0 :=
    fun lam => xorBiasedFamily_hasHiding (lam + 1)
  have hδ : ∀ lam, 0 ≤ lam → (0 : ℝ) ≤ (1 / 2 : ℝ) / 18 := fun _ _ => by norm_num
  obtain ⟨hcomp_x, hweak_x⟩ := isWeakOWPuzz_of_zeroProbApproximator_fail xorBiasedEnsemble
    (fun lam => xorHide (lam + 1)) (fun _ => 0) (d_n := 1) (N_hide := 0)
    (α := 3 / 2) (c := 1 / 2) (ε := 1 / 4) hout (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hac hhide hδ xorPolySchedule xorPolySchedule_ge
  exact ⟨hcomp_c, hweak_c constFalseBreaker hante, fun _ => Nat.add_pos_left Nat.zero_lt_one _,
    hcomp_x, hweak_x⟩

/-! ### 3. Quantifier-Order Separation Witnesses for `IsWeakOWPuzzAgainst` -/

/-- Degenerate zero-completeness-error one-way puzzle ensemble on `Unit` puzzles and `Bool`
answers accepting only `true`, used to separate exponent quantifier orders in
`IsWeakOWPuzzAgainst`. -/
noncomputable def unitBoolPuzzleEnsemble : OneWayPuzzleEnsemble where
  Puzz _ := Unit
  Ans _ := Bool
  fintypePuzz _ := inferInstance
  fintypeAns _ := inferInstance
  puzzle _ :=
    { samp := PMF.pure ((), true)
      ver := fun _ b => b = true }

/-- Breaker family `B_k` failing on `unitBoolPuzzleEnsemble` with exact probability
`1 / (lam + 1)^(k + 1)`. -/
noncomputable def polyFailBreaker (k lam : ℕ) (_ : Unit) : PMF Bool :=
  have hp_le : (1 : ℝ) / ((lam + 1 : ℝ) ^ (k + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) lam])
  PMF.coin ⟨1 - 1 / ((lam + 1 : ℝ) ^ (k + 1)), sub_nonneg.mpr hp_le,
    by linarith [show (0 : ℝ) ≤ 1 / ((lam + 1 : ℝ) ^ (k + 1)) by positivity]⟩

private theorem puzzleFailProb_unitBoolPuzzleEnsemble (k lam : ℕ) :
    puzzleFailProb (unitBoolPuzzleEnsemble.puzzle lam) (polyFailBreaker k lam) =
      1 / ((lam + 1 : ℝ) ^ (k + 1)) := by
  dsimp only [puzzleFailProb, unitBoolPuzzleEnsemble]
  simp only [PMF.pure_map, PMF.pure_bind, PMF.toOuterMeasure_map_apply]
  have hset : ((fun x : Bool => ((), x)) ⁻¹' {pa | ¬ pa.2 = true}) = {false} := by
    ext b
    cases b <;> simp
  rw [hset, PMF.toOuterMeasure_apply_singleton, polyFailBreaker, PMF.coin_apply_toReal]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

/-- Negative and positive quantifier-order separation witnesses for `IsWeakOWPuzzAgainst`:
`unitBoolPuzzleEnsemble` has zero completeness error, and for every `d : ℕ`, `polyFailBreaker d`
fails `IsWeakOWPuzzAgainst unitBoolPuzzleEnsemble d` while satisfying
`IsWeakOWPuzzAgainst unitBoolPuzzleEnsemble (d + 2)`. -/
theorem witness_weakOWPuzz_quantifier_separation :
    (∀ lam, puzzleCompletenessError (unitBoolPuzzleEnsemble.puzzle lam) = 0) ∧
    (∀ d : ℕ, ¬ IsWeakOWPuzzAgainst unitBoolPuzzleEnsemble d (polyFailBreaker d)) ∧
    (∀ d : ℕ, IsWeakOWPuzzAgainst unitBoolPuzzleEnsemble (d + 2) (polyFailBreaker d)) := by
  have hcomp : ∀ lam, puzzleCompletenessError (unitBoolPuzzleEnsemble.puzzle lam) = 0 := fun _ => by
    rw [puzzleCompletenessError, unitBoolPuzzleEnsemble, PMF.toOuterMeasure_pure_apply]
    simp
  have hneg : ∀ d : ℕ, ¬ IsWeakOWPuzzAgainst unitBoolPuzzleEnsemble d (polyFailBreaker d) := by
    intro d ⟨N, hN⟩
    have hlt := hN N le_rfl
    rw [puzzleFailProb_unitBoolPuzzleEnsemble] at hlt
    have hle : 1 / ((N + 1 : ℝ) ^ (d + 1)) ≤ 1 / ((N + 1 : ℝ) ^ d) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [pow_succ]
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ N + 1) d, Nat.cast_nonneg (α := ℝ) N]
    linarith
  have hpos : ∀ d : ℕ, IsWeakOWPuzzAgainst unitBoolPuzzleEnsemble (d + 2) (polyFailBreaker d) := by
    intro d
    refine ⟨1, fun lam hlam => ?_⟩
    rw [puzzleFailProb_unitBoolPuzzleEnsemble]
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    have h2 : (2 : ℝ) ≤ (lam + 1 : ℝ) := by exact_mod_cast (by omega : 2 ≤ lam + 1)
    rw [pow_succ (lam + 1 : ℝ) (d + 1)]
    nlinarith [pow_pos (by positivity : (0 : ℝ) < lam + 1) (d + 1)]
  exact ⟨hcomp, hneg, hpos⟩

end CslibFrontierTests.Crypto.Quantum.Microcrypt.DistToWeakCore
