/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Quantum.Microcrypt.DistToWeakCore.FixedK
public import CslibFrontier.Crypto.Quantum.Microcrypt.SamplingOWPuzzCore

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible

/-!
# Advice-Free Self-Estimating Reduction and Asymptotic `DistOWPuzz ⇒ Weak OWPuzz`

This module removes the hash-length advice `k` from
`Cslib.Crypto.Quantum.Microcrypt.distOWPuzz_to_weakOWPuzz_fixedK` by estimating the exact-match
phase transition online using zero calls to `Ver`, and lifts the resulting non-asymptotic
reduction to asymptotic ensembles and `SamplingOWPuzzCore` chaining.

## Main definitions

* `Cslib.Crypto.Quantum.Microcrypt.exactMatchTranscriptPMF`,
  `Cslib.Crypto.Quantum.Microcrypt.estThreshold`,
  `Cslib.Crypto.Quantum.Microcrypt.estHashLen`,
  `Cslib.Crypto.Quantum.Microcrypt.selfEstInverter`,
  `Cslib.Crypto.Quantum.Microcrypt.selfEstErrorBudget`: advice-free, zero-verifier-call
  self-estimating black-box distributional inverter and its combined error budget.
* `Cslib.Crypto.Quantum.Microcrypt.prefixPuzzleEnsemble`,
  `Cslib.Crypto.Quantum.Microcrypt.hashWeakRepCount`,
  `Cslib.Crypto.Quantum.Microcrypt.selfEstTrials`,
  `Cslib.Crypto.Quantum.Microcrypt.selfEstBackoff`,
  `Cslib.Crypto.Quantum.Microcrypt.hashWeakOWPuzzEnsemble`: asymptotic polynomial schedules and
  hashed weak one-way puzzle ensemble.

## Main results

* `Cslib.Crypto.Quantum.Microcrypt.distOWPuzz_to_weakOWPuzz_core`: non-asymptotic TV-error bound
  for `selfEstInverter`.
* `Cslib.Crypto.Quantum.Microcrypt.hashWeakOWPuzzEnsemble_negligible_completeness`: negligible
  completeness error of `hashWeakOWPuzzEnsemble`.
* `Cslib.Crypto.Quantum.Microcrypt.isWeakOWPuzz_of_selfEstInverter_fail`,
  `Cslib.Crypto.Quantum.Microcrypt.isWeakOWPuzz_of_zeroProbApproximator_fail`: asymptotic
  probability-level steps from failure of `selfEstInverter` (or composed `zeroProbApproximator`
  from `SamplingOWPuzzCore`) to weak one-way puzzle hardness.

## Implementation notes

* `estThreshold` locates the first level `k` whose empirical exact-match frequency in `t` honest
  trials reaches `1 / 2`. Whenever Hoeffding concentrates every level within `1 / 8` of
  `exactMatchProb`, pigeonhole over two consecutive high levels `{k1, k1 + 1}` guarantees that at
  least one passes while every low level fails, bracketing `k̂_thresh` within
  `(m H̄ - Δ - 3, m H̄ + Δ + 5)`.
* Backing off via truncated subtraction `k̂ = k̂_thresh - b` keeps the KL gap bounded by
  `2 Δ + b + 3` while either forcing the LHL term below `η` or hitting `k̂ = 0` (where the LHL
  error vanishes identically).
* The asymptotic polynomial schedules (`hashWeakRepCount`, `selfEstTrials`, `selfEstBackoff`) and
  `selfEstErrorBudget` are exposed as reducible `abbrev`s so theorem statements remain readable
  without hiding any parameter dependence from callers.

## References

* [K.-M. Chung, E. Goldin, M. Gray, *On Central Primitives for Quantum Cryptography with
  Classical Communication*][ChungGoldinGray2024], Section 10.2 (`arXiv:2402.17715v2`).
* [R. Impagliazzo, M. Luby, *One-Way Functions are Essential for Complexity Based
  Cryptography*][ImpagliazzoLuby1989].
* [D. Khurana, K. Tomer, *Founding Quantum Cryptography on Quantum Advantage, or, Towards
  Cryptography from #P-Hardness*][KhuranaTomer2025].
-/

set_option autoImplicit false

open Finset
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

namespace Cslib.Crypto.Quantum.Microcrypt

open Cslib Cslib.Probability

public section

/-! ### Section 1: Advice-Free Self-Estimation of `k̂` (0 Advice, 0 `Ver` Calls) -/

section SelfEstimation

/-- Full estimation transcript of `t` independent exact-match trials at every `k : Fin (kMax + 1)`
(making `(kMax + 1) * t` black-box calls to `B`, `m * (kMax + 1) * t` draws from `S`, and `0`
calls to `Ver`). -/
@[expose] noncomputable def exactMatchTranscriptPMF {P : Type*} [Fintype P]
    (S : PMF (P × Bool)) (m kMax t : ℕ)
    (B : HashPuzzle P m kMax → PMF (BitString m)) :
    PMF (Fin (kMax + 1) → Fin t → Bool) :=
  PMF.pi fun k : Fin (kMax + 1) => PMF.pi fun _ : Fin t => exactMatchTrialPMF S m kMax B k

/-- Empirical threshold `k̂_thresh`: smallest `k : Fin (kMax + 1)` whose exact-match count reaches
at least `t / 2` (i.e. `t ≤ 2 * matchCount`), defaulting to `Fin.last kMax` if none qualifies. -/
@[expose] def estThreshold {kMax t : ℕ}
    (tr : Fin (kMax + 1) → Fin t → Bool) : Fin (kMax + 1) :=
  let S := Finset.univ.filter fun k : Fin (kMax + 1) =>
    t ≤ 2 * #{r : Fin t | tr k r = true}
  if h : S.Nonempty then S.min' h else Fin.last kMax

/-- Backed-off hash length `k̂ := k̂_thresh - b` (truncated subtraction in `ℕ`). -/
@[expose] def estHashLen {kMax t : ℕ} (b : ℕ)
    (tr : Fin (kMax + 1) → Fin t → Bool) : Fin (kMax + 1) :=
  ⟨(estThreshold tr).val - b, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (estThreshold tr).isLt⟩

/-- **Advice-free, zero-verifier-call self-estimating distributional inverter (probability-level):**
run `(kMax + 1) * t` honest exact-match trials to locate the entropy transition `k̂_thresh`
without external entropy advice, back off by `b` bits to `k̂`, and invoke
`fixedKInverter hm S k̂ B pStar` (`(kMax + 1) * t + 1` total calls to `B`; unbounded `PMF`
construction with no machine-class uniformity certificate yet, tracked in #12301). -/
@[expose] noncomputable def selfEstInverter {P : Type*} [Fintype P] {m kMax : ℕ}
    (hm : 0 < m) (S : PMF (P × Bool)) (t b : ℕ)
    (B : HashPuzzle P m kMax → PMF (BitString m)) (pStar : P) : PMF Bool :=
  (exactMatchTranscriptPMF S m kMax t B).bind fun tr =>
    fixedKInverter hm S (estHashLen b tr) B pStar

/-- Combined failure, typicality-completeness, and LHL error budget
`(kMax + 1) * puzzleFailProb + 2 * puzzleCompletenessError + η` entering the self-estimating
distributional-inversion bound. -/
noncomputable abbrev selfEstErrorBudget {P : Type*} [Fintype P]
    (S : PMF (P × Bool)) (m kMax : ℕ) (γ Δ η : ℝ)
    (B : HashPuzzle P m kMax → PMF (BitString m)) : ℝ :=
  (kMax + 1 : ℝ) * puzzleFailProb (hashWeakOWPuzz S m kMax γ Δ) B +
    2 * puzzleCompletenessError (hashWeakOWPuzz S m kMax γ Δ) + η

variable {P : Type*} [Fintype P] {m kMax t b : ℕ}

private theorem estThreshold_bracket_of_hoeffding {S : PMF (P × Bool)} {γ Δ : ℝ}
    (ht : 0 < t) (hγ0 : 0 < γ) (hΔ0 : 0 ≤ Δ)
    (B : HashPuzzle P m kMax → PMF (BitString m))
    (hsmall : (kMax + 1 : ℝ) * puzzleFailProb (hashWeakOWPuzz S m kMax γ Δ) B +
        2 * puzzleCompletenessError (hashWeakOWPuzz S m kMax γ Δ) < 1 / 2)
    (hkMax : (m : ℝ) + Δ + 4 ≤ (kMax : ℝ))
    {tr : Fin (kMax + 1) → Fin t → Bool}
    (hgood : ∀ k : Fin (kMax + 1),
      |(#{r : Fin t | tr k r = true} : ℝ) / (t : ℝ) - exactMatchProb S m kMax B k| < 1 / 8) :
    (m : ℝ) * PMF.conditionalEntropy S - Δ - 3 < ((estThreshold tr).val : ℝ) ∧
      ((estThreshold tr).val : ℝ) < (m : ℝ) * PMF.conditionalEntropy S + Δ + 5 := by
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hδtyp_eq := hashWeakOWPuzz_completeness_eq_not_typical S m kMax γ Δ
  have h2neg3 : (2 : ℝ) ^ (-((3 : ℕ) : ℝ)) = 1 / 8 := by norm_num
  -- Upper bound: pick a low-failure level `kHi ∈ {k1, k1 + 1}` above `m H̄ + Δ + 3` and show
  -- it passes.
  let k1Nat : ℕ := ⌈(m : ℝ) * PMF.conditionalEntropy S + Δ + 3⌉₊
  have hk1_lt : (k1Nat : ℝ) < (m : ℝ) * PMF.conditionalEntropy S + Δ + 4 := by
    have hnn : 0 ≤ (m : ℝ) * PMF.conditionalEntropy S + Δ + 3 :=
      by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (PMF.conditionalEntropy_nonneg S)]
    linarith [Nat.ceil_lt_add_one hnn]
  have hk1_lt_kMax : k1Nat < kMax := by
    have hmH := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) m)
      (PMF.conditionalEntropy_bool_le_one S)
    exact_mod_cast (by linarith : (k1Nat : ℝ) < (kMax : ℝ))
  let k1 : Fin (kMax + 1) := ⟨k1Nat, by omega⟩
  let k2 : Fin (kMax + 1) := ⟨k1Nat + 1, by omega⟩
  let kHi : Fin (kMax + 1) :=
    if hashPuzzleFailAt S m kMax γ Δ B k1 ≤ hashPuzzleFailAt S m kMax γ Δ B k2 then k1 else k2
  have hfail_hi : hashPuzzleFailAt S m kMax γ Δ B kHi ≤
      ((kMax + 1 : ℝ) * puzzleFailProb (hashWeakOWPuzz S m kMax γ Δ) B) / 2 := by
    have hsum2 : hashPuzzleFailAt S m kMax γ Δ B k1 + hashPuzzleFailAt S m kMax γ Δ B k2 ≤
        (kMax + 1 : ℝ) * puzzleFailProb (hashWeakOWPuzz S m kMax γ Δ) B := by
      rw [puzzleFailProb_eq_avg_hashPuzzleFailAt, ← mul_assoc,
        mul_inv_cancel₀ (by positivity : (kMax + 1 : ℝ) ≠ 0), one_mul,
        ← Finset.sum_pair (Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self k1Nat)))]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
    dsimp only [kHi]
    split_ifs <;> linarith
  have hkHi_bd : (k1Nat : ℝ) ≤ (kHi.val : ℝ) ∧
      (kHi.val : ℝ) < (m : ℝ) * PMF.conditionalEntropy S + Δ + 5 := by
    dsimp only [kHi, k1, k2]
    split_ifs <;> exact ⟨by cast_linarith, by cast_linarith [hk1_lt]⟩
  have hkHi_pass : t ≤ 2 * #{r : Fin t | tr kHi r = true} := by
    have hexp_hi : (m : ℝ) * PMF.conditionalEntropy S + Δ - (kHi.val : ℝ) ≤ -((3 : ℕ) : ℝ) := by
      cast_linarith [Nat.le_ceil ((m : ℝ) * PMF.conditionalEntropy S + Δ + 3), hkHi_bd.1]
    have h2pow := (Real.rpow_le_rpow_of_exponent_le one_le_two hexp_hi).trans_eq h2neg3
    have hmatch := exactMatchProb_ge_of_high_k S m kMax (γ := γ) (Δ := Δ) hγ0 B kHi
    have hfreq : (1 / 2 : ℝ) ≤ (#{r : Fin t | tr kHi r = true} : ℝ) / (t : ℝ) := by
      linarith [(abs_lt.mp (hgood kHi)).1]
    exact_mod_cast (by linarith [(le_div_iff₀ htpos).mp hfreq] :
      (t : ℝ) ≤ 2 * (#{r : Fin t | tr kHi r = true} : ℝ))
  let passSet := Finset.univ.filter fun k : Fin (kMax + 1) => t ≤ 2 * #{r : Fin t | tr k r = true}
  have hkHi_mem : kHi ∈ passSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkHi_pass⟩
  have hne : passSet.Nonempty := ⟨kHi, hkHi_mem⟩
  have hth_eq : estThreshold tr = passSet.min' hne := dite_eq_left hne
  have hth_pass : t ≤ 2 * #{r : Fin t | tr (estThreshold tr) r = true} :=
    hth_eq.symm ▸ (Finset.mem_filter.mp (Finset.min'_mem passSet hne)).2
  refine ⟨?_, lt_of_le_of_lt (by exact_mod_cast (hth_eq ▸ Finset.min'_le passSet kHi hkHi_mem))
    hkHi_bd.2⟩
  -- Lower bound: any level `≤ m H̄ - Δ - 3` has `exactMatchProb < 3 / 8` and cannot pass.
  by_contra hle
  have h2pow := (Real.rpow_le_rpow_of_exponent_le one_le_two
    (by cast_linarith [le_of_not_gt hle] :
      ((estThreshold tr).val : ℝ) - ((m : ℝ) * PMF.conditionalEntropy S - Δ) ≤
        -((3 : ℕ) : ℝ))).trans_eq h2neg3
  have hmatch := exactMatchProb_le_of_low_k S m kMax (γ := γ) (Δ := Δ) hγ0 B (estThreshold tr)
  have hpassR : (1 / 2 : ℝ) ≤ (#{r : Fin t | tr (estThreshold tr) r = true} : ℝ) / (t : ℝ) :=
    (le_div_iff₀ htpos).mpr (by cast_linarith [hth_pass])
  have hfail_nn : 0 ≤ (kMax + 1 : ℝ) * puzzleFailProb (hashWeakOWPuzz S m kMax γ Δ) B :=
    mul_nonneg (by positivity) ENNReal.toReal_nonneg
  linarith [(abs_lt.mp (hgood (estThreshold tr))).2]

omit [Fintype P] in
private theorem estHashLen_good_of_bracket [Finite P] {S : PMF (P × Bool)} {Δ η : ℝ} (hη0 : 0 < η)
    (hb : 2 * Δ + 2 * Real.logb 2 η⁻¹ + 4 ≤ (b : ℝ))
    {tr : Fin (kMax + 1) → Fin t → Bool}
    (hlo : (m : ℝ) * PMF.conditionalEntropy S - Δ - 3 < ((estThreshold tr).val : ℝ))
    (hhi : ((estThreshold tr).val : ℝ) < (m : ℝ) * PMF.conditionalEntropy S + Δ + 5) :
    ((m : ℝ) * PMF.conditionalEntropy S + Δ - ((estHashLen b tr).val : ℝ) ≤
        2 * Δ + (b : ℝ) + 3) ∧
      ((estHashLen b tr).val = 0 ∨
        Real.sqrt ((2 : ℝ) ^ (estHashLen b tr).val *
          (2 * (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S - Δ)))) / 2 ≤ η) := by
  have hkHat_ge : ((estThreshold tr).val : ℝ) - (b : ℝ) ≤ ((estHashLen b tr).val : ℝ) := by
    have hle : (estThreshold tr).val ≤ (estHashLen b tr).val + b := by
      change (estThreshold tr).val ≤ (estThreshold tr).val - b + b
      omega
    cast_linarith
  refine ⟨by linarith, ?_⟩
  by_cases hz : (estHashLen b tr).val = 0
  · exact Or.inl hz
  · right
    have hb_lt : b < (estThreshold tr).val := by
      change (estThreshold tr).val - b ≠ 0 at hz
      omega
    have hkHat_eq : ((estHashLen b tr).val : ℝ) = ((estThreshold tr).val : ℝ) - (b : ℝ) := by
      change (((estThreshold tr).val - b : ℕ) : ℝ) = _
      exact Nat.cast_sub hb_lt.le
    have hexp : ((estHashLen b tr).val : ℝ) + 1 - ((m : ℝ) * PMF.conditionalEntropy S - Δ) ≤
        2 - 2 * Real.logb 2 η⁻¹ := by linarith
    have hprod :
        (2 : ℝ) ^ (estHashLen b tr).val *
            (2 * (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S - Δ))) ≤
          (2 : ℝ) ^ 2 * η ^ 2 := by
      calc (2 : ℝ) ^ (estHashLen b tr).val *
              (2 * (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S - Δ)))
          = (2 : ℝ) ^ (((estHashLen b tr).val : ℝ) + 1 -
              ((m : ℝ) * PMF.conditionalEntropy S - Δ)) := by
            rw [← Real.rpow_natCast, mul_comm (2 : ℝ), ← mul_assoc, ← Real.rpow_add two_pos,
              ← Real.rpow_add_one two_pos.ne']
            ring_nf
        _ ≤ (2 : ℝ) ^ (2 - 2 * Real.logb 2 η⁻¹) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two hexp
        _ = (2 : ℝ) ^ 2 * η ^ 2 := by
            rw [Real.rpow_sub two_pos, Real.rpow_two, mul_comm (2 : ℝ), Real.rpow_mul zero_le_two,
              Real.rpow_logb two_pos (by norm_num) (inv_pos.mpr hη0), Real.rpow_two, inv_pow,
              div_inv_eq_mul]
    have hsqrt_le : Real.sqrt ((2 : ℝ) ^ 2 * η ^ 2) ≤ 2 * η :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    linarith [(Real.sqrt_le_sqrt hprod).trans hsqrt_le]

private theorem selfEstInverter_convex_tv (hm : 0 < m) (S : PMF (P × Bool))
    (B : HashPuzzle P m kMax → PMF (BitString m)) :
    distInverterTVError S (selfEstInverter hm S t b B) ≤
      ∑ tr, (exactMatchTranscriptPMF S m kMax t B tr).toReal *
        distInverterTVError S (fixedKInverter hm S (estHashLen b tr) B) := by
  let Tlaw := exactMatchTranscriptPMF S m kMax t B
  rw [distInverterTVError_eq_sum_dist]
  have hper : ∀ p : P,
      dist (PMF.conditionalSnd S p) (selfEstInverter hm S t b B p) ≤
        ∑ tr, (Tlaw tr).toReal *
          dist (PMF.conditionalSnd S p) (fixedKInverter hm S (estHashLen b tr) B p) := by
    intro p
    rw [dist_comm]
    refine (PMF.dist_bind_left_le Tlaw _ _).trans
      (Finset.sum_le_sum fun tr _ => by rw [dist_comm])
  calc ∑ p : P, ((S.map Prod.fst) p).toReal *
          dist (PMF.conditionalSnd S p) (selfEstInverter hm S t b B p)
      ≤ ∑ p : P, ((S.map Prod.fst) p).toReal *
          ∑ tr, (Tlaw tr).toReal *
            dist (PMF.conditionalSnd S p) (fixedKInverter hm S (estHashLen b tr) B p) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hper p) ENNReal.toReal_nonneg
    _ = ∑ tr, (Tlaw tr).toReal *
          distInverterTVError S (fixedKInverter hm S (estHashLen b tr) B) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun tr _ => ?_
        rw [distInverterTVError_eq_sum_dist, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring

private theorem fixedK_tvError_le_of_good_transcript (hm : 0 < m) (ht : 0 < t)
    (S : PMF (P × Bool)) {γ Δ η : ℝ} (hγ0 : 0 < γ) (hη0 : 0 < η)
    (B : HashPuzzle P m kMax → PMF (BitString m))
    (hsmall : (kMax + 1 : ℝ) * puzzleFailProb (hashWeakOWPuzz S m kMax γ Δ) B +
        2 * puzzleCompletenessError (hashWeakOWPuzz S m kMax γ Δ) < 1 / 2)
    (hkMax : (m : ℝ) + Δ + 4 ≤ (kMax : ℝ))
    (hb : 2 * Δ + 2 * Real.logb 2 η⁻¹ + 4 ≤ (b : ℝ))
    {tr : Fin (kMax + 1) → Fin t → Bool}
    (hgood : ∀ k : Fin (kMax + 1),
      |(#{r : Fin t | tr k r = true} : ℝ) / (t : ℝ) - exactMatchProb S m kMax B k| < 1 / 8) :
    distInverterTVError S (fixedKInverter hm S (estHashLen b tr) B) ≤
      2 * selfEstErrorBudget S m kMax γ Δ η B +
        Real.sqrt (selfEstErrorBudget S m kMax γ Δ η B / (m : ℝ)) +
        Real.sqrt ((2 * Δ + (b : ℝ) + 3) * Real.log 2 / (2 * (m : ℝ))) := by
  have hfail_nn : 0 ≤ (kMax + 1 : ℝ) * puzzleFailProb (hashWeakOWPuzz S m kMax γ Δ) B :=
    mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hΔ0 : 0 ≤ Δ := by
    by_contra hlt
    have huniv : {ω : Fin m → P × Bool |
        ¬ IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)} = Set.univ :=
      Set.eq_univ_of_forall fun ω htyp => by
        linarith [htyp.2, abs_nonneg (∑ j : Fin m,
          PMF.surprisal (PMF.conditionalSnd S (ω j).1) (ω j).2 -
            (m : ℝ) * PMF.conditionalEntropy S)]
    have h1 : puzzleCompletenessError (hashWeakOWPuzz S m kMax γ Δ) = 1 := by
      rw [hashWeakOWPuzz_completeness_eq_not_typical, huniv,
        PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe, ENNReal.toReal_one]
    linarith
  -- Bracket `estThreshold` and feed the KL and LHL bounds into `distOWPuzz_to_weakOWPuzz_fixedK`.
  obtain ⟨hlo, hhi⟩ := estThreshold_bracket_of_hoeffding ht hγ0 hΔ0 B hsmall hkMax hgood
  obtain ⟨hkl_gap, hlhl_case⟩ := estHashLen_good_of_bracket hη0 hb hlo hhi
  have hfix := distOWPuzz_to_weakOWPuzz_fixedK hm S (γ := γ) (Δ := Δ) hγ0 (estHashLen b tr) B
  have hfail_le := hashPuzzleFailAt_le_mul_puzzleFailProb S m kMax γ Δ B (estHashLen b tr)
  have hε_le :
      hashPuzzleFailAt S m kMax γ Δ B (estHashLen b tr) +
          hashLhlError S m kMax γ Δ (estHashLen b tr) ≤
        selfEstErrorBudget S m kMax γ Δ η B := by
    have hcomp_nn : 0 ≤ puzzleCompletenessError (hashWeakOWPuzz S m kMax γ Δ) :=
      ENNReal.toReal_nonneg
    rw [hashLhlError]
    rcases hlhl_case with hz | hlhl_le
    · simp only [hz, ↓reduceIte, add_zero]
      linarith
    · split_ifs <;> linarith
  have hsqrt1 := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hε_le (Nat.cast_nonneg m))
  have hsqrt2 := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (max_le (by positivity) hkl_gap) (Real.log_nonneg one_le_two))
    (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ)))
  linarith

/-- Intermediate probability-level step (after [ChungGoldinGray2024] and [ImpagliazzoLuby1989];
unbounded `PMF` maps with no uniform machine-class efficiency certificate yet, tracked in #12301):
running `t` honest exact-match trials per level `k ≤ kMax` yields the advice-free self-estimating
distributional inverter `selfEstInverter hm S t b B` with an explicit TV error bound. -/
theorem distOWPuzz_to_weakOWPuzz_core (hm : 0 < m) (S : PMF (P × Bool)) {γ Δ η : ℝ}
    (hγ0 : 0 < γ) (hη0 : 0 < η)
    (B : HashPuzzle P m kMax → PMF (BitString m))
    (hkMax : (m : ℝ) + Δ + 4 ≤ (kMax : ℝ))
    (hb : 2 * Δ + 2 * Real.logb 2 η⁻¹ + 4 ≤ (b : ℝ)) :
    distInverterTVError S (selfEstInverter hm S t b B) ≤
      2 * (kMax + 1 : ℝ) * Real.exp (-(t : ℝ) / 32) +
      2 * selfEstErrorBudget S m kMax γ Δ η B +
      Real.sqrt (selfEstErrorBudget S m kMax γ Δ η B / (m : ℝ)) +
      Real.sqrt ((2 * Δ + (b : ℝ) + 3) * Real.log 2 / (2 * (m : ℝ))) := by
  have hfail_nn : 0 ≤ (kMax + 1 : ℝ) * puzzleFailProb (hashWeakOWPuzz S m kMax γ Δ) B :=
    mul_nonneg (by positivity) ENNReal.toReal_nonneg
  -- Handle the trivial large-error regime where `2 * selfEstErrorBudget ≥ 1`.
  rcases le_or_gt (1 / 2 : ℝ)
      ((kMax + 1 : ℝ) * puzzleFailProb (hashWeakOWPuzz S m kMax γ Δ) B +
        2 * puzzleCompletenessError (hashWeakOWPuzz S m kMax γ Δ)) with
    hbig | hsmall
  · have htv1 : distInverterTVError S (selfEstInverter hm S t b B) ≤ 1 := PMF.dist_le_one _ _
    have hexp_nn : (0 : ℝ) ≤ 2 * (kMax + 1 : ℝ) * Real.exp (-(t : ℝ) / 32) := by positivity
    linarith [Real.sqrt_nonneg (selfEstErrorBudget S m kMax γ Δ η B / (m : ℝ)),
      Real.sqrt_nonneg ((2 * Δ + (b : ℝ) + 3) * Real.log 2 / (2 * (m : ℝ)))]
  let goodBound : ℝ :=
    2 * selfEstErrorBudget S m kMax γ Δ η B +
      Real.sqrt (selfEstErrorBudget S m kMax γ Δ η B / (m : ℝ)) +
      Real.sqrt ((2 * Δ + (b : ℝ) + 3) * Real.log 2 / (2 * (m : ℝ)))
  have hgb : 0 ≤ goodBound := by
    have : 0 ≤ puzzleCompletenessError (hashWeakOWPuzz S m kMax γ Δ) := ENNReal.toReal_nonneg
    have : 0 ≤ selfEstErrorBudget S m kMax γ Δ η B := by linarith
    positivity
  -- Handle the degenerate `t = 0` boundary directly (`exp 0 = 1` dominates TV ≤ 1).
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have htv1 : distInverterTVError S (selfEstInverter hm S 0 b B) ≤ 1 := PMF.dist_le_one _ _
    simp only [Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
    linarith [Nat.cast_nonneg (α := ℝ) kMax]
  -- Split transcripts into good (Hoeffding within `1 / 8` at every level) vs bad.
  let Tlaw := exactMatchTranscriptPMF S m kMax t B
  let badTr : Set (Fin (kMax + 1) → Fin t → Bool) :=
    {tr | ∃ k : Fin (kMax + 1),
      (1 / 8 : ℝ) ≤ |(#{r : Fin t | tr k r = true} : ℝ) / (t : ℝ) - exactMatchProb S m kMax B k|}
  refine (selfEstInverter_convex_tv hm S B).trans ?_
  calc ∑ tr, (Tlaw tr).toReal * distInverterTVError S (fixedKInverter hm S (estHashLen b tr) B)
      ≤ ∑ tr, (Tlaw tr).toReal * ((if tr ∈ badTr then (1 : ℝ) else 0) + goodBound) := by
        refine Finset.sum_le_sum fun tr _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        by_cases hbad : tr ∈ badTr
        · have htv1 : distInverterTVError S (fixedKInverter hm S (estHashLen b tr) B) ≤ 1 :=
            PMF.dist_le_one _ _
          simp only [hbad, ↓reduceIte]
          linarith
        · simp only [hbad, ↓reduceIte, zero_add]
          exact fixedK_tvError_le_of_good_transcript hm ht S hγ0 hη0 B hsmall hkMax hb
            fun k => lt_of_not_ge fun hge => hbad ⟨k, hge⟩
    _ = (Tlaw.toOuterMeasure badTr).toReal + goodBound := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal, one_mul,
          PMF.toOuterMeasure_toReal_eq_sum_ite]
    _ ≤ 2 * (kMax + 1 : ℝ) * Real.exp (-(t : ℝ) / 32) + goodBound := by
        have hhoeff := PMF.pi_iid_freq_hoeffding_union (m := t) ht
          (fun k => exactMatchTrialPMF S m kMax B k) (fun _ => true) (by norm_num : (0 : ℝ) ≤ 1 / 8)
        refine add_le_add ((le_of_eq_of_le ?_ hhoeff).trans_eq ?_) le_rfl
        · congr 2
          ext tr
          simp only [badTr, Set.mem_ofPred_eq, Finset.sum_boole, exactMatchProb]
        · simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
          congr 2
          ring
    _ = _ := by
        dsimp only [goodBound]
        ring

end SelfEstimation

/-! ### Section 2: Asymptotic `DistOWPuzz ⇒ Weak OWPuzz` and `SamplingOWPuzzCore` Chaining -/

/-- View a `SamplingEnsemble` from `SamplingOWPuzzCore` directly as a `OneBitPuzzleEnsemble` via
`prefixPuzzleSampler`. -/
@[expose] noncomputable def prefixPuzzleEnsemble (E : SamplingEnsemble) : OneBitPuzzleEnsemble where
  Puzz lam := KeyedPrefixPuzzle (E.Key lam) (E.outLen lam)
  fintypePuzz _ := inferInstance
  samp lam := prefixPuzzleSampler (E.family lam) (E.outLen_pos lam)

/-- Repetition count `m(lam) = 64 * (lam + 1)^(4 d + 6)` used by `hashWeakOWPuzzEnsemble`. -/
abbrev hashWeakRepCount (d lam : ℕ) : ℕ :=
  64 * (lam + 1) ^ (4 * d + 6)

/-- Per-level exact-match trial count `t(lam) = 32 * (lam + 1)` used in asymptotic
self-estimation. -/
abbrev selfEstTrials (lam : ℕ) : ℕ :=
  32 * (lam + 1)

/-- Hash-length backoff `b(lam) = 16 * (lam + 1)^(2 d + 5) + 2 * (lam + 1) + 6` used in
asymptotic self-estimation. -/
abbrev selfEstBackoff (d lam : ℕ) : ℕ :=
  16 * (lam + 1) ^ (2 * d + 5) + 2 * (lam + 1) + 6

/-- Asymptotic hashed weak one-way puzzle ensemble built from a 1-bit puzzle ensemble `E` and
target hardness exponent `d`: uses repetition count `m(lam) = hashWeakRepCount d lam`,
`kMax(lam) = 2 * m(lam)`, clipping `γ(lam) = 2^{-(lam + 1)}`, and typical half-width
`Δ(lam) = m(lam) * γ(lam) + (lam + 1)^2 * √(m(lam))`. -/
@[expose] noncomputable def hashWeakOWPuzzEnsemble (E : OneBitPuzzleEnsemble) (d : ℕ) :
    OneWayPuzzleEnsemble where
  Puzz lam := HashPuzzle (E.Puzz lam) (hashWeakRepCount d lam) (2 * hashWeakRepCount d lam)
  Ans lam := BitString (hashWeakRepCount d lam)
  fintypePuzz _ := inferInstance
  fintypeAns _ := inferInstance
  puzzle lam :=
    let m := hashWeakRepCount d lam
    let γ : ℝ := ((2 : ℝ) ^ (lam + 1))⁻¹
    let Δ : ℝ := (m : ℝ) * γ + ((lam + 1 : ℝ) ^ 2) * Real.sqrt (m : ℝ)
    hashWeakOWPuzz (E.samp lam) m (2 * m) γ Δ

private theorem asymp_m_cast (d lam : ℕ) :
    (hashWeakRepCount d lam : ℝ) = 64 * (lam + 1 : ℝ) ^ (4 * d + 6) := by
  dsimp only [hashWeakRepCount]
  push_cast
  ring

private theorem asymp_b_cast (d lam : ℕ) :
    (selfEstBackoff d lam : ℝ) =
      16 * (lam + 1 : ℝ) ^ (2 * d + 5) + 2 * (lam + 1 : ℝ) + 6 := by
  dsimp only [selfEstBackoff]
  push_cast
  ring

private theorem asymp_logb_gamma_inv (lam : ℕ) :
    Real.logb 2 (((2 : ℝ) ^ (lam + 1))⁻¹)⁻¹ = (lam + 1 : ℝ) := by
  rw [inv_inv, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_add, Nat.cast_one]

private theorem hashWeakOWPuzzEnsemble_completeness_exp_le (E : OneBitPuzzleEnsemble) (d lam : ℕ) :
    puzzleCompletenessError ((hashWeakOWPuzzEnsemble E d).puzzle lam) ≤
      (64 * (lam + 1 : ℝ) ^ (4 * d + 6) + 2) * ((2 : ℝ) ^ (lam + 1))⁻¹ := by
  let m : ℕ := hashWeakRepCount d lam
  let γ : ℝ := ((2 : ℝ) ^ (lam + 1))⁻¹
  let Δ : ℝ := (m : ℝ) * γ + ((lam + 1 : ℝ) ^ 2) * Real.sqrt (m : ℝ)
  have hγ1 : γ ≤ 1 / 2 := by
    rw [one_div, inv_le_inv₀ (by positivity) two_pos]
    have hpow2 : (2 : ℕ) ≤ 2 ^ (lam + 1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos lam)
    exact_mod_cast hpow2
  have hΔle : (m : ℝ) * γ ≤ Δ := by
    dsimp only [Δ]
    linarith [mul_nonneg (sq_nonneg (lam + 1 : ℝ)) (Real.sqrt_nonneg (m : ℝ))]
  have hcomp := hashWeakOWPuzz_completeness_le (E.samp lam) (by positivity : 0 < m) (2 * m)
    (by positivity) hγ1 hΔle
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hexp_arg :
      -2 * (Δ - (m : ℝ) * γ) ^ 2 / ((m : ℝ) * (Real.logb 2 γ⁻¹) ^ 2) = -2 * (lam + 1 : ℝ) ^ 2 := by
    have hsub : Δ - (m : ℝ) * γ = ((lam + 1 : ℝ) ^ 2) * Real.sqrt (m : ℝ) := by
      dsimp only [Δ]
      ring
    rw [hsub, asymp_logb_gamma_inv, mul_pow, Real.sq_sqrt hmpos.le]
    have hlne : (lam + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hmpos.ne', hlne]
  have hexp_le : Real.exp (-2 * (lam + 1 : ℝ) ^ 2) ≤ ((2 : ℝ) ^ (lam + 1))⁻¹ :=
    (Real.exp_le_half_pow (lam + 1) (by cast_nlinarith [Nat.succ_pos lam])).trans_eq
      (by rw [one_div, inv_pow])
  change puzzleCompletenessError (hashWeakOWPuzz (E.samp lam) m (2 * m) γ Δ) ≤ _
  rw [hexp_arg, asymp_m_cast d lam] at hcomp
  dsimp only [γ] at hcomp
  linarith

/-- **Negligible completeness error of `hashWeakOWPuzzEnsemble`:** completeness error decays
exponentially and hence satisfies `Cslib.Crypto.Negligible`. -/
theorem hashWeakOWPuzzEnsemble_negligible_completeness (E : OneBitPuzzleEnsemble) (d : ℕ) :
    Cslib.Crypto.Negligible fun lam =>
      Real.toNNReal (puzzleCompletenessError ((hashWeakOWPuzzEnsemble E d).puzzle lam)) := by
  have hle : ∀ lam,
      (Real.toNNReal (puzzleCompletenessError ((hashWeakOWPuzzEnsemble E d).puzzle lam)) : ℝ) ≤
        ((hashWeakRepCount d lam + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ lam)⁻¹ := fun lam => by
    have hnn : 0 ≤ puzzleCompletenessError ((hashWeakOWPuzzEnsemble E d).puzzle lam) :=
      ENNReal.toReal_nonneg
    rw [Real.coe_toNNReal _ hnn]
    refine (hashWeakOWPuzzEnsemble_completeness_exp_le E d lam).trans ?_
    have h2 : ((2 : ℝ) ^ (lam + 1))⁻¹ ≤ ((2 : ℝ) ^ lam)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (Nat.le_succ lam))
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    dsimp only [hashWeakRepCount]
    push_cast
    ring
  negligible using hle

private theorem asymp_kl_and_err_terms_le {d lam : ℕ} (hL : (1025 : ℝ) ≤ (lam + 1 : ℝ))
    {εtot Δ : ℝ} (hε : εtot ≤ 1 / (2 * (lam + 1 : ℝ) ^ (2 * d + 3)))
    (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 1 + 8 * (lam + 1 : ℝ) ^ (2 * d + 5)) :
    2 * εtot + Real.sqrt (εtot / (hashWeakRepCount d lam : ℝ)) +
        Real.sqrt ((2 * Δ + (selfEstBackoff d lam : ℝ) + 3) * Real.log 2 /
          (2 * (hashWeakRepCount d lam : ℝ))) ≤
      3 / (4 * (lam + 1 : ℝ) ^ d) := by
  have hL1_ge : (1 : ℝ) ≤ lam + 1 := by linarith
  have hsqrt_bd : ∀ {num den : ℝ}, 0 < den →
      num * (16 * ((lam + 1 : ℝ) ^ d) ^ 2) ≤ den →
      Real.sqrt (num / den) ≤ 1 / (4 * (lam + 1 : ℝ) ^ d) := fun hden hle => by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, one_pow, mul_pow, div_le_div_iff₀ hden (by positivity), one_mul]
    linarith
  -- Term 1: linear error `2 * εtot ≤ 1 / (4 (lam + 1)^d)`.
  have h1 : 2 * εtot ≤ 1 / (4 * (lam + 1 : ℝ) ^ d) := by
    have hpow : 4 * (lam + 1 : ℝ) ^ d ≤ (lam + 1 : ℝ) ^ (2 * d + 3) := by
      have hge : (lam + 1 : ℝ) ^ (d + 1) ≤ (lam + 1 : ℝ) ^ (2 * d + 3) :=
        pow_le_pow_right₀ hL1_ge (by omega)
      rw [pow_succ] at hge
      nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ lam + 1) d]
    have hmul : 2 * εtot ≤ 1 / (lam + 1 : ℝ) ^ (2 * d + 3) :=
      (mul_le_mul_of_nonneg_left hε zero_le_two).trans_eq (by
        have hne : (lam + 1 : ℝ) ^ (2 * d + 3) ≠ 0 := by positivity
        field_simp [hne])
    exact hmul.trans (one_div_le_one_div_of_le (by positivity) hpow)
  -- Term 2: square-root error `√(εtot / m) ≤ 1 / (4 (lam + 1)^d)`.
  have h2 : Real.sqrt (εtot / (hashWeakRepCount d lam : ℝ)) ≤ 1 / (4 * (lam + 1 : ℝ) ^ d) := by
    refine hsqrt_bd (by positivity) ((mul_le_mul_of_nonneg_right hε (by positivity)).trans ?_)
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity), asymp_m_cast d lam, ← pow_mul]
    have hp : (lam + 1 : ℝ) ^ (d * 2) ≤ (lam + 1 : ℝ) ^ (4 * d + 6) :=
      pow_le_pow_right₀ hL1_ge (by omega)
    nlinarith [one_le_pow₀ hL1_ge (n := 2 * d + 3), one_le_pow₀ hL1_ge (n := 4 * d + 6)]
  -- Term 3: KL slack `√((2 Δ + b + 3) log 2 / (2 m)) ≤ 1 / (4 (lam + 1)^d)`.
  have h3 : Real.sqrt ((2 * Δ + (selfEstBackoff d lam : ℝ) + 3) * Real.log 2 /
      (2 * (hashWeakRepCount d lam : ℝ))) ≤ 1 / (4 * (lam + 1 : ℝ) ^ d) := by
    refine hsqrt_bd (by positivity) ?_
    have hL1 : (lam + 1 : ℝ) ≤ (lam + 1 : ℝ) ^ (2 * d + 5) := by
      simpa only [pow_one] using pow_le_pow_right₀ hL1_ge (by omega : 1 ≤ 2 * d + 5)
    have hge1 : (1 : ℝ) ≤ (lam + 1 : ℝ) ^ (2 * d + 5) := one_le_pow₀ hL1_ge
    have hnum : (2 * Δ + (selfEstBackoff d lam : ℝ) + 3) * Real.log 2 ≤
        35 * (lam + 1 : ℝ) ^ (2 * d + 5) :=
      (mul_le_of_le_one_right (by positivity) Real.log_two_lt_one.le).trans
        (by
          rw [asymp_b_cast d lam]
          linarith)
    have hpow : (lam + 1 : ℝ) ^ (2 * d + 5) * ((lam + 1 : ℝ) ^ d) ^ 2 * (lam + 1 : ℝ) =
        (lam + 1 : ℝ) ^ (4 * d + 6) := by
      rw [← pow_mul, ← pow_add, ← pow_succ]
      congr 1
      omega
    calc (2 * Δ + (selfEstBackoff d lam : ℝ) + 3) * Real.log 2 * (16 * ((lam + 1 : ℝ) ^ d) ^ 2)
        ≤ (35 * 16) * ((lam + 1 : ℝ) ^ (2 * d + 5) * ((lam + 1 : ℝ) ^ d) ^ 2) := by
          linarith [mul_le_mul_of_nonneg_right hnum
            (by positivity : 0 ≤ 16 * ((lam + 1 : ℝ) ^ d) ^ 2)]
      _ ≤ (128 * (lam + 1 : ℝ)) * ((lam + 1 : ℝ) ^ (2 * d + 5) * ((lam + 1 : ℝ) ^ d) ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 2 * (hashWeakRepCount d lam : ℝ) := by
          rw [asymp_m_cast d lam, ← hpow]
          ring
  have hsum3 :
      1 / (4 * (lam + 1 : ℝ) ^ d) + 1 / (4 * (lam + 1 : ℝ) ^ d) + 1 / (4 * (lam + 1 : ℝ) ^ d) =
        3 / (4 * (lam + 1 : ℝ) ^ d) := by
    ring
  linarith

private theorem asymp_reduction_eventually_bounds (d : ℕ) :
    ∀ᶠ lam : ℕ in Filter.atTop,
      1024 ≤ lam ∧
      2 * ((2 * hashWeakRepCount d lam : ℕ) + 1 : ℝ) *
          Real.exp (-(selfEstTrials lam : ℝ) / 32) ≤
        1 / (4 * (lam + 1 : ℝ) ^ d) ∧
      (hashWeakRepCount d lam : ℝ) * ((2 : ℝ) ^ (lam + 1))⁻¹ ≤ 1 ∧
      ((2 : ℝ) ^ (lam + 1))⁻¹ ≤ 1 / (8 * (lam + 1 : ℝ) ^ (2 * d + 3)) := by
  have hneg_exp : Cslib.Crypto.Negligible fun lam =>
      Real.toNNReal (2 * ((2 * hashWeakRepCount d lam : ℕ) + 1 : ℝ) *
        Real.exp (-(selfEstTrials lam : ℝ) / 32)) := by
    have hle : ∀ lam,
        (Real.toNNReal (2 * ((2 * hashWeakRepCount d lam : ℕ) + 1 : ℝ) *
          Real.exp (-(selfEstTrials lam : ℝ) / 32)) : ℝ) ≤
          ((2 * (2 * hashWeakRepCount d lam + 1) : ℕ) : ℝ) * ((2 : ℝ) ^ lam)⁻¹ := fun lam => by
      rw [Real.coe_toNNReal _ (by positivity)]
      have hexp : Real.exp (-(selfEstTrials lam : ℝ) / 32) ≤ ((2 : ℝ) ^ lam)⁻¹ := by
        refine (Real.exp_le_half_pow lam ?_).trans_eq (by rw [one_div, inv_pow])
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by norm_num)]
        exact_mod_cast (by omega : lam * 32 ≤ 32 * (lam + 1))
      refine (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq ?_
      push_cast
      ring
    negligible using hle
  have hneg_mγ : Cslib.Crypto.Negligible fun lam =>
      (hashWeakRepCount d lam : ℝ≥0) * ((2 : ℝ≥0) ^ (lam + 1))⁻¹ := by
    negligible
  have hneg_γ : Cslib.Crypto.Negligible fun lam => ((2 : ℝ≥0) ^ (lam + 1))⁻¹ := by
    negligible
  filter_upwards [Filter.eventually_ge_atTop 1024,
    hneg_exp.eventually_le_inv_polynomial (p := fun lam => 4 * (lam + 1) ^ d)
      (by fun_prop) (fun _ => by positivity),
    hneg_mγ.eventually_le_inv_polynomial (p := fun _ => 1) (by fun_prop) (fun _ => zero_lt_one),
    hneg_γ.eventually_le_inv_polynomial (p := fun lam => 8 * (lam + 1) ^ (2 * d + 3))
      (by fun_prop) (fun _ => by positivity)]
    with lam h1024 hexp hmγ hγ
  refine ⟨h1024, (Real.le_coe_toNNReal _).trans ?_, ?_, ?_⟩
  · simpa using hexp
  · simpa using hmγ
  · simpa using hγ

private theorem asymp_scaled_fail_le {d lam : ℕ} (hL : (1025 : ℝ) ≤ (lam + 1 : ℝ))
    {fail : ℝ} (hfail0 : 0 ≤ fail) (hfail : fail ≤ 1 / ((lam + 1 : ℝ) ^ (6 * d + 11))) :
    ((2 * hashWeakRepCount d lam : ℕ) + 1 : ℝ) * fail ≤
      1 / (8 * (lam + 1 : ℝ) ^ (2 * d + 3)) := by
  have hL1_ge : (1 : ℝ) ≤ lam + 1 := by linarith
  have hk_le : ((2 * hashWeakRepCount d lam : ℕ) + 1 : ℝ) ≤
      129 * (lam + 1 : ℝ) ^ (4 * d + 6) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, asymp_m_cast d lam]
    linarith [one_le_pow₀ hL1_ge (n := 4 * d + 6)]
  have hexp : 6 * d + 11 = (4 * d + 6) + (2 * d + 3) + 2 := by omega
  have hsq : (129 * 8 : ℝ) ≤ (lam + 1 : ℝ) ^ 2 := by nlinarith
  refine (mul_le_mul hk_le hfail hfail0 (by positivity)).trans ?_
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, hexp,
    pow_add (lam + 1 : ℝ) ((4 * d + 6) + (2 * d + 3)) 2,
    pow_add (lam + 1 : ℝ) (4 * d + 6) (2 * d + 3)]
  nlinarith [mul_le_mul_of_nonneg_right hsq
    (by positivity : 0 ≤ (lam + 1 : ℝ) ^ (4 * d + 6) * (lam + 1 : ℝ) ^ (2 * d + 3))]

private theorem selfEst_reduction_tv_le_inv_pow (E : OneBitPuzzleEnsemble) (d : ℕ) :
    ∃ N₀ : ℕ, ∀ (lam : ℕ)
      (B : HashPuzzle (E.Puzz lam) (hashWeakRepCount d lam) (2 * hashWeakRepCount d lam) →
        PMF (BitString (hashWeakRepCount d lam))),
      N₀ ≤ lam →
      puzzleFailProb ((hashWeakOWPuzzEnsemble E d).puzzle lam) B ≤
        1 / ((lam + 1 : ℝ) ^ (6 * d + 11)) →
      distInverterTVError (E.samp lam)
        (selfEstInverter (by positivity : 0 < hashWeakRepCount d lam) (E.samp lam)
          (selfEstTrials lam) (selfEstBackoff d lam) B) ≤
        1 / ((lam + 1 : ℝ) ^ d) := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((asymp_reduction_eventually_bounds d).and
      ((hashWeakOWPuzzEnsemble_negligible_completeness E d).eventually_le_inv_polynomial
        (p := fun lam => 8 * (lam + 1) ^ (2 * d + 3)) (by fun_prop) (fun _ => by positivity)))
  refine ⟨N₀, fun lam B hlam hfail => ?_⟩
  obtain ⟨⟨h1024, hexp_bd, hmγ1, hγ_bd⟩, hcomp_bd_raw⟩ := hN₀ lam hlam
  let m := hashWeakRepCount d lam
  let γ : ℝ := ((2 : ℝ) ^ (lam + 1))⁻¹
  let Δ : ℝ := (m : ℝ) * γ + ((lam + 1 : ℝ) ^ 2) * Real.sqrt (m : ℝ)
  have hL : (1025 : ℝ) ≤ (lam + 1 : ℝ) := by exact_mod_cast (by omega : 1025 ≤ lam + 1)
  have hL1_ge : (1 : ℝ) ≤ lam + 1 := by linarith
  -- Bound `Δ` and verify the side conditions for `distOWPuzz_to_weakOWPuzz_core`.
  have hΔ_le : Δ ≤ 1 + 8 * (lam + 1 : ℝ) ^ (2 * d + 5) := by
    have hsqrtm : Real.sqrt (m : ℝ) = 8 * (lam + 1 : ℝ) ^ (2 * d + 3) := by
      have hexp : 4 * d + 6 = (2 * d + 3) * 2 := by omega
      have h64 : (64 : ℝ) = 8 ^ 2 := by norm_num
      rw [asymp_m_cast d lam, Real.sqrt_mul (by norm_num), h64, Real.sqrt_sq (by norm_num),
        hexp, pow_mul, Real.sqrt_sq (by positivity)]
    have hexp2 : 2 + (2 * d + 3) = 2 * d + 5 := by omega
    dsimp only [Δ]
    rw [hsqrtm, mul_left_comm, ← pow_add, hexp2]
    linarith
  have hkMax : (m : ℝ) + Δ + 4 ≤ ((2 * m : ℕ) : ℝ) := by
    rw [Nat.cast_mul 2 m, Nat.cast_ofNat, asymp_m_cast d lam]
    linarith [pow_le_pow_right₀ hL1_ge (by omega : 2 * d + 5 ≤ 4 * d + 6),
      one_le_pow₀ hL1_ge (n := 4 * d + 6)]
  have hb_ge : 2 * Δ + 2 * Real.logb 2 γ⁻¹ + 4 ≤ (selfEstBackoff d lam : ℝ) := by
    rw [asymp_logb_gamma_inv, asymp_b_cast d lam]
    linarith
  -- Assemble the combined error budget `selfEstErrorBudget ≤ 1 / (2 (lam + 1)^(2 d + 3))`.
  have hε_small := asymp_scaled_fail_le hL (d := d) (lam := lam)
    (fail := puzzleFailProb (hashWeakOWPuzz (E.samp lam) m (2 * m) γ Δ) B)
    ENNReal.toReal_nonneg hfail
  have hδtyp_small : puzzleCompletenessError (hashWeakOWPuzz (E.samp lam) m (2 * m) γ Δ) ≤
      1 / (8 * (lam + 1 : ℝ) ^ (2 * d + 3)) := by
    change puzzleCompletenessError ((hashWeakOWPuzzEnsemble E d).puzzle lam) ≤ _
    exact (Real.le_coe_toNNReal _).trans (by simpa using hcomp_bd_raw)
  have hεtot_le :
      selfEstErrorBudget (E.samp lam) m (2 * m) γ Δ γ B ≤
        1 / (2 * (lam + 1 : ℝ) ^ (2 * d + 3)) := by
    have h4 : 1 / (8 * (lam + 1 : ℝ) ^ (2 * d + 3)) * 4 =
        1 / (2 * (lam + 1 : ℝ) ^ (2 * d + 3)) := by
      field_simp
      ring
    dsimp only [selfEstErrorBudget]
    linarith
  -- Apply the non-asymptotic self-estimating reduction and combine the four error terms.
  have hcore := distOWPuzz_to_weakOWPuzz_core (by positivity : 0 < m) (E.samp lam)
    (t := selfEstTrials lam) (γ := γ) (Δ := Δ) (η := γ) (b := selfEstBackoff d lam)
    (by positivity) (by positivity) B hkMax hb_ge
  have hkl_bd := asymp_kl_and_err_terms_le (d := d) hL hεtot_le (by positivity) hΔ_le
  have h4' : 1 / (4 * (lam + 1 : ℝ) ^ d) + 3 / (4 * (lam + 1 : ℝ) ^ d) =
      1 / ((lam + 1 : ℝ) ^ d) := by
    field_simp
    ring
  exact hcore.trans (by linarith)

/-- Intermediate probability-level step (not the cited `QPT` theorem of [ChungGoldinGray2024]
§10.2 Theorem 33; no `BQP`/`QPT` machine-class wrapper yet, tracked in #12301; inspired by
[ImpagliazzoLuby1989]): given any 1-bit puzzle ensemble `E`
and hardness exponent `d`, `hashWeakOWPuzzEnsemble E d` has negligible completeness error, explicit
security exponent `6 * d + 11`, and explicit polynomial schedules `selfEstTrials` and
`selfEstBackoff` (independent of the unbounded `PMF` breaker `B`) such that if `selfEstInverter`
fails to invert `E` below `(lam + 1)^{-d}` eventually, then `B` satisfies
`IsWeakOWPuzzAgainst (hashWeakOWPuzzEnsemble E d) (6 * d + 11) B`. -/
theorem isWeakOWPuzz_of_selfEstInverter_fail (E : OneBitPuzzleEnsemble) (d : ℕ) :
    (Cslib.Crypto.Negligible fun lam =>
      Real.toNNReal (puzzleCompletenessError ((hashWeakOWPuzzEnsemble E d).puzzle lam))) ∧
    ∀ (B : ∀ lam, (hashWeakOWPuzzEnsemble E d).Puzz lam →
        PMF ((hashWeakOWPuzzEnsemble E d).Ans lam)),
      (∃ N : ℕ, ∀ lam, N ≤ lam →
        1 / ((lam + 1 : ℝ) ^ d) <
          distInverterTVError (E.samp lam)
            (selfEstInverter (by positivity : 0 < hashWeakRepCount d lam)
              (E.samp lam) (selfEstTrials lam) (selfEstBackoff d lam) (B lam))) →
      IsWeakOWPuzzAgainst (hashWeakOWPuzzEnsemble E d) (6 * d + 11) B := by
  refine ⟨hashWeakOWPuzzEnsemble_negligible_completeness E d, ?_⟩
  obtain ⟨N₀, hN₀⟩ := selfEst_reduction_tv_le_inv_pow E d
  refine fun B ⟨N, hhard⟩ => ⟨max N N₀, fun lam hlam => lt_of_not_ge fun hle => ?_⟩
  exact not_le_of_gt (hhard lam ((le_max_left _ _).trans hlam))
    (hN₀ lam (B lam) ((le_max_right _ _).trans hlam) hle)

/-- Intermediate probability-level chaining step (no `BQP`/`QPT` machine-class wrapper yet,
tracked in #12301): composes `SamplingOWPuzzCore.isPrefixDistOWPuzz_of_zeroProbApproximator_fail`
with `isWeakOWPuzz_of_selfEstInverter_fail` to obtain
`hashWeakOWPuzzEnsemble (prefixPuzzleEnsemble E) (3 * d_n + 1)` with negligible completeness error,
explicit schedules `selfEstTrials`, `selfEstBackoff`, caller-supplied `m_tel` dominating
`telescopingSampleCount` (for instance `telescopingPolySchedule C d_n` via
`telescopingSampleCount_le_polySchedule`), and explicit security exponent `6 * (3 * d_n + 1) + 11`
(all fixed before the unbounded `PMF` breaker `B`) such that any breaker `B` whose composed
`D_θ(0^n)` approximator fails eventually satisfies
`IsWeakOWPuzzAgainst (hashWeakOWPuzzEnsemble (prefixPuzzleEnsemble E) (3 * d_n + 1))
(6 * (3 * d_n + 1) + 11) B`. -/
theorem isWeakOWPuzz_of_zeroProbApproximator_fail
    (E : SamplingEnsemble)
    (Hide : ∀ lam, E.Key lam → BitString (E.outLen lam) → E.Key lam)
    (δ_hide : ℕ → ℝ) {d_n N_hide : ℕ} {α c ε : ℝ}
    (hout : ∀ lam, E.outLen lam ≤ (lam + 1) ^ d_n)
    (hα : 0 < α) (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hac : ∀ lam, AntiConcentrates (E.family lam) α c)
    (hhide : ∀ lam, HasHiding (E.family lam) (Hide lam) (δ_hide lam))
    (hδ_hide : ∀ lam, N_hide ≤ lam → δ_hide lam ≤ c / 18)
    (m_tel : ℕ → ℕ)
    (hm_tel : ∀ lam,
      telescopingSampleCount (E.outLen lam) ε (min (1 / 2) (α * c / 54)) ≤ m_tel lam) :
    (Cslib.Crypto.Negligible fun lam =>
      Real.toNNReal
        (puzzleCompletenessError
          ((hashWeakOWPuzzEnsemble (prefixPuzzleEnsemble E) (3 * d_n + 1)).puzzle lam))) ∧
    ∀ (B : ∀ lam, (hashWeakOWPuzzEnsemble (prefixPuzzleEnsemble E) (3 * d_n + 1)).Puzz lam →
        PMF ((hashWeakOWPuzzEnsemble (prefixPuzzleEnsemble E) (3 * d_n + 1)).Ans lam)),
      (∃ N : ℕ, ∀ lam, N ≤ lam →
        ¬ ApproximatesZeroProbAt (E.family lam)
            (zeroProbApproximator (Hide lam)
              (selfEstInverter (by positivity : 0 < hashWeakRepCount (3 * d_n + 1) lam)
                (prefixPuzzleSampler (E.family lam) (E.outLen_pos lam))
                (selfEstTrials lam) (selfEstBackoff (3 * d_n + 1) lam) (B lam))
              (m_tel lam))
            ε (1 / 3) (2 * c / 3)) →
      IsWeakOWPuzzAgainst (hashWeakOWPuzzEnsemble (prefixPuzzleEnsemble E) (3 * d_n + 1))
        (6 * (3 * d_n + 1) + 11) B := by
  have hdist := isPrefixDistOWPuzz_of_zeroProbApproximator_fail E Hide δ_hide
    hout hα hc hε0 hε1 hac hhide hδ_hide m_tel hm_tel
  obtain ⟨hcomp, hweak⟩ :=
    isWeakOWPuzz_of_selfEstInverter_fail (prefixPuzzleEnsemble E) (3 * d_n + 1)
  exact ⟨hcomp, fun B hhard => hweak B (hdist _ hhard)⟩

end

end Cslib.Crypto.Quantum.Microcrypt
