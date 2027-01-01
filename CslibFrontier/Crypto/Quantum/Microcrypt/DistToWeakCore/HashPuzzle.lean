/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.BitString.LinearHash
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.Product

import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.EntropyConcentration
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.ConditionalBool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.ProductConditioning.SideInformation

/-!
# Hashed Weak One-Way Puzzle and Exact-Match Phase Transition

This module defines the probability-level distributional and weak one-way puzzle interfaces,
rare-bit-clipped typical answer sets, the 2-universal linear hash weak one-way puzzle
(`Cslib.Crypto.Quantum.Microcrypt.hashWeakOWPuzz`), its completeness and level-averaging bounds,
and the exact-match phase transition used for advice-free hash-length self-estimation.

Given a 1-bit puzzle sampler `S : PMF (P × Bool)`, taking `m` i.i.d. draws `(p⃗, a⃗) ~ S^m` and
revealing a `k`-bit 2-universal linear hash `h_k(a⃗)` at uniform `k ∈ {0, …, kMax}` yields a weak
one-way puzzle whose unbounded verifier checks hash consistency and conditional-surprisal
typicality (`Cslib.Crypto.Quantum.Microcrypt.IsTypicalAnswer`).

## Main definitions

* `Cslib.Crypto.Quantum.Microcrypt.distInverterTVError`,
  `Cslib.Crypto.Quantum.Microcrypt.OneWayPuzzle`,
  `Cslib.Crypto.Quantum.Microcrypt.puzzleCompletenessError`,
  `Cslib.Crypto.Quantum.Microcrypt.puzzleFailProb`: distributional and weak one-way puzzle
  interfaces and error metrics.
* `Cslib.Crypto.Quantum.Microcrypt.OneBitPuzzleEnsemble`,
  `Cslib.Crypto.Quantum.Microcrypt.OneWayPuzzleEnsemble`,
  `Cslib.Crypto.Quantum.Microcrypt.IsWeakOWPuzzAgainst`: asymptotic ensemble interfaces.
* `Cslib.Crypto.Quantum.Microcrypt.condProd`,
  `Cslib.Crypto.Quantum.Microcrypt.IsTypicalAnswer`: product conditional answer distribution and
  clipped typical answer predicate.
* `Cslib.Crypto.Quantum.Microcrypt.HashPuzzle`,
  `Cslib.Crypto.Quantum.Microcrypt.prefixLinearHash`,
  `Cslib.Crypto.Quantum.Microcrypt.hashPuzzleSampler`,
  `Cslib.Crypto.Quantum.Microcrypt.hashPuzzleVer`,
  `Cslib.Crypto.Quantum.Microcrypt.hashWeakOWPuzz`,
  `Cslib.Crypto.Quantum.Microcrypt.hashPuzzleFailAt`,
  `Cslib.Crypto.Quantum.Microcrypt.exactMatchTrialPMF`,
  `Cslib.Crypto.Quantum.Microcrypt.exactMatchProb`: 2-universal linear hash weak one-way puzzle
  construction and exact-match trial interface.

## Main results

* `Cslib.Crypto.Quantum.Microcrypt.distInverterTVError_eq_sum_dist`: expectation formula for
  distributional inverter TV error over the puzzle marginal.
* `Cslib.Crypto.Quantum.Microcrypt.typical_condProd_bounds`: two-sided conditional probability
  bounds `2^{-(m H̄ + Δ)} ≤ P(a⃗ | p⃗) ≤ 2^{-(m H̄ - Δ)}` on typical answers.
* `Cslib.Crypto.Quantum.Microcrypt.hashWeakOWPuzz_completeness_le`: completeness error bound via
  rare-bit clipping and Hoeffding concentration.
* `Cslib.Crypto.Quantum.Microcrypt.hashPuzzleFailAt_le_mul_puzzleFailProb`: level-wise failure
  bound from the uniform-`k` average.
* `Cslib.Crypto.Quantum.Microcrypt.exactMatchProb_le_of_low_k`,
  `Cslib.Crypto.Quantum.Microcrypt.exactMatchProb_ge_of_high_k`: low-`k` upper bound and high-`k`
  isolation lower bound on the exact-match probability across hash lengths `k`.

## Implementation notes

* Rare bits (`P(b | p) < γ`) have unbounded conditional surprisal, so concentration is proved by
  first clipping single-bit surprisal to `[0, log₂ (1 / γ)]` (losing at most `γ` bits of expected
  entropy for `0 < γ ≤ 1 / 2`) and combining Hoeffding's inequality with a union bound over the
  rare-bit events.
* `condProd` and `exactMatchProb` are defined as `noncomputable abbrev`s so downstream reduction
  modules (`FixedK`, `SelfEst`) see directly through them to `PMF.pi` and `exactMatchTrialPMF`
  without wrapper-unfolding boilerplate.

## References

* [K.-M. Chung, E. Goldin, M. Gray, *On Central Primitives for Quantum Cryptography with
  Classical Communication*][ChungGoldinGray2024], Section 4.1 (Definition 1) and Section 10.2
  (Definition 17, Theorem 33, `arXiv:2402.17715v2`).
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

/-! ### Section 1: Distributional and Weak One-Way Puzzle Interfaces -/

/-- Expected conditional total variation (statistical) error of a distributional inverter
`A : P → PMF Ans` against a puzzle sampler `S : PMF (P × Ans)`. -/
@[expose] noncomputable def distInverterTVError {P Ans : Type*} [Fintype P] [Fintype Ans]
    (S : PMF (P × Ans)) (A : P → PMF Ans) : ℝ :=
  dist S ((S.map Prod.fst).bind fun p => (A p).map (p, ·))

/-- A one-way puzzle over finite puzzle and answer spaces, consisting of a joint sampler `samp`
and an unbounded verification predicate `ver`. -/
structure OneWayPuzzle (Puzz Ans : Type*) where
  /-- Joint puzzle-answer sampler `(puzz, ans) ~ samp`. -/
  samp : PMF (Puzz × Ans)
  /-- Unbounded verification predicate accepting valid `(puzz, ans)` pairs. -/
  ver : Puzz → Ans → Prop

/-- Completeness error `Pr_{(puzz, ans) ~ O.samp}[¬ O.ver puzz ans]` of a one-way puzzle. -/
@[expose] noncomputable def puzzleCompletenessError {Puzz Ans : Type*}
    (O : OneWayPuzzle Puzz Ans) : ℝ :=
  (O.samp.toOuterMeasure {pa | ¬ O.ver pa.1 pa.2}).toReal

/-- Failure probability `Pr_{puzz, ans' ~ B puzz}[¬ O.ver puzz ans']` of a puzzle breaker `B`. -/
@[expose] noncomputable def puzzleFailProb {Puzz Ans : Type*}
    (O : OneWayPuzzle Puzz Ans) (B : Puzz → PMF Ans) : ℝ :=
  (((O.samp.map Prod.fst).bind fun z => (B z).map (z, ·)).toOuterMeasure
    {pa | ¬ O.ver pa.1 pa.2}).toReal

/-- An indexed asymptotic family of 1-bit distributional puzzle samplers. -/
structure OneBitPuzzleEnsemble where
  /-- Puzzle space at security parameter `lam`. -/
  Puzz : ℕ → Type
  /-- Finiteness of the puzzle space at each `lam`. -/
  fintypePuzz : ∀ lam, Fintype (Puzz lam)
  /-- 1-bit puzzle sampler at security parameter `lam`. -/
  samp : ∀ lam, PMF (Puzz lam × Bool)

attribute [instance] OneBitPuzzleEnsemble.fintypePuzz

/-- An indexed asymptotic family of one-way puzzles. -/
structure OneWayPuzzleEnsemble where
  /-- Puzzle space at security parameter `lam`. -/
  Puzz : ℕ → Type
  /-- Answer space at security parameter `lam`. -/
  Ans : ℕ → Type
  /-- Finiteness of the puzzle space at each `lam`. -/
  fintypePuzz : ∀ lam, Fintype (Puzz lam)
  /-- Finiteness of the answer space at each `lam`. -/
  fintypeAns : ∀ lam, Fintype (Ans lam)
  /-- One-way puzzle at security parameter `lam`. -/
  puzzle : ∀ lam, OneWayPuzzle (Puzz lam) (Ans lam)

attribute [instance] OneWayPuzzleEnsemble.fintypePuzz OneWayPuzzleEnsemble.fintypeAns

/-- Weak one-way puzzle security of `W` at inverse-polynomial exponent `d` against a breaker
family `B`: failure probability exceeds `(lam + 1)^{-d}` for all sufficiently large `lam`.
Class-level weak OWPuzz security over an adversary class `C` quantifies `d` before `B`:
`∃ d, ∀ B ∈ C, IsWeakOWPuzzAgainst W d B`. Completeness (`Negligible` completeness error) is
stated separately via `puzzleCompletenessError`. -/
@[expose] def IsWeakOWPuzzAgainst (W : OneWayPuzzleEnsemble) (d : ℕ)
    (B : ∀ lam, W.Puzz lam → PMF (W.Ans lam)) : Prop :=
  ∃ N : ℕ, ∀ lam, N ≤ lam →
    1 / ((lam + 1 : ℝ) ^ d) < puzzleFailProb (W.puzzle lam) (B lam)

/-- Exact expectation formula for `distInverterTVError` over the puzzle marginal. -/
theorem distInverterTVError_eq_sum_dist {P Ans : Type*} [Fintype P] [Fintype Ans]
    (S : PMF (P × Ans)) (A : P → PMF Ans) :
    distInverterTVError S A =
      ∑ p : P, ((S.map Prod.fst) p).toReal * dist (PMF.conditionalSnd S p) (A p) := by
  have h := PMF.dist_map_pair_bind_eq S id A
  have hid : (fun z : P × Ans => (z.1, z.2)) = id := rfl
  simpa only [distInverterTVError, id_eq, hid, PMF.map_id] using h

/-! ### Section 2: Rare-Bit Clipping, Surprisal Concentration, and Typical Sets -/

/-- Clipped conditional surprisal `min (-log₂ P(b | p)) (log₂ (1 / γ))`. -/
private noncomputable def clippedSurprisal {P : Type*} (S : PMF (P × Bool))
    (γ : ℝ) (p : P) (b : Bool) : ℝ :=
  min (PMF.surprisal (PMF.conditionalSnd S p) b) (Real.logb 2 γ⁻¹)

/-- Product conditional answer distribution `P(a⃗ | p⃗) = ∏ j, P(a_j | p_j)`. -/
noncomputable abbrev condProd {P : Type*} {m : ℕ} (S : PMF (P × Bool)) (ps : Fin m → P) :
    PMF (BitString m) :=
  PMF.pi fun j : Fin m => PMF.conditionalSnd S (ps j)

private theorem mul_logb_inv_le_one {u : ℝ} (hu0 : 0 < u) :
    u * Real.logb 2 u⁻¹ ≤ 1 := by
  have hlog : Real.log (2 * u)⁻¹ ≤ (2 * u)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hsplit : Real.log (2 * u)⁻¹ = Real.log u⁻¹ - Real.log 2 := by
    rw [mul_inv, Real.log_mul (by positivity) (by positivity), Real.log_inv]
    ring
  have h1 : Real.log u⁻¹ ≤ (2 * u)⁻¹ - 1 + Real.log 2 := by linarith
  have hmul : u * Real.log u⁻¹ ≤ 1 / 2 + u * (Real.log 2 - 1) := by
    calc u * Real.log u⁻¹
        ≤ u * ((2 * u)⁻¹ - 1 + Real.log 2) := mul_le_mul_of_nonneg_left h1 hu0.le
      _ = 1 / 2 + u * (Real.log 2 - 1) := by
        field_simp [hu0.ne']
        ring
  have hle_half : u * Real.log u⁻¹ ≤ 1 / 2 := by nlinarith [Real.log_two_lt_one]
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h
    linarith
  rw [Real.logb, ← mul_div_assoc]
  exact (div_le_one (by linarith)).mpr (hle_half.trans hlog2_ge)

private theorem bool_clipped_surprisal_term_le (p : PMF Bool) {γ : ℝ} (hγ0 : 0 < γ) (b : Bool) :
    (p b).toReal * (PMF.surprisal p b - min (PMF.surprisal p b) (Real.logb 2 γ⁻¹)) ≤
      if (p b).toReal < γ then γ else 0 := by
  by_cases hlt : (p b).toReal < γ
  · simp only [hlt, ↓reduceIte]
    rcases (ENNReal.toReal_nonneg (a := p b)).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
      exact hγ0.le
    · have hle_min : min (PMF.surprisal p b) (Real.logb 2 γ⁻¹) = Real.logb 2 γ⁻¹ := by
        refine min_eq_right ?_
        rw [PMF.surprisal, ← Real.logb_inv]
        exact Real.logb_le_logb_of_le one_lt_two (inv_pos.mpr hγ0)
          ((inv_le_inv₀ hγ0 hpos).mpr hlt.le)
      rw [hle_min, PMF.surprisal, ← Real.logb_inv, ← Real.logb_div (inv_ne_zero hpos.ne')
        (inv_ne_zero hγ0.ne'), inv_div_inv]
      have hbd := mul_le_mul_of_nonneg_left (mul_logb_inv_le_one (div_pos hpos hγ0)) hγ0.le
      have hinv : ((p b).toReal / γ)⁻¹ = γ / (p b).toReal := inv_div _ _
      have hmul : γ * ((p b).toReal / γ * Real.logb 2 (γ / (p b).toReal)) =
          (p b).toReal * Real.logb 2 (γ / (p b).toReal) := by
        field_simp [hγ0.ne']
      rw [hinv, hmul, mul_one] at hbd
      exact hbd
  · simp only [hlt, ↓reduceIte]
    have hge : γ ≤ (p b).toReal := le_of_not_gt hlt
    have hpos : 0 < (p b).toReal := lt_of_lt_of_le hγ0 hge
    have hsurp : PMF.surprisal p b ≤ Real.logb 2 γ⁻¹ := by
      rw [PMF.surprisal, ← Real.logb_inv]
      exact Real.logb_le_logb_of_le one_lt_two (inv_pos.mpr hpos)
        ((inv_le_inv₀ hpos hγ0).mpr hge)
    rw [min_eq_left hsurp, sub_self, mul_zero]

private theorem bool_clipped_surprisal_gap_le (p : PMF Bool) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1 / 2) :
    (∑ b : Bool, (p b).toReal * (PMF.surprisal p b - min (PMF.surprisal p b) (Real.logb 2 γ⁻¹))) ≤
      γ := by
  refine (Finset.sum_le_sum fun b _ => bool_clipped_surprisal_term_le p hγ0 b).trans ?_
  rw [Fintype.sum_bool]
  have hsum : (p true).toReal + (p false).toReal = 1 := PMF.toReal_true_add_toReal_false p
  split_ifs <;> linarith

private theorem logb_inv_pos_of_le_half {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) :
    0 < Real.logb 2 γ⁻¹ := by
  refine Real.logb_pos one_lt_two ?_
  rw [one_lt_inv₀ hγ0]
  linarith

private theorem clippedSurprisal_mem_Icc {P : Type*} (S : PMF (P × Bool))
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) (p : P) (b : Bool) :
    clippedSurprisal S γ p b ∈ Set.Icc 0 (Real.logb 2 γ⁻¹) :=
  ⟨le_min (PMF.surprisal_nonneg _ _) (logb_inv_pos_of_le_half hγ0 hγ1).le, min_le_right _ _⟩

section TypicalSets

variable {P : Type*} [Fintype P]

/-- Expected clipped conditional surprisal under `(p, b) ~ S`. -/
private noncomputable def clippedCondEntropy (S : PMF (P × Bool)) (γ : ℝ) : ℝ :=
  ∑ pa : P × Bool, (S pa).toReal * clippedSurprisal S γ pa.1 pa.2

/-- Clipped typical answer set `T_{p⃗}`: every coordinate bit has conditional probability `≥ γ`, and
total conditional surprisal stays within `Δ` of `m · H(a | p)`. -/
@[expose] def IsTypicalAnswer (S : PMF (P × Bool))
    (m : ℕ) (γ Δ : ℝ) (ps : Fin m → P) (as : BitString m) : Prop :=
  (∀ j : Fin m, γ ≤ (PMF.conditionalSnd S (ps j) (as j)).toReal) ∧
    |∑ j : Fin m, PMF.surprisal (PMF.conditionalSnd S (ps j)) (as j) -
      (m : ℝ) * PMF.conditionalEntropy S| ≤ Δ

/-- Clipped conditional entropy never exceeds true conditional entropy. -/
private theorem clippedCondEntropy_le_conditionalEntropy (S : PMF (P × Bool)) (γ : ℝ) :
    clippedCondEntropy S γ ≤ PMF.conditionalEntropy S := by
  rw [clippedCondEntropy, PMF.conditionalEntropy_eq_sum_surprisal]
  exact Finset.sum_le_sum fun pa _ =>
    mul_le_mul_of_nonneg_left (min_le_left _ _) ENNReal.toReal_nonneg

/-- **Rare-bit clipping entropy loss:** clipping conditional surprisal at `log₂ (1 / γ)` reduces
conditional entropy by at most `γ` bits for every `0 < γ ≤ 1 / 2`. -/
private theorem conditionalEntropy_sub_clippedCondEntropy_le (S : PMF (P × Bool))
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) :
    PMF.conditionalEntropy S - clippedCondEntropy S γ ≤ γ := by
  rw [PMF.conditionalEntropy_eq_sum_surprisal, clippedCondEntropy, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  have hbind :
      (∑ pa : P × Bool, (S pa).toReal *
          (PMF.surprisal (PMF.conditionalSnd S pa.1) pa.2 - clippedSurprisal S γ pa.1 pa.2)) =
        ∑ p : P, ((S.map Prod.fst) p).toReal *
          ∑ b : Bool, (PMF.conditionalSnd S p b).toReal *
            (PMF.surprisal (PMF.conditionalSnd S p) b - clippedSurprisal S γ p b) := by
    nth_rewrite 1 [← PMF.bind_conditionalSnd S]
    simp only [PMF.sum_bind_mul, PMF.sum_map_mul]
  rw [hbind]
  calc ∑ p : P, ((S.map Prod.fst) p).toReal *
          ∑ b : Bool, (PMF.conditionalSnd S p b).toReal *
            (PMF.surprisal (PMF.conditionalSnd S p) b - clippedSurprisal S γ p b)
      ≤ ∑ p : P, ((S.map Prod.fst) p).toReal * γ :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
          (bool_clipped_surprisal_gap_le (PMF.conditionalSnd S p) hγ0 hγ1) ENNReal.toReal_nonneg
    _ = γ := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]

/-- Every typical answer lies strictly in the support of `condProd S ps` whenever `γ > 0`. -/
theorem typical_mem_support_condProd {S : PMF (P × Bool)} {m : ℕ} {γ Δ : ℝ} (hγ0 : 0 < γ)
    {ps : Fin m → P} {as : BitString m} (htyp : IsTypicalAnswer S m γ Δ ps as) :
    as ∈ (condProd S ps).support := by
  rw [condProd, PMF.mem_support_pi_iff]
  intro j
  rw [PMF.mem_support_iff]
  intro h0
  have hge := htyp.1 j
  rw [h0, ENNReal.toReal_zero] at hge
  linarith

/-- **Typical-set conditional probability bounds:** every typical answer `as` satisfies
`2^{-(m H̄ + Δ)} ≤ P(as | ps) ≤ 2^{-(m H̄ - Δ)}`. -/
theorem typical_condProd_bounds {S : PMF (P × Bool)} {m : ℕ} {γ Δ : ℝ} (hγ0 : 0 < γ)
    {ps : Fin m → P} {as : BitString m} (htyp : IsTypicalAnswer S m γ Δ ps as) :
    (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S + Δ)) ≤ (condProd S ps as).toReal ∧
      (condProd S ps as).toReal ≤ (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S - Δ)) := by
  have hsupp := typical_mem_support_condProd hγ0 htyp
  have hsurp : PMF.surprisal (condProd S ps) as =
      ∑ j : Fin m, PMF.surprisal (PMF.conditionalSnd S (ps j)) (as j) :=
    PMF.surprisal_pi (fun j => PMF.conditionalSnd S (ps j)) as hsupp
  rcases abs_sub_le_iff.mp htyp.2 with ⟨hhi, hlo⟩
  have hpos : 0 < (condProd S ps as).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hsupp) (PMF.apply_ne_top _ _)
  refine ⟨?_, ?_⟩
  · rw [← PMF.surprisal_le_iff_mass_ge (condProd S ps) as hsupp, hsurp]
    linarith
  · rw [← Real.logb_le_iff_le_rpow one_lt_two hpos]
    have hge : (m : ℝ) * PMF.conditionalEntropy S - Δ ≤ PMF.surprisal (condProd S ps) as := by
      rw [hsurp]
      linarith
    rw [PMF.surprisal] at hge
    linarith

/-- **Typical-set cardinality bound:** `|{as | IsTypicalAnswer S m γ Δ ps as}| ≤ 2^{m H̄ + Δ}`. -/
private theorem typical_card_le (S : PMF (P × Bool)) (m : ℕ) {γ Δ : ℝ} (hγ0 : 0 < γ)
    (ps : Fin m → P) [DecidablePred (IsTypicalAnswer S m γ Δ ps)] :
    (#{as : BitString m | IsTypicalAnswer S m γ Δ ps as} : ℝ) ≤
      (2 : ℝ) ^ ((m : ℝ) * PMF.conditionalEntropy S + Δ) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((m : ℝ) * PMF.conditionalEntropy S + Δ) := by positivity
  have hsum :
      (#{as : BitString m | IsTypicalAnswer S m γ Δ ps as} : ℝ) *
          (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S + Δ)) ≤ 1 := by
    calc (#{as : BitString m | IsTypicalAnswer S m γ Δ ps as} : ℝ) *
            (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S + Δ))
        = ∑ _as ∈ Finset.univ.filter (IsTypicalAnswer S m γ Δ ps),
            (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S + Δ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ as ∈ Finset.univ.filter (IsTypicalAnswer S m γ Δ ps), (condProd S ps as).toReal :=
          Finset.sum_le_sum fun _ h => (typical_condProd_bounds hγ0 (Finset.mem_filter.mp h).2).1
      _ ≤ ∑ as : BitString m, (condProd S ps as).toReal :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
      _ = 1 := PMF.sum_toReal (condProd S ps)
  rw [Real.rpow_neg zero_le_two] at hsum
  have hmul := mul_le_mul_of_nonneg_right hsum h2pos.le
  rw [mul_assoc, inv_mul_cancel₀ h2pos.ne', mul_one, one_mul] at hmul
  exact hmul

private theorem not_typical_subset_rare_union_hoeffding (S : PMF (P × Bool)) (m : ℕ)
    {γ Δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) :
    {ω : Fin m → P × Bool | ¬ IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)} ⊆
      (⋃ j : Fin m, {ω : Fin m → P × Bool |
          (PMF.conditionalSnd S (ω j).1 (ω j).2).toReal < γ}) ∪
      {ω : Fin m → P × Bool |
        Δ - (m : ℝ) * γ ≤
          |∑ j : Fin m, clippedSurprisal S γ (ω j).1 (ω j).2 -
            ∑ _j : Fin m, ∑ pa : P × Bool, (S pa).toReal * clippedSurprisal S γ pa.1 pa.2|} := by
  intro ω hω
  by_cases hrare : ∃ j : Fin m, (PMF.conditionalSnd S (ω j).1 (ω j).2).toReal < γ
  · exact Or.inl (Set.mem_iUnion.mpr hrare)
  · right
    push Not at hrare
    -- On non-rare outcomes, clipped and unclipped surprisals agree coordinatewise.
    have heq : (∑ j : Fin m, PMF.surprisal (PMF.conditionalSnd S (ω j).1) (ω j).2) =
        ∑ j : Fin m, clippedSurprisal S γ (ω j).1 (ω j).2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hge := hrare j
      have hpos : 0 < (PMF.conditionalSnd S (ω j).1 (ω j).2).toReal := lt_of_lt_of_le hγ0 hge
      have hle : PMF.surprisal (PMF.conditionalSnd S (ω j).1) (ω j).2 ≤ Real.logb 2 γ⁻¹ := by
        rw [PMF.surprisal, ← Real.logb_inv]
        exact Real.logb_le_logb_of_le one_lt_two (inv_pos.mpr hpos)
          ((inv_le_inv₀ hpos hγ0).mpr hge)
      exact (min_eq_left hle).symm
    have hnot : Δ < |∑ j : Fin m, PMF.surprisal (PMF.conditionalSnd S (ω j).1) (ω j).2 -
        (m : ℝ) * PMF.conditionalEntropy S| := by
      by_contra hle
      exact hω ⟨hrare, le_of_not_gt hle⟩
    -- Shift the center from true conditional entropy to clipped conditional entropy (gap ≤ m * γ).
    have hmean :
        (∑ _j : Fin m, ∑ pa : P × Bool, (S pa).toReal * clippedSurprisal S γ pa.1 pa.2) =
          (m : ℝ) * clippedCondEntropy S γ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, clippedCondEntropy]
    have hgap1 := clippedCondEntropy_le_conditionalEntropy S γ
    have hgap2 := conditionalEntropy_sub_clippedCondEntropy_le S hγ0 hγ1
    have h1 := abs_sub_le (∑ j : Fin m, clippedSurprisal S γ (ω j).1 (ω j).2)
      ((m : ℝ) * clippedCondEntropy S γ) ((m : ℝ) * PMF.conditionalEntropy S)
    have h2 : |(m : ℝ) * clippedCondEntropy S γ - (m : ℝ) * PMF.conditionalEntropy S| ≤
        (m : ℝ) * γ := by
      rw [abs_le]
      constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) m]
    rw [heq] at hnot
    change Δ - (m : ℝ) * γ ≤ _
    rw [hmean]
    linarith

/-- **Typical-set concentration (Hoeffding + rare-bit union bound):** for `0 < m`, `0 < γ ≤ 1 / 2`,
and `m * γ ≤ Δ`, an `m`-fold i.i.d. draw `(p⃗, a⃗) ~ S^m` fails typicality with probability at most
`m * γ + 2 * exp(-2 * (Δ - m * γ)^2 / (m * (log₂ (1 / γ))^2))`. -/
private theorem not_isTypicalAnswer_prob_le (S : PMF (P × Bool))
    {m : ℕ} (hm : 0 < m) {γ Δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) (hΔ : (m : ℝ) * γ ≤ Δ) :
    ((PMF.pi fun _ : Fin m => S).toOuterMeasure
      {ω | ¬ IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)}).toReal ≤
      (m : ℝ) * γ +
        2 * Real.exp (-2 * (Δ - (m : ℝ) * γ) ^ 2 / ((m : ℝ) * (Real.logb 2 γ⁻¹) ^ 2)) := by
  let P_m := PMF.pi fun _ : Fin m => S
  let badRare : Set (Fin m → P × Bool) :=
    ⋃ j : Fin m, {ω | (PMF.conditionalSnd S (ω j).1 (ω j).2).toReal < γ}
  let badDev : Set (Fin m → P × Bool) :=
    {ω | Δ - (m : ℝ) * γ ≤ |∑ j : Fin m, clippedSurprisal S γ (ω j).1 (ω j).2 -
      ∑ _j : Fin m, ∑ pa : P × Bool, (S pa).toReal * clippedSurprisal S γ pa.1 pa.2|}
  -- Split typicality failure into rare-bit occurrence and clipped-surprisal deviation.
  have hunion :
      (P_m.toOuterMeasure
        {ω | ¬ IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)}).toReal ≤
        (P_m.toOuterMeasure badRare).toReal + (P_m.toOuterMeasure badDev).toReal :=
    PMF.toOuterMeasure_toReal_le_add P_m (not_typical_subset_rare_union_hoeffding S m hγ0 hγ1)
  have hrare_bd : (P_m.toOuterMeasure badRare).toReal ≤ (m : ℝ) * γ := by
    refine (PMF.toOuterMeasure_toReal_le_card_mul P_m Finset.univ
      (fun j : Fin m => {ω : Fin m → P × Bool | (PMF.conditionalSnd S (ω j).1 (ω j).2).toReal < γ})
      (E := badRare) (c := γ)
      (fun _ h => by
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
        exact ⟨j, Finset.mem_univ j, hj⟩)
      fun j _ => by
        have heq : P_m.toOuterMeasure
            {ω : Fin m → P × Bool | (PMF.conditionalSnd S (ω j).1 (ω j).2).toReal < γ} =
            S.toOuterMeasure {pa | (PMF.conditionalSnd S pa.1 pa.2).toReal < γ} := by
          rw [← PMF.pi_map_eval (fun _ : Fin m => S) j, PMF.toOuterMeasure_map_apply]
          rfl
        rw [heq]
        exact PMF.small_conditionalSnd_bool_le S hγ0.le hγ1).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fin]
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hhoeff := PMF.pi_sum_abs_sub_mean_ge (fun _ : Fin m => S)
    (fun _ pa => clippedSurprisal S γ pa.1 pa.2) (logb_inv_pos_of_le_half hγ0 hγ1)
    (fun _ pa _ => clippedSurprisal_mem_Icc S hγ0 hγ1 pa.1 pa.2) (sub_nonneg.mpr hΔ)
  simp only [Fintype.card_fin] at hhoeff
  linarith

end TypicalSets

/-! ### Section 3: 2-Universal Linear Hash Weak One-Way Puzzle & Exact-Match Phase Transition -/

/-- A hashed puzzle instance `(p⃗, k, rows, z)` carrying `m` base puzzles, hash length `k ≤ kMax`,
a shared `kMax × m` Boolean matrix `rows`, and a `k`-bit digest `z`. -/
structure HashPuzzle (P : Type*) (m kMax : ℕ) where
  /-- The `m` base puzzles `p⃗`. -/
  puzzles : Fin m → P
  /-- Selected hash output length `k ∈ {0, …, kMax}`. -/
  hashLen : Fin (kMax + 1)
  /-- Public Boolean matrix whose first `hashLen` rows define the 2-universal linear hash. -/
  rows : Fin kMax → BitString m
  /-- The `hashLen`-bit digest `z`. -/
  digest : BitString hashLen.val
  deriving DecidableEq

instance instFintypeHashPuzzle {P : Type*} [Fintype P] {m kMax : ℕ} :
    Fintype (HashPuzzle P m kMax) :=
  Fintype.ofEquiv ((Fin m → P) × (Fin kMax → BitString m) × Σ k : Fin (kMax + 1), BitString k.val)
    { toFun := fun ⟨ps, rows, ⟨k, z⟩⟩ => ⟨ps, k, rows, z⟩
      invFun := fun q => (q.puzzles, q.rows, ⟨q.hashLen, q.digest⟩)
      left_inv := fun ⟨_, _, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

/-- 2-universal linear hash using the first `k` rows of a `kMax × m` Boolean matrix. -/
@[expose] def prefixLinearHash {m kMax : ℕ} (k : Fin (kMax + 1))
    (rows : Fin kMax → BitString m) (a : BitString m) : BitString k.val :=
  BitString.LinearHash.hash (rows ∘ Fin.castLE (Nat.lt_succ_iff.mp k.isLt)) a

section HashPuzzleConstruction

variable {P : Type*} [Fintype P]

/-- Joint puzzle-answer sampler for the hashed weak one-way puzzle: sample `m` i.i.d. pairs
`(p⃗, a⃗) ~ S^m`, uniform `k ~ Fin (kMax + 1)`, uniform `rows`, and output
`(⟨p⃗, k, rows, h_k(a⃗)⟩, a⃗)`. -/
@[expose] noncomputable def hashPuzzleSampler (S : PMF (P × Bool)) (m kMax : ℕ) :
    PMF (HashPuzzle P m kMax × BitString m) :=
  (PMF.pi fun _ : Fin m => S).bind fun ω =>
    (PMF.uniformOfFintype (Fin (kMax + 1))).bind fun k =>
      (PMF.uniformOfFintype (Fin kMax → BitString m)).map fun rows =>
        let ps := fun j => (ω j).1
        let as := fun j => (ω j).2
        (⟨ps, k, rows, prefixLinearHash k rows as⟩, as)

/-- Unbounded verifier for the hashed weak one-way puzzle: accepts `(q, a')` iff `a'` hashes to
`q.digest` under `q.rows` and belongs to the typical set `T_{q.puzzles}`. -/
@[expose] def hashPuzzleVer (S : PMF (P × Bool)) (m kMax : ℕ) (γ Δ : ℝ)
    (q : HashPuzzle P m kMax) (a' : BitString m) : Prop :=
  prefixLinearHash q.hashLen q.rows a' = q.digest ∧ IsTypicalAnswer S m γ Δ q.puzzles a'

/-- The hashed weak one-way puzzle constructed from a 1-bit distributional puzzle `S`. -/
@[expose] noncomputable def hashWeakOWPuzz (S : PMF (P × Bool)) (m kMax : ℕ) (γ Δ : ℝ) :
    OneWayPuzzle (HashPuzzle P m kMax) (BitString m) where
  samp := hashPuzzleSampler S m kMax
  ver := hashPuzzleVer S m kMax γ Δ

/-- Level-`k` failure probability of breaker `B` on honest hashed puzzles of length `k`. -/
@[expose] noncomputable def hashPuzzleFailAt (S : PMF (P × Bool)) (m kMax : ℕ) (γ Δ : ℝ)
    (B : HashPuzzle P m kMax → PMF (BitString m)) (k : Fin (kMax + 1)) : ℝ :=
  (((PMF.pi fun _ : Fin m => S).bind fun ω =>
      (PMF.uniformOfFintype (Fin kMax → BitString m)).bind fun rows =>
        let ps := fun j => (ω j).1
        let as := fun j => (ω j).2
        let q : HashPuzzle P m kMax := ⟨ps, k, rows, prefixLinearHash k rows as⟩
        (B q).map fun a' => (q, a')).toOuterMeasure
    {pa | ¬ hashPuzzleVer S m kMax γ Δ pa.1 pa.2}).toReal

/-- One honest exact-match estimation trial at hash length `k`: draw `m` i.i.d. `(p⃗, a⃗) ~ S^m`,
draw uniform `rows`, run `B`, and output `decide (a⃗' = a⃗)` (0 calls to `Ver`). -/
@[expose] noncomputable def exactMatchTrialPMF (S : PMF (P × Bool)) (m kMax : ℕ)
    (B : HashPuzzle P m kMax → PMF (BitString m)) (k : Fin (kMax + 1)) : PMF Bool :=
  (PMF.pi fun _ : Fin m => S).bind fun ω =>
    (PMF.uniformOfFintype (Fin kMax → BitString m)).bind fun rows =>
      let ps := fun j => (ω j).1
      let as := fun j => (ω j).2
      (B ⟨ps, k, rows, prefixLinearHash k rows as⟩).map fun a' => decide (a' = as)

/-- Exact-match probability `Pr[B(p⃗, k, rows, h_k(a⃗)) = a⃗]` at hash length `k` on honest `S^m`
draws (estimable by advice-free self-estimation with zero calls to `Ver`). -/
noncomputable abbrev exactMatchProb (S : PMF (P × Bool)) (m kMax : ℕ)
    (B : HashPuzzle P m kMax → PMF (BitString m)) (k : Fin (kMax + 1)) : ℝ :=
  (exactMatchTrialPMF S m kMax B k true).toReal

open Classical in
/-- Exact completeness characterization: honest `(p⃗, a⃗)` always satisfies the hash check, so
`puzzleCompletenessError` equals the typicality failure probability under `S^m`. -/
theorem hashWeakOWPuzz_completeness_eq_not_typical (S : PMF (P × Bool))
    (m kMax : ℕ) (γ Δ : ℝ) :
    puzzleCompletenessError (hashWeakOWPuzz S m kMax γ Δ) =
      ((PMF.pi fun _ : Fin m => S).toOuterMeasure
        {ω | ¬ IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)}).toReal := by
  rw [puzzleCompletenessError, hashWeakOWPuzz, hashPuzzleSampler, PMF.toOuterMeasure_bind_toReal,
    PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hrow : ∀ k : Fin (kMax + 1),
      (((PMF.uniformOfFintype (Fin kMax → BitString m)).map fun rows =>
          (⟨fun j => (ω j).1, k, rows,
            prefixLinearHash k rows (fun j => (ω j).2)⟩, fun j => (ω j).2)).toOuterMeasure
        {pa | ¬ hashPuzzleVer S m kMax γ Δ pa.1 pa.2}).toReal =
      if ¬ IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2) then 1 else 0 := by
    intro k
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_toReal]
    by_cases h : IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)
    · simp [hashPuzzleVer, h]
    · simp [hashPuzzleVer, h]
  have hinner :
      (((PMF.uniformOfFintype (Fin (kMax + 1))).bind fun k =>
          (PMF.uniformOfFintype (Fin kMax → BitString m)).map fun rows =>
            (⟨fun j => (ω j).1, k, rows,
              prefixLinearHash k rows (fun j => (ω j).2)⟩, fun j => (ω j).2)).toOuterMeasure
        {pa | ¬ hashPuzzleVer S m kMax γ Δ pa.1 pa.2}).toReal =
      if ¬ IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2) then 1 else 0 := by
    rw [PMF.toOuterMeasure_bind_toReal]
    simp_rw [hrow, ← Finset.sum_mul, PMF.sum_toReal, one_mul]
  rw [hinner]
  simp only [Set.mem_ofPred_eq]
  split_ifs <;> ring

/-- **Completeness of `hashWeakOWPuzz`:** for `0 < m`, honest `(p⃗, a⃗)` always satisfies the hash
check, so completeness error equals the typicality failure probability. -/
theorem hashWeakOWPuzz_completeness_le (S : PMF (P × Bool))
    {m : ℕ} (hm : 0 < m) (kMax : ℕ) {γ Δ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) (hΔ : (m : ℝ) * γ ≤ Δ) :
    puzzleCompletenessError (hashWeakOWPuzz S m kMax γ Δ) ≤
      (m : ℝ) * γ +
        2 * Real.exp (-2 * (Δ - (m : ℝ) * γ) ^ 2 / ((m : ℝ) * (Real.logb 2 γ⁻¹) ^ 2)) := by
  rw [hashWeakOWPuzz_completeness_eq_not_typical]
  exact not_isTypicalAnswer_prob_le S hm hγ0 hγ1 hΔ

/-- Exact average decomposition of `puzzleFailProb` across uniform `k : Fin (kMax + 1)`. -/
theorem puzzleFailProb_eq_avg_hashPuzzleFailAt (S : PMF (P × Bool)) (m kMax : ℕ) (γ Δ : ℝ)
    (B : HashPuzzle P m kMax → PMF (BitString m)) :
    puzzleFailProb (hashWeakOWPuzz S m kMax γ Δ) B =
      ((kMax + 1 : ℝ)⁻¹) * ∑ k : Fin (kMax + 1), hashPuzzleFailAt S m kMax γ Δ B k := by
  rw [puzzleFailProb, hashWeakOWPuzz, hashPuzzleSampler]
  simp only [pmf_norm, PMF.toOuterMeasure_bind_toReal]
  have hcard : ∀ k : Fin (kMax + 1),
      ((PMF.uniformOfFintype (Fin (kMax + 1))) k).toReal = ((kMax + 1 : ℝ)⁻¹) := fun k => by
    rw [PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Nat.cast_add, Nat.cast_one]
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hashPuzzleFailAt, PMF.toOuterMeasure_bind_toReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [PMF.toOuterMeasure_bind_toReal]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun rows _ => by ring

/-- Level-wise failure bound: every single hash length `k` has failure probability at most
`(kMax + 1) · puzzleFailProb`. -/
theorem hashPuzzleFailAt_le_mul_puzzleFailProb (S : PMF (P × Bool)) (m kMax : ℕ) (γ Δ : ℝ)
    (B : HashPuzzle P m kMax → PMF (BitString m)) (k : Fin (kMax + 1)) :
    hashPuzzleFailAt S m kMax γ Δ B k ≤
      (kMax + 1 : ℝ) * puzzleFailProb (hashWeakOWPuzz S m kMax γ Δ) B := by
  rw [puzzleFailProb_eq_avg_hashPuzzleFailAt]
  have hkpos : (0 : ℝ) < (kMax + 1 : ℝ) := by positivity
  rw [← mul_assoc, mul_inv_cancel₀ hkpos.ne', one_mul]
  exact Finset.single_le_sum (f := fun j => hashPuzzleFailAt S m kMax γ Δ B j)
    (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ k)

end HashPuzzleConstruction

/-! ### Section 4: Exact-Match Phase Transition Across Hash Lengths -/

section PhaseTransition

variable {P : Type*} [Fintype P]

/-- Uniform distribution over the `kMax × m` Boolean hash matrix. -/
private noncomputable abbrev uniformHashRows (m kMax : ℕ) : PMF (Fin kMax → BitString m) :=
  PMF.uniformOfFintype (Fin kMax → BitString m)

private theorem sum_hash_preimage_le_two_pow {m kMax : ℕ} (k : Fin (kMax + 1))
    (rows : Fin kMax → BitString m) (f : BitString k.val → PMF (BitString m)) :
    (∑ a : BitString m, (f (prefixLinearHash k rows a) a).toReal) ≤ (2 : ℝ) ^ k.val := by
  have hgroup :
      (∑ a : BitString m, (f (prefixLinearHash k rows a) a).toReal) =
        ∑ z : BitString k.val,
          ∑ a ∈ Finset.univ.filter (fun a => prefixLinearHash k rows a = z),
            (f z a).toReal := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := prefixLinearHash k rows)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.mp ha).2]
  rw [hgroup]
  calc ∑ z : BitString k.val,
          ∑ a ∈ Finset.univ.filter (fun a => prefixLinearHash k rows a = z), (f z a).toReal
      ≤ ∑ z : BitString k.val, ∑ a : BitString m, (f z a).toReal :=
        Finset.sum_le_sum fun z _ => Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
    _ = ∑ _z : BitString k.val, (1 : ℝ) := Finset.sum_congr rfl fun z _ => PMF.sum_toReal (f z)
    _ = (2 : ℝ) ^ k.val := by
        rw [Finset.sum_const, Finset.card_univ, Cslib.BitString.card, nsmul_eq_mul, mul_one,
          Nat.cast_pow, Nat.cast_ofNat]

open Classical in
private theorem low_k_per_ps_le (S : PMF (P × Bool)) (m kMax : ℕ) {γ Δ : ℝ} (hγ0 : 0 < γ)
    (B : HashPuzzle P m kMax → PMF (BitString m)) (k : Fin (kMax + 1)) (ps : Fin m → P) :
    (∑ as : BitString m, (condProd S ps as).toReal *
      ∑ rows, (uniformHashRows m kMax rows).toReal *
        (B ⟨ps, k, rows, prefixLinearHash k rows as⟩ as).toReal) ≤
    ((condProd S ps).toOuterMeasure {as | ¬ IsTypicalAnswer S m γ Δ ps as}).toReal +
      (2 : ℝ) ^ ((k.val : ℝ) - ((m : ℝ) * PMF.conditionalEntropy S - Δ)) := by
  rw [PMF.toOuterMeasure_toReal_eq_sum_ite]
  -- Bound atypical answers by their total probability mass, and typical answers by 2^{-(m H̄ - Δ)}.
  have hsplit :
      (∑ as : BitString m, (condProd S ps as).toReal *
        ∑ rows, (uniformHashRows m kMax rows).toReal *
          (B ⟨ps, k, rows, prefixLinearHash k rows as⟩ as).toReal) ≤
      (∑ as : BitString m, (condProd S ps as).toReal *
        if as ∈ {as | ¬ IsTypicalAnswer S m γ Δ ps as} then (1 : ℝ) else 0) +
      (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S - Δ)) *
        ∑ as : BitString m,
          ∑ rows, (uniformHashRows m kMax rows).toReal *
            (B ⟨ps, k, rows, prefixLinearHash k rows as⟩ as).toReal := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun as _ => ?_
    have hnn : 0 ≤ ∑ rows, (uniformHashRows m kMax rows).toReal *
        (B ⟨ps, k, rows, prefixLinearHash k rows as⟩ as).toReal :=
      Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    by_cases ht : IsTypicalAnswer S m γ Δ ps as
    · simp only [Set.mem_ofPred_eq, ht, not_true_eq_false, ↓reduceIte, mul_zero, zero_add]
      exact mul_le_mul_of_nonneg_right (typical_condProd_bounds hγ0 ht).2 hnn
    · simp only [Set.mem_ofPred_eq, ht, not_false_eq_true, ↓reduceIte, mul_one]
      have hle1 : (∑ rows, (uniformHashRows m kMax rows).toReal *
          (B ⟨ps, k, rows, prefixLinearHash k rows as⟩ as).toReal) ≤ 1 :=
        PMF.sum_mul_le (uniformHashRows m kMax) _ 1 fun _ => PMF.toReal_apply_le_one _ _
      linarith [mul_le_of_le_one_right (ENNReal.toReal_nonneg (a := condProd S ps as)) hle1,
        mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S - Δ)))
          hnn]
  refine hsplit.trans (add_le_add le_rfl ?_)
  -- For each fixed matrix `rows`, `B` can hit at most `2^k` answers in total across digests.
  have hrow_sum :
      (∑ as : BitString m, ∑ rows, (uniformHashRows m kMax rows).toReal *
        (B ⟨ps, k, rows, prefixLinearHash k rows as⟩ as).toReal) ≤ (2 : ℝ) ^ k.val := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    exact PMF.sum_mul_le (uniformHashRows m kMax) _ _ fun rows =>
      sum_hash_preimage_le_two_pow k rows (fun z => B ⟨ps, k, rows, z⟩)
  refine (mul_le_mul_of_nonneg_left hrow_sum (by positivity)).trans_eq ?_
  rw [← Real.rpow_natCast (2 : ℝ) k.val, ← Real.rpow_add two_pos]
  congr 1
  ring

/-- **Low-`k` anti-match bound:** when `k` is small compared to `m H̄ - Δ`, any breaker `B`
recovers the exact honest answer `a⃗` with probability at most `δ_typ + 2^{k - (m H̄ - Δ)}`. -/
theorem exactMatchProb_le_of_low_k (S : PMF (P × Bool)) (m kMax : ℕ) {γ Δ : ℝ} (hγ0 : 0 < γ)
    (B : HashPuzzle P m kMax → PMF (BitString m)) (k : Fin (kMax + 1)) :
    exactMatchProb S m kMax B k ≤
      ((PMF.pi fun _ : Fin m => S).toOuterMeasure
        {ω | ¬ IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)}).toReal +
      (2 : ℝ) ^ ((k.val : ℝ) - ((m : ℝ) * PMF.conditionalEntropy S - Δ)) := by
  let joint := (PMF.pi fun _ : Fin m => S).map fun ω => (fun j => (ω j).1, fun j => (ω j).2)
  have hjoint : joint =
      (PMF.pi fun _ : Fin m => S.map Prod.fst).bind fun ps => (condProd S ps).map (ps, ·) :=
    PMF.pi_joint_eq_bind_conditionalSnd (fun _ : Fin m => S)
  -- Express `exactMatchProb` as an expectation over `(p⃗, a⃗) ~ joint`.
  have hrewrite : exactMatchProb S m kMax B k =
      ∑ p : (Fin m → P) × BitString m, (joint p).toReal *
        ∑ rows, (uniformHashRows m kMax rows).toReal *
          (B ⟨p.1, k, rows, prefixLinearHash k rows p.2⟩ p.2).toReal := by
    rw [exactMatchProb, exactMatchTrialPMF, PMF.bind_apply_toReal,
      PMF.sum_map_mul (PMF.pi fun _ : Fin m => S)
        (fun ω => (fun j => (ω j).1, fun j => (ω j).2))
        (fun p => ∑ rows, (uniformHashRows m kMax rows).toReal *
          (B ⟨p.1, k, rows, prefixLinearHash k rows p.2⟩ p.2).toReal)]
    refine Finset.sum_congr rfl fun ω _ => congrArg _ ?_
    rw [PMF.bind_apply_toReal]
    refine Finset.sum_congr rfl fun rows _ => congrArg _ (congrArg ENNReal.toReal ?_)
    rw [PMF.map_apply, tsum_eq_single (fun j => (ω j).2)]
    · simp
    · intro a' ha'
      simp [ha']
  have htyp_eq :
      ((PMF.pi fun _ : Fin m => S).toOuterMeasure
        {ω | ¬ IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)}).toReal =
      ∑ ps : Fin m → P, ((PMF.pi fun _ : Fin m => S.map Prod.fst) ps).toReal *
        ((condProd S ps).toOuterMeasure {as | ¬ IsTypicalAnswer S m γ Δ ps as}).toReal := by
    have h1 : ((PMF.pi fun _ : Fin m => S).toOuterMeasure
          {ω | ¬ IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)}).toReal =
        (joint.toOuterMeasure {p | ¬ IsTypicalAnswer S m γ Δ p.1 p.2}).toReal := by
      rw [PMF.toOuterMeasure_map_apply]
      rfl
    rw [h1, hjoint, PMF.toOuterMeasure_bind_toReal]
    refine Finset.sum_congr rfl fun ps _ => congrArg _ ?_
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  -- Disintegrate over `p⃗` and apply the per-puzzle bound `low_k_per_ps_le`.
  rw [hrewrite, htyp_eq, add_comm, hjoint]
  simp only [PMF.sum_bind_mul, PMF.sum_map_mul]
  simpa only [one_mul] using
    PMF.sum_le_affine (PMF.pi fun _ : Fin m => S.map Prod.fst)
      (a := (2 : ℝ) ^ ((k.val : ℝ) - ((m : ℝ) * PMF.conditionalEntropy S - Δ))) (b := 1)
      fun ps => by
        rw [one_mul, add_comm]
        exact low_k_per_ps_le S m kMax (γ := γ) (Δ := Δ) hγ0 B k ps

open Classical in
private theorem high_k_typical_collision_le (S : PMF (P × Bool)) (m kMax : ℕ)
    {γ Δ : ℝ} (hγ0 : 0 < γ) (k : Fin (kMax + 1)) (ps : Fin m → P) (as : BitString m) :
    ((uniformHashRows m kMax).toOuterMeasure
      {rows | ∃ a' ∈ Finset.univ.filter (IsTypicalAnswer S m γ Δ ps),
        a' ≠ as ∧ prefixLinearHash k rows a' = prefixLinearHash k rows as}).toReal ≤
    (2 : ℝ) ^ ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)) := by
  let T : Finset (BitString m) := Finset.univ.filter (IsTypicalAnswer S m γ Δ ps)
  have h2u : IsTwoUniversal (uniformHashRows m kMax) (prefixLinearHash (kMax := kMax) k) :=
    BitString.LinearHash.isTwoUniversal_prefix (Nat.lt_succ_iff.mp k.isLt)
  have h2u_bd :
      ((uniformHashRows m kMax).toOuterMeasure {rows | ∃ a' ∈ T, a' ≠ as ∧
        prefixLinearHash k rows a' = prefixLinearHash k rows as}).toReal ≤
      (T.card : ℝ) / Fintype.card (BitString k.val) := by
    rw [PMF.toOuterMeasure_apply_toReal]
    have hcoll := (h2u.collision_with_set_le T as).trans
      (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (@Finset.card_erase_le _ T as (Classical.decEq _)))
        (Nat.cast_nonneg _))
    convert hcoll
  refine h2u_bd.trans ?_
  have hcardOut : (Fintype.card (BitString k.val) : ℝ) = (2 : ℝ) ^ k.val := by
    rw [Cslib.BitString.card, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcardOut, Real.rpow_sub two_pos, Real.rpow_natCast]
  exact div_le_div_of_nonneg_right (typical_card_le S m hγ0 ps) (by positivity)

/-- **High-`k` isolation bound:** whenever `(p⃗, a⃗)` is typical, `h_k` isolates `a⃗` inside
`T_{p⃗}`, and `B` passes `hashPuzzleVer`, `B` must output `a⃗` exactly, yielding
`1 - δ_typ - 2^{m H̄ + Δ - k} - hashPuzzleFailAt B k ≤ exactMatchProb S m kMax B k`. -/
theorem exactMatchProb_ge_of_high_k (S : PMF (P × Bool)) (m kMax : ℕ) {γ Δ : ℝ} (hγ0 : 0 < γ)
    (B : HashPuzzle P m kMax → PMF (BitString m)) (k : Fin (kMax + 1)) :
    1 - ((PMF.pi fun _ : Fin m => S).toOuterMeasure
        {ω | ¬ IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)}).toReal -
      (2 : ℝ) ^ ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)) -
      hashPuzzleFailAt S m kMax γ Δ B k ≤
        exactMatchProb S m kMax B k := by
  classical
  let P_m := PMF.pi fun _ : Fin m => S
  let mkQ (ω : Fin m → P × Bool) (rows : Fin kMax → BitString m) : HashPuzzle P m kMax :=
    ⟨fun j => (ω j).1, k, rows, prefixLinearHash k rows (fun j => (ω j).2)⟩
  let J := P_m.bind fun ω => (uniformHashRows m kMax).bind fun rows =>
    (B (mkQ ω rows)).map fun a' => (ω, rows, a')
  let Ω := (Fin m → P × Bool) × (Fin kMax → BitString m) × BitString m
  let E_neq : Set Ω := (fun t => decide (t.2.2 = fun j => (t.1 j).2)) ⁻¹' {false}
  let E_typ : Set Ω :=
    Prod.fst ⁻¹' {ω | ¬ IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)}
  let E_col : Set Ω := (fun t => (t.1, t.2.1)) ⁻¹'
    {p | ∃ a'' ∈ Finset.univ.filter (IsTypicalAnswer S m γ Δ fun j => (p.1 j).1),
      a'' ≠ (fun j => (p.1 j).2) ∧
        prefixLinearHash k p.2 a'' = prefixLinearHash k p.2 (fun j => (p.1 j).2)}
  let E_fail : Set Ω :=
    (fun t => (mkQ t.1 t.2.1, t.2.2)) ⁻¹' {pa | ¬ hashPuzzleVer S m kMax γ Δ pa.1 pa.2}
  -- Union bound: missing the exact answer requires atypicality, a typical hash collision, or
  -- verification failure.
  have hunion : (J.toOuterMeasure E_neq).toReal ≤
      (J.toOuterMeasure E_typ).toReal + (J.toOuterMeasure E_col).toReal +
        (J.toOuterMeasure E_fail).toReal := by
    have h1 : (J.toOuterMeasure E_neq).toReal ≤
        (J.toOuterMeasure (E_typ ∪ E_col)).toReal + (J.toOuterMeasure E_fail).toReal :=
      PMF.toOuterMeasure_toReal_le_add J fun ⟨ω, rows, a'⟩ hneq => by
        by_cases ht : IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)
        · by_cases hv : hashPuzzleVer S m kMax γ Δ (mkQ ω rows) a'
          · exact Or.inl (Or.inr ⟨a', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2⟩,
              decide_eq_false_iff_not.mp hneq, hv.1⟩)
          · exact Or.inr hv
        · exact Or.inl (Or.inl ht)
    linarith [PMF.toOuterMeasure_toReal_le_add J (E := E_typ ∪ E_col) (s := E_typ) (t := E_col)
      fun _ h => h]
  -- Identify the marginals of `J` for each of the four events.
  have hJ12 : J.map (fun t => (t.1, t.2.1)) =
      P_m.bind fun ω => (uniformHashRows m kMax).map (ω, ·) := by
    simp only [J, PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine congrArg (P_m.bind ·) (funext fun ω => ?_)
    exact (congrArg ((uniformHashRows m kMax).bind ·)
      (funext fun rows => PMF.map_const _ (ω, rows))).trans (PMF.bind_pure_comp _ _)
  have hJ1 : J.map Prod.fst = P_m := by
    simpa only [PMF.map_comp, Function.comp_def, PMF.map_fst_bind_pair] using
      congrArg (PMF.map Prod.fst) hJ12
  have hneq : (J.toOuterMeasure E_neq).toReal = 1 - exactMatchProb S m kMax B k := by
    rw [← PMF.toOuterMeasure_map_apply, exactMatchProb, ← PMF.toReal_false_eq_one_sub,
      ← PMF.toOuterMeasure_apply_singleton]
    congr 2
    simp only [J, exactMatchTrialPMF, mkQ, P_m, uniformHashRows, pmf_norm]
  have htyp : (J.toOuterMeasure E_typ).toReal =
      (P_m.toOuterMeasure
        {ω | ¬ IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)}).toReal := by
    rw [← PMF.toOuterMeasure_map_apply, hJ1]
  have hfail : (J.toOuterMeasure E_fail).toReal = hashPuzzleFailAt S m kMax γ Δ B k := by
    rw [← PMF.toOuterMeasure_map_apply, hashPuzzleFailAt]
    congr 2
    simp only [J, mkQ, P_m, uniformHashRows, pmf_norm]
  have hcol : (J.toOuterMeasure E_col).toReal ≤
      (2 : ℝ) ^ ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)) := by
    rw [← PMF.toOuterMeasure_map_apply, hJ12, PMF.toOuterMeasure_bind_toReal]
    refine PMF.sum_mul_le P_m _ _ fun ω => ?_
    rw [PMF.toOuterMeasure_map_apply]
    exact high_k_typical_collision_le S m kMax (Δ := Δ) hγ0 k (fun j => (ω j).1) (fun j => (ω j).2)
  linarith

end PhaseTransition

end

end Cslib.Crypto.Quantum.Microcrypt
