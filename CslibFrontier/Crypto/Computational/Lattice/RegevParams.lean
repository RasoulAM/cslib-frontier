/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.Rerandomize
public import CslibFrontier.Crypto.Computational.Lattice.LLLPolyTime
public import CslibFrontier.Crypto.Computational.Lattice.QuantumDGSPool
public import CslibFrontier.Crypto.Computational.Lattice.SIVPFromDGS

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Families
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Crypto.Computational.Lattice.PrimalBDDFromDual
import CslibFrontier.Crypto.Computational.Lattice.QuantumDGSFromLWE
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.Nat.ClogReal
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring

/-!
# Shared Regev Parameter Schedules, LLL `DGS` Error Bounds, and Reduction Adapters

Shared low-fan-out parameter schedules, basis-independent `3/4`-LLL `DGS` error bounds, asymptotic
error-budget arithmetic, generic `SIVP` / primal-`BDD` reduction wrappers, and solver-agnostic
asymptotic `PMF`-level reduction cores shared between the rounded-Gaussian (`RegevReduction`) and
fine-grid torus (`TorusQuantumDGS`, `RegevSingleWidth`, `RegevQuantumOracleReduction`) Regev
worst-case-to-average-case reductions (after [Regev2009], [LenstraLenstraLovasz1982], and
[MicciancioRegev2007]).

## Main definitions

* `Cslib.Crypto.RegevDGSParams`, `Cslib.Crypto.RegevDGSParams.PolyTime`,
  `Cslib.Crypto.RegevDGSParams.baseBudget`, `Cslib.Crypto.RegevDGSParams.dgsBudget`,
  `Cslib.Crypto.RegevDGSParams.ofBudget`: security-parameter-indexed parameter schedule,
  shift-`1` budget schedules and constructor, and polynomial-time certificate feeding
  `QuantumDGSInput`.
* `Cslib.Crypto.regevLLLDGSError`: basis-, modulus-, and width-independent upper bound on the
  single-sample `CloseTo` error of iterative quantum `DGS` after `3/4`-LLL preprocessing.
* `Cslib.Crypto.regevDGSCfg`, `Cslib.Crypto.regevDGSSolver`: `DGSInput`-indexed adapters feeding
  `QuantumDGSFromLWE` and `TorusQuantumDGS`.
* `Cslib.Crypto.regevSIVPFromDGS`, `Cslib.Crypto.regevPrimalBDDFromPoolPMF`,
  `Cslib.Crypto.regevPrimalBDDFromPool`: generic LLL-preprocessed hybrid-QPT `SIVP` and
  primal-`BDD` wrappers over any `DGS` sampler and pool-fed dual-`BDD` oracle.

## Main results

* `Cslib.Crypto.RegevDGSParams.polyTime_baseBudget`,
  `Cslib.Crypto.RegevDGSParams.polyTime_dgsBudget`,
  `Cslib.Crypto.RegevDGSParams.polyTime_ofBudget`,
  `Cslib.Crypto.RegevDGSParams.polyTime_ofBaseBudget`: polynomial-time certificates for the
  shift-`1` budget schedules and `RegevDGSParams.ofBudget`.
* `Cslib.Crypto.dgsError_lll_le`: basis-independent LLL `DGS` error bound (holding for all moduli
  including `0`).
* `Cslib.Crypto.regevAsymp_bddInner_le`, `Cslib.Crypto.regevAsymp_dgsError_le`,
  `Cslib.Crypto.gapSVP_factor_bounds`, `Cslib.Crypto.eventually_budget_le_two_pow`,
  `Cslib.Crypto.sivp_scaleSq_bounds`, `Cslib.Crypto.sivp_factor_le_of_log_arg_le`,
  `Cslib.Crypto.sivp_prob_ge_of_dgsError`: unified asymptotic error-budget, `GapSVP`, and `SIVP`
  bounds.
* `Cslib.Crypto.isHybridQPTOn_regevSIVPFromDGS`,
  `Cslib.Crypto.isHybridQPTOn_regevPrimalBDDFromPoolPMF`,
  `Cslib.Crypto.regevPrimalBDDFromPoolPMF_isSolution_prob_ge`,
  `Cslib.Crypto.isHybridQPTOn_regevPrimalBDDFromPool`,
  `Cslib.Crypto.regevPrimalBDDFromPool_isSolution_prob_ge`: generic hybrid-QPT certificates and
  finite-parameter primal-`BDD` recovery bounds.
* `Cslib.Crypto.regevAsymp_exists_hybridQPT_dgs`,
  `Cslib.Crypto.regevAsymp_exists_hybridQPT_sivp`,
  `Cslib.Crypto.regevAsymp_exists_hybridQPT_gapSVP`: solver-agnostic asymptotic `PMF`-level
  `DGS`, `SIVP`, and `GapSVP` reduction cores.

## References

Cited only as general background (internal section, theorem, and page locators were not separately
audited against the primary PDFs and are omitted):

* [A. K. Lenstra, H. W. Lenstra Jr., and L. Lovász, *Factoring polynomials with rational
  coefficients*][LenstraLenstraLovasz1982]
* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures*][MicciancioRegev2007]
* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and
  Cryptography*][Regev2009]
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Algorithms.LatticeReduction Cslib.Crypto.LLL Cslib.Crypto.SIS.MR07
open Cslib.LinearAlgebra Cslib.Probability Cslib.ProbComp Cslib.Quantum
open Filter Module ProbabilityTheory ZLattice
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators ENNReal NNReal Real _root_.Matrix RealInnerProductSpace
open scoped BDDInput DGSInput GapSVPInput GIVPInput IntTable QuantumDGSInput

/-! ### 1. Parameter Schedules and `DGSInput` Adapters -/

/-- Security-parameter-indexed parameter schedule feeding `QuantumDGSInput` inside the Regev
`SIVP`, primal `BDD`, and `GapSVP` reductions. -/
structure RegevDGSParams where
  /-- LWE modulus schedule `q` (binary `encNat`). -/
  q : ℕ → ℕ
  /-- Per-lifting-round search-LWE sample count `m` (unary `encUnary`). -/
  m : ℕ → ℕ
  /-- Exact rational squared upper LWE noise width `α²` (binary `encRat`). -/
  alphaSq : ℕ → ℚ
  /-- Scalar-noise precision parameter for the Regev sampler (unary `encUnary`). -/
  noiseBits : ℕ → ℕ
  /-- Initial `sampleDComp` precision parameter (unary `encUnary`). -/
  precBits : ℕ → ℕ
  /-- Inverse per-step controllable quantum error budget, clamped to `max 1` (unary `encUnary`). -/
  invStepEps : ℕ → ℕ

/-- Polynomial-time computability certificate for a `RegevDGSParams` schedule from the unary
security parameter `encUnary`. -/
structure RegevDGSParams.PolyTime (P : RegevDGSParams) : Prop where
  /-- Binary polynomial-time computability of `P.q`. -/
  q : ComputableInPolyTime P.q encUnary encNat
  /-- Unary polynomial-time computability of `P.m`. -/
  m : ComputableInPolyTime P.m encUnary encUnary
  /-- Binary rational polynomial-time computability of `P.alphaSq`. -/
  alphaSq : ComputableInPolyTime P.alphaSq encUnary encRat
  /-- Unary polynomial-time computability of `P.noiseBits`. -/
  noiseBits : ComputableInPolyTime P.noiseBits encUnary encUnary
  /-- Unary polynomial-time computability of `P.precBits`. -/
  precBits : ComputableInPolyTime P.precBits encUnary encUnary
  /-- Unary polynomial-time computability of `P.invStepEps`. -/
  invStepEps : ComputableInPolyTime P.invStepEps encUnary encUnary

/-- Base budget schedule `n κ * (M κ + 1)` for shift-`1` asymptotic `SIVP` and `GapSVP`
reductions. -/
@[expose] def RegevDGSParams.baseBudget (n M : ℕ → ℕ) (κ : ℕ) : ℕ :=
  n κ * (M κ + 1)

/-- Polynomial-time certificate for `RegevDGSParams.baseBudget`. -/
theorem RegevDGSParams.polyTime_baseBudget {n M : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hM : ComputableInPolyTime M encUnary encUnary) :
    ComputableInPolyTime (RegevDGSParams.baseBudget n M) encUnary encUnary :=
  unary_mul' hn (unary_add' hM (const 1))

/-- Error-scaled budget schedule `n κ * (M κ + 1) * (invErr κ + 1)` for shift-`1` asymptotic `DGS`
reductions. -/
@[expose] def RegevDGSParams.dgsBudget (n M invErr : ℕ → ℕ) (κ : ℕ) : ℕ :=
  n κ * (M κ + 1) * (invErr κ + 1)

/-- Polynomial-time certificate for `RegevDGSParams.dgsBudget`. -/
theorem RegevDGSParams.polyTime_dgsBudget {n M invErr : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hM : ComputableInPolyTime M encUnary encUnary)
    (hinvErr : ComputableInPolyTime invErr encUnary encUnary) :
    ComputableInPolyTime (RegevDGSParams.dgsBudget n M invErr) encUnary encUnary :=
  unary_mul' (RegevDGSParams.polyTime_baseBudget hn hM) (unary_add' hinvErr (const 1))

/-- Budget-indexed `RegevDGSParams` schedule at shift `s = 1` (`noiseBits = 34 + 8 * clog 2 U`,
`precBits = 12 + 2 * clog 2 U`, `invStepEps = 2 ^ 15 * U ^ 3`) for sample-count schedule `M` and
budget schedule `U`. -/
@[expose] def RegevDGSParams.ofBudget (q M : ℕ → ℕ) (alphaSq : ℕ → ℚ) (U : ℕ → ℕ) :
    RegevDGSParams where
  q := q
  m := M
  alphaSq := alphaSq
  noiseBits := fun κ => 34 + 8 * Nat.clog 2 (U κ)
  precBits := fun κ => 12 + 2 * Nat.clog 2 (U κ)
  invStepEps := fun κ => 2 ^ 15 * (U κ * U κ * U κ)

/-- Polynomial-time certificate for `RegevDGSParams.ofBudget`. -/
theorem RegevDGSParams.polyTime_ofBudget {q M U : ℕ → ℕ} {alphaSq : ℕ → ℚ}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hM : ComputableInPolyTime M encUnary encUnary)
    (hα : ComputableInPolyTime alphaSq encUnary encRat)
    (hU : ComputableInPolyTime U encUnary encUnary) :
    (RegevDGSParams.ofBudget q M alphaSq U).PolyTime := by
  have _ := binary_clog_two.comp (unary_to_binary.comp hU)
  exact ⟨hq, hM, hα, by polytime [RegevDGSParams.ofBudget],
    by polytime [RegevDGSParams.ofBudget], by polytime [RegevDGSParams.ofBudget]⟩

/-- Polynomial-time certificate for `RegevDGSParams.ofBudget` at the base budget schedule
`RegevDGSParams.baseBudget n M`. -/
theorem RegevDGSParams.polyTime_ofBaseBudget {n q M : ℕ → ℕ} {alphaSq : ℕ → ℚ}
    (hn : ComputableInPolyTime n encUnary encUnary) (hq : ComputableInPolyTime q encUnary encNat)
    (hM : ComputableInPolyTime M encUnary encUnary)
    (hα : ComputableInPolyTime alphaSq encUnary encRat) :
    (RegevDGSParams.ofBudget q M alphaSq (RegevDGSParams.baseBudget n M)).PolyTime :=
  RegevDGSParams.polyTime_ofBudget hq hM hα (RegevDGSParams.polyTime_baseBudget hn hM)

/-- Basis-, modulus-, and target-width-independent upper bound on the single-sample half-`L¹`
`CloseTo` error of iterative quantum `DGS` after `3/4`-LLL preprocessing, using `K = 2 * n - 1`,
`N = K * m`, and `S = 4 * n + Nat.clog 2 (precBits + 1) + 1`. -/
@[expose] noncomputable def regevLLLDGSError (n m noiseBits precBits invStepEps : ℕ)
    (ε δ_lwe : ℝ) : ℝ :=
  let K : ℕ := 2 * n - 1
  let N : ℕ := K * m
  let S : ℕ := 4 * n + Nat.clog 2 (precBits + 1) + 1
  let stepErr : ℝ := 1 / ((max 1 invStepEps : ℕ) : ℝ) + 8 * Real.exp (-4 * (n : ℝ)) +
    √2 * √((K : ℝ) * (δ_lwe + (m : ℝ) * (3 * ε + (1 / 2 : ℝ) ^ noiseBits)))
  (N : ℝ) * (1 / 2 : ℝ) ^ precBits + ((S * N + 1 : ℕ) : ℝ) * stepErr

/-- Nonnegativity of `regevLLLDGSError`. -/
theorem regevLLLDGSError_nonneg (n m noiseBits precBits invStepEps : ℕ) (ε δ_lwe : ℝ) :
    0 ≤ regevLLLDGSError n m noiseBits precBits invStepEps ε δ_lwe := by
  unfold regevLLLDGSError
  positivity

/-- Pack a `DGSInput` and a `RegevDGSParams` schedule into a `QuantumDGSInput`. -/
@[expose] def regevDGSCfg (P : RegevDGSParams) (d : DGSInput) : QuantumDGSInput :=
  ⟨d.secParam, d.basisB, d.widthSq, P.q d.secParam, P.m d.secParam, P.alphaSq d.secParam,
    P.noiseBits d.secParam, P.precBits d.secParam, P.invStepEps d.secParam⟩

/-- Polynomial-time certificate for `regevDGSCfg`. -/
theorem computableInPolyTime_regevDGSCfg {P : RegevDGSParams} (hP : P.PolyTime) :
    ComputableInPolyTime (regevDGSCfg P) DGSInput.enc QuantumDGSInput.enc := by
  have _ := hP.q; have _ := hP.m; have _ := hP.alphaSq
  have _ := hP.noiseBits; have _ := hP.precBits; have _ := hP.invStepEps
  polytime [regevDGSCfg]

/-- Lift a security-parameter-indexed LWE solver to a `DGSInput`-indexed solver. -/
@[expose] def regevDGSSolver (W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)) (d : DGSInput) :
    List (List ℕ × ℕ) → ProbComp (List ℤ) :=
  W d.secParam

/-- Strict-PPT certificate for `regevDGSSolver`. -/
theorem isPPTOn_regevDGSSolver {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    IsPPTOn (encProd DGSInput.enc encLWESamples) (encList encIntBin)
      (fun p => regevDGSSolver W p.1 p.2) :=
  hW.preprocess (prepare := fun p : DGSInput × List (List ℕ × ℕ) => (p.1.secParam, p.2))
    (by polytime)

/-! ### 2. Basis-Independent LLL `DGS` Error Bounds -/

private theorem dualLiftRounds_maxDualDistSq_lll_le {n : ℕ} {inp : QuantumDGSInput}
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : M.det ≠ 0) (hn : 0 < n)
    (hbasis : inp.basisB = RowTable.ofMatrix (lllColsMatrix M))
    (hα : 0 < inp.alphaSq) {ε : ℝ} (hε0 : 0 < ε)
    (hα_lt : (inp.alphaSq : ℝ) < Real.log (2 / ε) / π)
    (hη_pre : √2 * (inp.modulus : ℝ) * smoothingParameter (intLattice (lllColsMatrix M)) ε ≤
      √(inp.schedule.preFinalWidthSq : ℝ)) :
    dualLiftRounds inp.basisB inp.maxDualDistSq ≤ 2 * n - 1 := by
  obtain ⟨-, habs, hspan, -, -⟩ := lllColsMatrix_spec hM
  have hM' : (lllColsMatrix M).det ≠ 0 := abs_ne_zero.mp (habs ▸ abs_ne_zero.mpr hM)
  have hαR : (0 : ℝ) < (inp.alphaSq : ℝ) := Rat.cast_pos.mpr hα
  have hlt := two_mul_scaledDualRadius_lt_minimum hn hM' inp.modulus hε0
    (Real.sqrt_lt_sqrt hαR.le hα_lt) hη_pre
  rw [minimum_intLattice_scaledDualBasis hM', hspan] at hlt
  rw [hbasis]
  refine dualLiftRounds_lllColsMatrix_le hM (lt_of_mul_lt_mul_left ?_
    (abs_nonneg ((lllColsMatrix M).det : ℝ)))
  simp only [QuantumDGSInput.maxDualDistSq, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_natCast, Rat.cast_ofNat, Real.sqrt_div (by positivity :
      (0 : ℝ) ≤ (inp.alphaSq : ℝ) * (inp.modulus : ℝ) ^ 2),
    Real.sqrt_mul hαR.le, Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_mul zero_le_two]
  exact lt_of_eq_of_lt (by ring) hlt

private theorem maxColSqNorm_lll_le_smoothing {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : M.det ≠ 0) (hn : 0 < n) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    ((max 1 (intTableMaxColSqNorm (RowTable.ofMatrix (lllColsMatrix M))) : ℕ) : ℝ) ≤
      4 * (2 : ℝ) ^ (n - 1) * (n : ℝ) ^ 2 * smoothingParameter (intLattice M) ε ^ 2 := by
  let M' := lllColsMatrix M
  have h0 : (0 : ℝ) < ‖intCol M' ⟨0, hn⟩‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr ((lllColsMatrix_spec hM).2.2.2.2.ne_zero ⟨0, hn⟩))
  have hpos : 0 < intTableMaxColSqNorm (RowTable.ofMatrix M') :=
    Nat.cast_pos.mp (h0.trans_le (norm_intCol_sq_le_intTableMaxColSqNorm M' ⟨0, hn⟩))
  have hmat : (Matrix.of fun i k : Fin n => (RowTable.ofMatrix M').entry i.val k.val) = M' :=
    Matrix.ext fun i k => RowTable.entry_ofMatrix_of_lt M' i.isLt k.isLt
  have hle : intTableMaxColSqNorm (RowTable.ofMatrix M') ≤
      lllInitialWidthSq (RowTable.ofMatrix M) := intTableMaxColSqNorm_le _ fun j hj => by
    refine (Nat.cast_le (α := ℝ)).mp ?_
    rw [intTableColSqNorm_cast_eq_norm_sq _ (RowTable.numRows_ofMatrix M') ⟨j, hj⟩, hmat]
    exact norm_intCol_lllColsMatrix_sq_le_lllInitialWidthSq M ⟨j, hj⟩
  have hlog : (1 : ℝ) < Real.log (2 / ε) := (Real.lt_log_iff_exp_lt (div_pos two_pos hε0)).mpr
    (Real.exp_one_lt_d9.trans_le (by linarith [(le_div_iff₀ hε0).mpr (by linarith : 4 * ε ≤ 2)]))
  have hpi : π / Real.log (2 / ε) ≤ 4 :=
    (div_le_iff₀ (zero_lt_one.trans hlog)).mpr (by linarith only [Real.pi_lt_four, hlog])
  rw [max_eq_right hpos]
  exact ((Nat.cast_le.mpr hle).trans
    (lllInitialWidthSq_le_mul_smoothingParameter_sq hM hε0 (by linarith only [hε]))).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi (by positivity))
      (sq_nonneg _)).trans_eq (by ring))

private theorem stepCount_lll_le {n : ℕ} {inp : QuantumDGSInput}
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : M.det ≠ 0) (hn : 0 < n)
    (hbasis : inp.basisB = RowTable.ofMatrix (lllColsMatrix M))
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hη_pre : √2 * (inp.modulus : ℝ) * smoothingParameter (intLattice (lllColsMatrix M)) ε ≤
      √(inp.schedule.preFinalWidthSq : ℝ)) :
    inp.schedule.stepCount ≤ 4 * n + Nat.clog 2 (inp.precBits + 1) + 1 := by
  rcases Nat.eq_zero_or_pos inp.modulus with hq0 | hq
  · simp [RegevScheduleInput.stepCount, RegevScheduleInput.initWidthSq, QuantumDGSInput.schedule,
      hq0]
  have : IsZLattice ℝ (intLattice M) := isZLattice_intLattice hM
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa only [finrank_euclideanSpace_fin] using hn)
  rw [(lllColsMatrix_spec hM).2.2.1] at hη_pre
  have hη_pos : 0 < smoothingParameter (intLattice M) ε := smoothingParameter_pos _ hε0
  have hpre_pos : (0 : ℝ) < (inp.schedule.preFinalWidthSq : ℝ) :=
    Real.sqrt_pos.mp (lt_of_lt_of_le (by positivity) hη_pre)
  have hpre_ge : 2 * (inp.modulus : ℝ) ^ 2 * smoothingParameter (intLattice M) ε ^ 2 ≤
      (inp.schedule.preFinalWidthSq : ℝ) := by
    simpa only [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hpre_pos.le] using
      pow_le_pow_left₀ (by positivity) hη_pre 2
  set P : ℕ := inp.precBits + Nat.clog 2 (n + 1) + 5
  have hceil : ⌈inp.schedule.initWidthSq / inp.schedule.preFinalWidthSq⌉₊ ≤
      4 * P * n ^ 2 * 2 ^ (n - 1) := Nat.ceil_le.mpr ((Rat.cast_le (K := ℝ)).mp (by
    rw [Rat.cast_div, Rat.cast_natCast, div_le_iff₀ hpre_pos,
      show (inp.schedule.initWidthSq : ℝ) = 2 * (inp.modulus : ℝ) ^ 2 * (P : ℝ) *
          ((max 1 (intTableMaxColSqNorm (RowTable.ofMatrix (lllColsMatrix M))) : ℕ) : ℝ) by
        rw [RegevScheduleInput.initWidthSq, Rat.cast_natCast]
        simp only [QuantumDGSInput.schedule, hbasis, RowTable.numRows_ofMatrix, P, Nat.cast_mul,
          Nat.cast_pow, Nat.cast_ofNat]]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h1 := mul_le_mul_of_nonneg_left (maxColSqNorm_lll_le_smoothing hM hn hε0 hε)
      (by positivity : (0 : ℝ) ≤ 2 * (inp.modulus : ℝ) ^ 2 * (P : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hpre_ge
      (by positivity : (0 : ℝ) ≤ 4 * (P : ℝ) * (n : ℝ) ^ 2 * (2 : ℝ) ^ (n - 1))
    linarith only [h1, h2]))
  have hclog_n : Nat.clog 2 (n + 1) ≤ n :=
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr Nat.lt_two_pow_self
  have hP_le : P ≤ 2 ^ Nat.clog 2 (inp.precBits + 1) * 2 ^ (n + 2) :=
    (show inp.precBits + Nat.clog 2 (n + 1) + 5 ≤ (inp.precBits + 1) * (n + 5) by
      nlinarith only [hclog_n, Nat.zero_le inp.precBits, Nat.zero_le n]).trans
      (Nat.mul_le_mul (Nat.le_pow_clog Nat.one_lt_two _)
        (by linarith [Nat.lt_two_pow_self (n := n), show 2 ^ (n + 2) = 2 ^ n * 4 by ring]))
  have hn_le : n ≤ 2 ^ (n - 1) := Nat.le_trans (by omega) (Nat.lt_two_pow_self (n := n - 1))
  refine (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (hceil.trans <|
    (show 2 ^ 2 * P * n ^ 2 * 2 ^ (n - 1) ≤ 2 ^ 2 * (2 ^ Nat.clog 2 (inp.precBits + 1) *
      2 ^ (n + 2)) * (2 ^ (n - 1)) ^ 2 * 2 ^ (n - 1) by gcongr).trans_eq ?_)
  simp only [← pow_mul, ← pow_add]
  exact congrArg (2 ^ ·) (by omega)

/-- Basis-independent LLL `DGS` error bound: for any nonsingular `M ∈ ℤ^{n × n}` (`0 < n`),
`QuantumDGSInput`'s single-sample error on `lllColsMatrix M` is bounded by `regevLLLDGSError`.
Holds for all moduli including `inp.modulus = 0`. -/
theorem dgsError_lll_le {n : ℕ} {inp : QuantumDGSInput}
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : M.det ≠ 0) (hn : 0 < n)
    (hbasis : inp.basisB = RowTable.ofMatrix (lllColsMatrix M))
    (hα : 0 < inp.alphaSq) {ε δ_lwe : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hα_lt : (inp.alphaSq : ℝ) < Real.log (2 / ε) / π)
    (htarget : 2 * √(n : ℝ) / √(inp.alphaSq : ℝ) *
        smoothingParameter (intLattice (lllColsMatrix M)) ε ≤ √(inp.targetWidthSq : ℝ)) :
    (inp.poolSize : ℝ) * (1 / 2 : ℝ) ^ inp.precBits +
        ((inp.schedule.stepCount * inp.poolSize + 1 : ℕ) : ℝ) * inp.stepError ε δ_lwe ≤
      regevLLLDGSError n inp.sampleCount inp.noiseBits inp.precBits inp.invStepEps ε δ_lwe := by
  have hη_pre : √2 * (inp.modulus : ℝ) * smoothingParameter (intLattice (lllColsMatrix M)) ε ≤
      √(inp.schedule.preFinalWidthSq : ℝ) := by
    simpa only [RegevScheduleInput.widthSq_stepCount, QuantumDGSInput.schedule] using
      inp.schedule.smoothing_le_sqrt_widthSq (lllColsMatrix M)
        (by simp [QuantumDGSInput.schedule, hbasis]) hn hα ε htarget le_rfl
  have hK : dualLiftRounds inp.basisB inp.maxDualDistSq ≤ 2 * n - 1 := by
    rcases Nat.eq_zero_or_pos inp.modulus with hq0 | _
    · have h0 : inp.maxDualDistSq = 0 := by simp [QuantumDGSInput.maxDualDistSq, hq0]
      rw [h0, dualLiftRounds]
      simp [Nat.log_one_right]
      omega
    · exact dualLiftRounds_maxDualDistSq_lll_le hM hn hbasis hα hε0 hα_lt hη_pre
  have hN : inp.poolSize ≤ (2 * n - 1) * inp.sampleCount := Nat.mul_le_mul_right _ hK
  have hSN := Nat.add_le_add_right
    (Nat.mul_le_mul (stepCount_lll_le hM hn hbasis hε0 hε hη_pre) hN) 1
  have hKR : (dualLiftRounds (RowTable.ofMatrix (lllColsMatrix M)) inp.maxDualDistSq : ℝ) ≤
      ((2 * n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (hbasis ▸ hK)
  have hstep0 : 0 ≤ inp.stepError ε δ_lwe := by
    unfold QuantumDGSInput.stepError
    positivity
  refine add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) (by positivity))
    (mul_le_mul (Nat.cast_le.mpr hSN) ?_ hstep0 (Nat.cast_nonneg _))
  simp only [QuantumDGSInput.stepError, hbasis, RowTable.numRows_ofMatrix]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rcases le_or_gt 0 (δ_lwe + (inp.sampleCount : ℝ) * (3 * ε + (1 / 2 : ℝ) ^ inp.noiseBits)) with
    hX | hX
  · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hKR hX)
  · rw [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hX.le)]
    exact Real.sqrt_nonneg _

/-! ### 3. Unified Asymptotic Arithmetic and Parameter Helpers -/

/-- Under `2 * √n ≤ √alphaSq * q` and `2 ≤ ⌈4 * n / alphaSq⌉₊`, the modulus satisfies `2 ≤ q`. -/
theorem two_le_q_of_two_le_ceil {n q : ℕ} {alphaSq : ℚ}
    (hαq : 2 * √(n : ℝ) ≤ √(alphaSq : ℝ) * (q : ℝ)) (hsc : 2 ≤ ⌈4 * (n : ℚ) / alphaSq⌉₊) :
    2 ≤ q := by
  have hα0 : 0 < alphaSq := lt_of_not_ge fun hle => by
    have h0 : ⌈4 * (n : ℚ) / alphaSq⌉₊ = 0 :=
      Nat.ceil_eq_zero.mpr (div_nonpos_of_nonneg_of_nonpos (by positivity) hle)
    omega
  have h1 : (1 : ℚ) < 4 * (n : ℚ) / alphaSq := by
    simpa only [Nat.cast_one] using Nat.lt_ceil.mp (by omega : 1 < ⌈4 * (n : ℚ) / alphaSq⌉₊)
  have hlt : (alphaSq : ℝ) < 4 * (n : ℝ) := by
    simpa only [one_mul, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] using
      (Rat.cast_lt (K := ℝ)).mpr ((lt_div_iff₀ hα0).mp h1)
  have hq_gt : (1 : ℝ) < (q : ℝ) := lt_of_not_ge fun hq1 => by
    have hle : 2 * √(n : ℝ) ≤ √(alphaSq : ℝ) := by nlinarith [Real.sqrt_nonneg (alphaSq : ℝ)]
    have hsq := pow_le_pow_left₀ (by positivity) hle 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (Rat.cast_nonneg.mpr hα0.le)] at hsq
    linarith
  exact_mod_cast hq_gt

/-- For `1 ≤ n`, `alphaSq ≤ 1`, and `2 * √n ≤ √alphaSq * q`, the modulus satisfies `2 ≤ q`. -/
theorem two_le_q_of_alpha_mul_q_ge {n q : ℕ} {alphaSq : ℚ} (hn : 1 ≤ n)
    (hα1 : alphaSq ≤ 1) (hαq : 2 * √(n : ℝ) ≤ √(alphaSq : ℝ) * (q : ℝ)) : 2 ≤ q := by
  have hα0 := alphaSq_pos_of_alpha_mul_q_ge hn hαq
  refine two_le_q_of_two_le_ceil hαq (Nat.cast_le.mp ((Nat.le_ceil _).trans' ?_))
  exact (le_div_iff₀ hα0).mpr (by
    exact_mod_cast (by nlinarith [show (1 : ℚ) ≤ n by exact_mod_cast hn] :
      (2 : ℚ) * alphaSq ≤ 4 * (n : ℚ)))

/-- Whenever `0 < ε ≤ 1 / 32` and `alphaSq ≤ 1`, `alphaSq < log (2 / ε) / π`. -/
theorem alphaSq_lt_log_of_le_one {alphaSq : ℚ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 32)
    (hα1 : alphaSq ≤ 1) : (alphaSq : ℝ) < Real.log (2 / ε) / π := by
  have h64 : (2 : ℝ) ^ (6 : ℕ) ≤ 2 / ε := (le_div_iff₀ hε0).mpr (by linarith)
  have hlog : 6 * Real.log 2 ≤ Real.log (2 / ε) := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) h64
  have hαR : (alphaSq : ℝ) ≤ 1 := by exact_mod_cast hα1
  exact (lt_div_iff₀ Real.pi_pos).mpr
    (by nlinarith [Real.log_two_gt_d9, Real.pi_lt_four, Real.pi_pos])

/-- Under super-logarithmic rank `n = ω(log κ)` and a unary-polytime budget `U`,
`c ≤ n κ` and `2 ^ c * (U κ) ^ 8 ≤ 2 ^ n κ` hold eventually. -/
theorem eventually_budget_le_two_pow (c : ℕ) {n U : ℕ → ℕ}
    (hU_pt : ComputableInPolyTime U encUnary encUnary)
    (hn_grow : ∀ k : ℕ, ∀ᶠ κ in atTop, k * Nat.log 2 (κ + 1) ≤ n κ) :
    ∀ᶠ κ in atTop, c ≤ n κ ∧ 2 ^ c * (U κ) ^ 8 ≤ 2 ^ n κ := by
  have hU_pb : PolynomiallyBounded U := by
    simpa only [encUnary_apply, List.length_replicate] using hU_pt.polynomiallyBounded_length_unary
  obtain ⟨d, hd⟩ := (show PolynomiallyBounded (fun κ => 2 ^ c * (U κ) ^ 8) by fun_prop)
  filter_upwards [hd, hn_grow (max c (2 * d + 1)), eventually_ge_atTop 1] with κ hle hng hκ1
  have hlog1 : 1 ≤ Nat.log 2 (κ + 1) := Nat.le_log_of_pow_le Nat.one_lt_two (by omega)
  have hκ_le : κ ≤ 2 ^ (2 * Nat.log 2 (κ + 1)) :=
    (by have := Nat.lt_pow_succ_log_self Nat.one_lt_two (κ + 1); omega :
      κ ≤ 2 ^ (Nat.log 2 (κ + 1) + 1)).trans (Nat.pow_le_pow_right two_pos (by omega))
  refine ⟨(le_max_left c (2 * d + 1)).trans ((Nat.le_mul_of_pos_right _ hlog1).trans hng),
    hle.trans ((Nat.pow_le_pow_left hκ_le d).trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right two_pos
        (by nlinarith [Nat.mul_le_mul_right (Nat.log 2 (κ + 1)) (le_max_right c (2 * d + 1))])))⟩

/-- Unified inner BDD failure bound parameterized by shift `s : ℕ` (`s = 0` for `RegevReduction`,
`s = 1` for `RegevSingleWidth`). -/
theorem regevAsymp_bddInner_le (s : ℕ) {n M U : ℕ} {ε δ_lwe : ℝ}
    (hnU : n * (M + 1) ≤ U)
    (hε : ε ≤ 1 / ((2 : ℝ) ^ (34 + 2 * s) * (U : ℝ) ^ 8))
    (hδ : δ_lwe ≤ 2 / ((2 : ℝ) ^ (32 + 2 * s) * (U : ℝ) ^ 7)) :
    ((2 * n - 1 : ℕ) : ℝ) *
        (δ_lwe + (M : ℝ) * (3 * ε + (1 / 2 : ℝ) ^ (32 + 2 * s + 8 * Nat.clog 2 U))) ≤
      1 / ((2 : ℝ) ^ (29 + 2 * s) * (U : ℝ) ^ 6) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hU1 : 1 ≤ U := (Nat.mul_pos hn (Nat.succ_pos M)).trans_le hnU
  have hUpos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr hU1
  have hMU : M ≤ U := (Nat.le_succ M).trans ((Nat.le_mul_of_pos_left _ hn).trans hnU)
  have hKR : ((2 * n - 1 : ℕ) : ℝ) ≤ 2 * (U : ℝ) := by
    exact_mod_cast (by
      have := (Nat.le_mul_of_pos_right n (Nat.succ_pos M)).trans hnU
      omega : 2 * n - 1 ≤ 2 * U)
  have hnoise := Cslib.ForMathlib.Real.half_pow_add_mul_clog_le hU1 (32 + 2 * s) 8
  have hpow34 : (2 : ℝ) ^ (34 + 2 * s) = 4 * (2 : ℝ) ^ (32 + 2 * s) := by
    rw [show 34 + 2 * s = 2 + (32 + 2 * s) by omega, pow_add]
    norm_num
  have hpow32 : (2 : ℝ) ^ (32 + 2 * s) = 8 * (2 : ℝ) ^ (29 + 2 * s) := by
    rw [show 32 + 2 * s = 3 + (29 + 2 * s) by omega, pow_add]
    norm_num
  have hmε : (M : ℝ) * (3 * ε + (1 / 2 : ℝ) ^ (32 + 2 * s + 8 * Nat.clog 2 U)) ≤
      2 / ((2 : ℝ) ^ (32 + 2 * s) * (U : ℝ) ^ 7) := by
    refine ((mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hε (by norm_num)) hnoise) (Nat.cast_nonneg M)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hMU) (by positivity))).trans ?_
    rw [hpow34]
    field_simp [hUpos.ne']
    norm_num
  refine ((mul_le_mul_of_nonneg_left (add_le_add hδ hmε) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hKR (by positivity))).trans ?_
  rw [hpow32]
  field_simp [hUpos.ne']
  norm_num

private theorem regevAsymp_stepTerm_le (s : ℕ) {n M U : ℕ} {ε δ_lwe : ℝ}
    (hn : 34 + 2 * s ≤ n) (hnU : n * (M + 1) ≤ U) (hbud : 2 ^ (34 + 2 * s) * U ^ 8 ≤ 2 ^ n)
    (hε : ε ≤ 1 / ((2 : ℝ) ^ (34 + 2 * s) * (U : ℝ) ^ 8))
    (hδ : δ_lwe ≤ 2 / ((2 : ℝ) ^ (32 + 2 * s) * (U : ℝ) ^ 7)) :
    1 / ((max 1 (2 ^ (14 + s) * (U * U * U)) : ℕ) : ℝ) + 8 * Real.exp (-4 * (n : ℝ)) +
      √2 * √(((2 * n - 1 : ℕ) : ℝ) *
        (δ_lwe + (M : ℝ) * (3 * ε + (1 / 2 : ℝ) ^ (32 + 2 * s + 8 * Nat.clog 2 U)))) ≤
      3 * (1 / ((2 : ℝ) ^ (14 + s) * (U : ℝ) ^ 3)) := by
  have hU1 : 1 ≤ U := (Nat.mul_pos (by omega) (Nat.succ_pos M)).trans_le hnU
  have hUpos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr hU1
  have hsqrt : √2 * √(((2 * n - 1 : ℕ) : ℝ) *
      (δ_lwe + (M : ℝ) * (3 * ε + (1 / 2 : ℝ) ^ (32 + 2 * s + 8 * Nat.clog 2 U)))) ≤
      1 / ((2 : ℝ) ^ (14 + s) * (U : ℝ) ^ 3) := by
    rw [← Real.sqrt_mul zero_le_two, Real.sqrt_le_left (by positivity)]
    refine (mul_le_mul_of_nonneg_left (regevAsymp_bddInner_le s hnU hε hδ)
      zero_le_two).trans_eq ?_
    rw [show (2 : ℝ) ^ (29 + 2 * s) = 2 * ((2 : ℝ) ^ (14 + s)) ^ 2 by
      rw [← pow_mul, ← pow_succ']
      exact congrArg (2 ^ ·) (by omega)]
    field_simp [hUpos.ne']
  have hexp : 8 * Real.exp (-4 * (n : ℝ)) ≤ 1 / ((2 : ℝ) ^ (14 + s) * (U : ℝ) ^ 3) := by
    have h1 := Real.exp_le_half_pow n (by linarith [Nat.cast_nonneg (α := ℝ) n] : -4 * (n : ℝ) ≤ -n)
    rw [one_div_pow] at h1
    refine (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_assoc]
    have h8 : 8 * 2 ^ (14 + s) ≤ 2 ^ (34 + 2 * s) := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]
      exact Nat.pow_le_pow_right two_pos (by omega)
    exact_mod_cast (Nat.mul_le_mul h8 (Nat.pow_le_pow_right hU1 (by decide : 3 ≤ 8))).trans hbud
  have hinv : 1 / ((max 1 (2 ^ (14 + s) * (U * U * U)) : ℕ) : ℝ) ≤
      1 / ((2 : ℝ) ^ (14 + s) * (U : ℝ) ^ 3) := by
    rw [max_eq_right (Nat.mul_pos (Nat.two_pow_pos _) (by positivity))]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_three, mul_assoc, le_refl]
  linarith only [hinv, hexp, hsqrt]

/-- Unified asymptotic LLL `DGS` error bound parameterized by shift `s : ℕ` (`s = 0` gives
`≤ 1 / (256 * U)` for `RegevReduction`; `s = 1` gives `≤ 1 / (512 * U)` for `RegevSingleWidth`). -/
theorem regevAsymp_dgsError_le (s : ℕ) {n M U : ℕ} {ε δ_lwe : ℝ}
    (hn : 1 ≤ n) (hnU : n * (M + 1) ≤ U) (hbud : 2 ^ (34 + 2 * s) * U ^ 8 ≤ 2 ^ n)
    (hε : ε ≤ 1 / ((2 : ℝ) ^ (34 + 2 * s) * (U : ℝ) ^ 8))
    (hδ : δ_lwe ≤ 2 / ((2 : ℝ) ^ (32 + 2 * s) * (U : ℝ) ^ 7)) :
    regevLLLDGSError n M (32 + 2 * s + 8 * Nat.clog 2 U) (11 + s + 2 * Nat.clog 2 U)
        (2 ^ (14 + s) * (U * U * U)) ε δ_lwe ≤
      1 / ((2 : ℝ) ^ (8 + s) * (U : ℝ)) := by
  have hU1 : 1 ≤ U := (Nat.mul_pos hn (Nat.succ_pos M)).trans_le hnU
  have hn34 : 34 + 2 * s ≤ n := (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
    ((Nat.le_mul_of_pos_right _ (Nat.one_le_pow 8 U hU1)).trans hbud)
  have hUpos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr hU1
  have hnU1 : n ≤ U := (Nat.le_mul_of_pos_right n (Nat.succ_pos M)).trans hnU
  have hclogU : Nat.clog 2 U ≤ n := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr <|
    ((Nat.le_self_pow (by decide : 8 ≠ 0) U).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))).trans hbud
  have hclogP : Nat.clog 2 (11 + s + 2 * Nat.clog 2 U + 1) ≤ n :=
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr <| (show 11 + s + 2 * Nat.clog 2 U + 1 ≤ 4 * n by
      omega).trans <| (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega : 2 ≤ 34 + 2 * s))
      (hnU1.trans (Nat.le_self_pow (by decide : 8 ≠ 0) U))).trans hbud
  have hN : (2 * n - 1) * M ≤ 2 * U :=
    (((Nat.mul_le_mul_right M (Nat.sub_le (2 * n) 1)).trans
      (Nat.mul_le_mul_left (2 * n) (Nat.le_succ M))).trans_eq (mul_assoc 2 n (M + 1))).trans
      (Nat.mul_le_mul_left 2 hnU)
  have hSNR : (((4 * n + Nat.clog 2 (11 + s + 2 * Nat.clog 2 U + 1) + 1) *
      ((2 * n - 1) * M) + 1 : ℕ) : ℝ) ≤ 16 * (U : ℝ) ^ 2 := by
    exact_mod_cast (show _ ≤ 16 * U ^ 2 by
      nlinarith [show 4 * n + Nat.clog 2 (11 + s + 2 * Nat.clog 2 U + 1) + 1 ≤ 6 * U by omega])
  have ht1 : (((2 * n - 1) * M : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (11 + s + 2 * Nat.clog 2 U) ≤
      1 / ((2 : ℝ) ^ (10 + s) * (U : ℝ)) := by
    refine (mul_le_mul (Nat.cast_le.mpr hN)
      (Cslib.ForMathlib.Real.half_pow_add_mul_clog_le hU1 (11 + s) 2)
      (by positivity) (by positivity)).trans ?_
    rw [show (2 : ℝ) ^ (11 + s) = 2 * (2 : ℝ) ^ (10 + s) by
      rw [show 11 + s = 1 + (10 + s) by omega, pow_add, pow_one]]
    field_simp [hUpos.ne']
    norm_num
  have ht2 : (((4 * n + Nat.clog 2 (11 + s + 2 * Nat.clog 2 U + 1) + 1) *
      ((2 * n - 1) * M) + 1 : ℕ) : ℝ) * (3 * (1 / ((2 : ℝ) ^ (14 + s) * (U : ℝ) ^ 3))) ≤
      3 / ((2 : ℝ) ^ (10 + s) * (U : ℝ)) := by
    refine (mul_le_mul_of_nonneg_right hSNR (by positivity)).trans ?_
    rw [show (2 : ℝ) ^ (14 + s) = 16 * (2 : ℝ) ^ (10 + s) by
      rw [show 14 + s = 4 + (10 + s) by omega, pow_add]
      norm_num]
    field_simp [hUpos.ne']
    norm_num
  have hsum : 1 / ((2 : ℝ) ^ (10 + s) * (U : ℝ)) + 3 / ((2 : ℝ) ^ (10 + s) * (U : ℝ)) =
      1 / ((2 : ℝ) ^ (8 + s) * (U : ℝ)) := by
    rw [show (2 : ℝ) ^ (10 + s) = 4 * (2 : ℝ) ^ (8 + s) by
      rw [show 10 + s = 2 + (8 + s) by omega, pow_add]
      norm_num]
    field_simp [hUpos.ne']
    ring
  dsimp only [regevLLLDGSError]
  have hprod := mul_le_mul_of_nonneg_left
    (regevAsymp_stepTerm_le s hn34 hnU hbud hε hδ)
    (Nat.cast_nonneg (α := ℝ)
      ((4 * n + Nat.clog 2 (11 + s + 2 * Nat.clog 2 U + 1) + 1) * ((2 * n - 1) * M) + 1))
  linarith [ht1, ht2, hprod, hsum]

/-- Shared `GapSVP` approximation-factor consequences of `16 * n ≤ √alphaSq * γ` (`alphaSq ≤ 1`,
`1 ≤ n`): yields `16 * √n ≤ γ`, `1 ≤ γ`, and `16 * √n * √n ≤ √alphaSq * γ`. -/
theorem gapSVP_factor_bounds {n : ℕ} {alphaSq : ℚ} {γ : ℝ} (hn : 1 ≤ n)
    (hα1 : alphaSq ≤ 1) (hγ : 16 * (n : ℝ) ≤ √(alphaSq : ℝ) * γ) :
    16 * √(n : ℝ) ≤ γ ∧ 1 ≤ γ ∧ 16 * √(n : ℝ) * √(n : ℝ) ≤ √(alphaSq : ℝ) * γ := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hα0 : 0 < alphaSq := lt_of_not_ge fun hle => by
    rw [Real.sqrt_eq_zero_of_nonpos (Rat.cast_nonpos.mpr hle), zero_mul] at hγ
    linarith
  have hsn : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.mpr hn1
  have hsn_le : √(n : ℝ) ≤ (n : ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hsα_le : √(alphaSq : ℝ) ≤ 1 := Real.sqrt_le_one.mpr (by exact_mod_cast hα1)
  have hγ0 : 0 ≤ γ := nonneg_of_mul_nonneg_right (by linarith)
    (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hα0))
  have h16n : 16 * (n : ℝ) ≤ γ := by nlinarith
  exact ⟨by linarith, by linarith, by rwa [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]⟩

/-! ### 4. Shared `SIVP` and Primal-`BDD` Reduction Wrappers -/

/-- Transport `SIVP.IsSolution` across equal sublattices. -/
theorem sivp_isSolution_of_eq {n : ℕ} {γ : ℝ}
    {L₁ L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hL : L₁ = L₂)
    (v : Fin n → EuclideanSpace ℝ (Fin n))
    (hr₁ : Module.finrank ℤ L₁ = n) (hr₂ : Module.finrank ℤ L₂ = n)
    (h : SIVP.IsSolution γ L₁ (v ∘ Fin.cast hr₁)) :
    SIVP.IsSolution γ L₂ (v ∘ Fin.cast hr₂) := by
  subst hL
  exact h

/-- Ambient-coordinate discrete Gaussians coincide whenever two nonsingular integer matrices span
the same lattice. -/
theorem map_intLatticeCoords_discreteGaussian_eq {n : ℕ}
    {B₁ B₂ : Matrix (Fin n) (Fin n) ℤ} (hL : intLattice B₁ = intLattice B₂)
    {r : ℝ} (hr : 0 < r) :
    (discreteGaussian (intLattice B₁) r hr 0).map intLatticeCoords =
      (discreteGaussian (intLattice B₂) r hr 0).map intLatticeCoords := by
  have h : ∀ (L₁ L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
      [d₁ : DiscreteTopology L₁] [d₂ : DiscreteTopology L₂], L₁ = L₂ →
      (discreteGaussian L₁ r hr 0).map (fun v : L₁ =>
        List.ofFn fun i : Fin n => Int.floor ((v : EuclideanSpace ℝ (Fin n)) i)) =
      (discreteGaussian L₂ r hr 0).map (fun v : L₂ =>
        List.ofFn fun i : Fin n => Int.floor ((v : EuclideanSpace ℝ (Fin n)) i)) := by
    rintro L₁ _ d₁ d₂ rfl
    cases Subsingleton.elim d₁ d₂
    rfl
  exact h (intLattice B₁) (intLattice B₂) hL

/-- Lower bound `2 * √n / √alphaSq ≤ √⌈4 * n / alphaSq⌉₊` for `0 < alphaSq`, plus `2 ≤ ⌈...⌉₊`
when `1 ≤ n` and `alphaSq ≤ 1`. -/
theorem sivp_scaleSq_bounds {n : ℕ} {alphaSq : ℚ} (hα0 : 0 < alphaSq) :
    2 * √(n : ℝ) / √(alphaSq : ℝ) ≤ √(⌈4 * (n : ℚ) / alphaSq⌉₊ : ℝ) ∧
    (1 ≤ n → alphaSq ≤ 1 → 2 ≤ ⌈4 * (n : ℚ) / alphaSq⌉₊) := by
  refine ⟨Real.le_sqrt_of_sq_le ?_, fun hn hα1 => Nat.cast_le.mp ((Nat.le_ceil _).trans'
    ((le_div_iff₀ hα0).mpr (by
      rw [Nat.cast_ofNat]
      have hn1 : (1 : ℚ) ≤ (n : ℚ) := Nat.one_le_cast.mpr hn
      nlinarith)))⟩
  rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
    Real.sq_sqrt (Rat.cast_nonneg.mpr hα0.le), show (2 : ℝ) ^ 2 = 4 by norm_num]
  simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] using
    (Rat.cast_le (K := ℝ)).mpr (Nat.le_ceil (4 * (n : ℚ) / alphaSq))

/-- Generic `SIVP` approximation-factor bound from a polynomial log-argument bound
`2 * n * (1 + 1 / ε) ≤ V ^ k` with `10 * k ≤ 3 * C ^ 2`. -/
theorem sivp_factor_le_of_log_arg_le {n k V : ℕ} {alphaSq : ℚ} {ε C γ : ℝ}
    (hn : 1 ≤ n) (hα1 : alphaSq ≤ 1) (hε0 : 0 < ε)
    (harg : 2 * (n : ℝ) * (1 + 1 / ε) ≤ (V : ℝ) ^ k) (hC0 : 0 ≤ C)
    (hkC : 10 * (k : ℝ) ≤ 3 * C ^ 2)
    (hγ : C * (n : ℝ) * √(Real.log (V : ℝ)) ≤ √(alphaSq : ℝ) * γ) :
    √2 * √(n : ℝ) * √(⌈4 * (n : ℚ) / alphaSq⌉₊ : ℝ) *
        √(Real.log (2 * (n : ℝ) * (1 + 1 / ε)) / π) ≤ γ := by
  set scaleSq : ℕ := ⌈4 * (n : ℚ) / alphaSq⌉₊
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have harg2 : (2 : ℝ) < (V : ℝ) ^ k :=
    (by nlinarith only [hnR, one_div_pos.mpr hε0] : (2 : ℝ) < 2 * (n : ℝ) * (1 + 1 / ε)).trans_le
      harg
  have hk : 0 < k := Nat.pos_of_ne_zero fun hk0 => by subst hk0; norm_num at harg2
  have hCpos : 0 < C := lt_of_le_of_ne hC0 fun hC => by
    subst hC; have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk; linarith
  have hlogV_pos : 0 < Real.log (V : ℝ) := pos_of_mul_pos_right
    (lt_of_lt_of_le (Real.log_pos (by norm_num : (1 : ℝ) < 2))
      (by simpa only [Real.log_pow] using Real.log_le_log two_pos harg2.le))
    (Nat.cast_nonneg k)
  have hαR0 : (0 : ℝ) < (alphaSq : ℝ) := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _)
    fun h0 => by
      rw [← h0, zero_mul] at hγ
      have : 0 < C * (n : ℝ) * √(Real.log (V : ℝ)) := by positivity
      linarith)
  have hα0 : 0 < alphaSq := Rat.cast_pos.mp hαR0
  have hsc_hi : (alphaSq : ℝ) * (scaleSq : ℝ) ≤ 5 * (n : ℝ) := by
    have h1 : alphaSq * ((scaleSq : ℚ) - 1) < 4 * (n : ℚ) := (lt_div_iff₀' hα0).mp
      (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (by positivity)))
    have hq : alphaSq * (scaleSq : ℚ) ≤ 5 * (n : ℚ) := by
      linarith [show (1 : ℚ) ≤ (n : ℚ) by exact_mod_cast hn]
    simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hq
  have hlog_le : Real.log (2 * (n : ℝ) * (1 + 1 / ε)) ≤ (k : ℝ) * Real.log (V : ℝ) := by
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) harg
  have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ) * (1 + 1 / ε)) :=
    Real.log_nonneg (by nlinarith only [hnR, one_div_nonneg.mpr hε0.le])
  have hdiv : Real.log (2 * (n : ℝ) * (1 + 1 / ε)) / π ≤ ((k : ℝ) / 3) * Real.log (V : ℝ) :=
    (div_le_iff₀ Real.pi_pos).mpr (by nlinarith only [Real.pi_gt_three, hlog_le, hlog_nn])
  refine le_of_mul_le_mul_left ((le_of_sq_le_sq ?_ (by positivity)).trans hγ)
    (Real.sqrt_pos.mpr hαR0)
  simp only [mul_pow, Real.sq_sqrt hαR0.le, Real.sq_sqrt zero_le_two,
    Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (Nat.cast_nonneg scaleSq),
    Real.sq_sqrt (div_nonneg hlog_nn Real.pi_pos.le), Real.sq_sqrt hlogV_pos.le]
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hsc_hi (by positivity : 0 ≤ 2 * (n : ℝ)))
    hdiv (div_nonneg hlog_nn Real.pi_pos.le) (by positivity)
  have h3 := mul_le_mul_of_nonneg_right hkC (mul_nonneg (sq_nonneg (n : ℝ)) hlogV_pos.le)
  linarith only [h2, h3, show (alphaSq : ℝ) * (2 * (n : ℝ) * (scaleSq : ℝ) *
      (Real.log (2 * (n : ℝ) * (1 + 1 / ε)) / π)) =
    2 * (n : ℝ) * ((alphaSq : ℝ) * (scaleSq : ℝ)) *
      (Real.log (2 * (n : ℝ) * (1 + 1 / ε)) / π) by ring]

/-- Generic asymptotic `SIVP` success-probability lower bound `2 / 3` from `4 * n * δ ≤ 1 / 32`. -/
theorem sivp_prob_ge_of_dgsError {n : ℕ} {alphaSq : ℚ} {ε δ : ℝ}
    (hn : 16 ≤ n) (hα0 : 0 < alphaSq) (hα1 : alphaSq ≤ 1)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 10) (hδ : ((4 * n : ℕ) : ℝ) * δ ≤ 1 / 32) :
    let scaleSq : ℕ := ⌈4 * (n : ℚ) / alphaSq⌉₊
    (2 / 3 : ℝ) ≤ 1 - ((n : ℝ) * ((1 + ε) / √(scaleSq : ℝ)) ^ 4 +
      ((4 * n : ℕ) : ℝ) * (1 / 4 : ℝ) ^ n + ((4 * n : ℕ) : ℝ) * δ) := by
  intro scaleSq
  have hnR : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h64 : 64 * n ≤ 2 ^ n :=
    (show ∀ m, 16 ≤ m → 64 * m ≤ 2 ^ m from fun m hm => by
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ m hm ih =>
        rw [pow_succ]
        omega) n hn
  have hsc_lo : 4 * (n : ℝ) ≤ (scaleSq : ℝ) := by
    have hq : 4 * (n : ℚ) ≤ (scaleSq : ℚ) :=
      ((le_div_iff₀ hα0).mpr (mul_le_of_le_one_right (by positivity) hα1)).trans (Nat.le_ceil _)
    simpa only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr hq
  have hsq : ((1 + ε) / √(scaleSq : ℝ)) ^ 2 ≤ 1 / (n : ℝ) := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [show (1 + ε) ^ 2 ≤ 4 by nlinarith]
  have ht1 : (n : ℝ) * ((1 + ε) / √(scaleSq : ℝ)) ^ 4 ≤ 1 / 16 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsq 2)
      (Nat.cast_nonneg n)).trans ?_
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hnR]
  have ht2 : ((4 * n : ℕ) : ℝ) * (1 / 4 : ℝ) ^ n ≤ 1 / 16 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
      (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) n) (Nat.cast_nonneg _)).trans ?_
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    exact_mod_cast (show 4 * n * 16 ≤ 2 ^ n by linarith)
  linarith only [ht1, ht2, hδ]

/-- Generic LLL-preprocessed hybrid-QPT `SIVP` wrapper over any `DGS` sampler `S`. -/
noncomputable def regevSIVPFromDGS (alphaSq : ℕ → ℚ) (S : DGSInput → PMF (List ℤ))
    (invEps blockCount : ℕ) (inp : GIVPInput) : PMF IntTable :=
  let basisRed := lllIntTableCols inp.basisB
  let scaleSq := ⌈4 * (basisRed.numRows : ℚ) / alphaSq inp.secParam⌉₊
  sivpGridPMFOfDGS S 1 (sivpGridLen scaleSq invEps basisRed) blockCount ⟨inp.secParam, basisRed⟩

/-- Unfolding equation for `regevSIVPFromDGS`. -/
theorem regevSIVPFromDGS_eq (alphaSq : ℕ → ℚ) (S : DGSInput → PMF (List ℤ))
    (invEps blockCount : ℕ) (inp : GIVPInput) :
    let basisRed := lllIntTableCols inp.basisB
    let scaleSq := ⌈4 * (basisRed.numRows : ℚ) / alphaSq inp.secParam⌉₊
    regevSIVPFromDGS alphaSq S invEps blockCount inp =
      sivpGridPMFOfDGS S 1 (sivpGridLen scaleSq invEps basisRed) blockCount
        ⟨inp.secParam, basisRed⟩ := by rfl

/-- Unconditional `IsHybridQPTOn` certificate for `regevSIVPFromDGS`. -/
theorem isHybridQPTOn_regevSIVPFromDGS {alphaSq : ℕ → ℚ} {S : DGSInput → PMF (List ℤ)}
    {invEps blockCount : ℕ → ℕ}
    (hα : ComputableInPolyTime alphaSq encUnary encRat)
    (hS : IsHybridQPTOn DGSInput.enc (encList encIntBin) S)
    (hinvEps : ComputableInPolyTime invEps encUnary encNat)
    (hblockCount : ComputableInPolyTime blockCount encUnary encUnary) :
    IsHybridQPTOn GIVPInput.enc IntTable.enc
      (fun inp => regevSIVPFromDGS alphaSq S (invEps inp.secParam)
        (blockCount inp.secParam) inp) := by
  have _ := computableInPolyTime_lllIntTableCols
  have hrows : ComputableInPolyTime (fun inp : GIVPInput => (inp.basisB.numRows : ℚ))
      GIVPInput.enc encRat :=
    rat_natCast.comp (unary_to_binary.comp (IntTable.enc_numRows_polyTime (by polytime)))
  have hgrid : ComputableInPolyTime
      (fun inp : GIVPInput =>
        sivpGridLen ⌈4 * (inp.basisB.numRows : ℚ) / alphaSq inp.secParam⌉₊
          (invEps inp.secParam) inp.basisB)
      GIVPInput.enc encUnary :=
    computableInPolyTime_sivpGridLen (rat_natCeil' (by polytime)) (by polytime) (by polytime)
  have hprep : ComputableInPolyTime
      (fun inp : GIVPInput => (⟨inp.secParam, lllIntTableCols inp.basisB⟩ : GIVPInput))
      GIVPInput.enc GIVPInput.enc :=
    GIVPInput.enc_mk_polyTime (by polytime) (by polytime)
  have hbc : ComputableInPolyTime (fun inp : GIVPInput => blockCount inp.secParam)
      GIVPInput.enc encUnary := by polytime
  have hres := (isHybridQPTOn_sivpGridPMFOfDGS hS (const (1 : ℚ)) hgrid hbc).preprocess hprep
  dsimp only [regevSIVPFromDGS]
  exact hres

/-- Generic LLL-preprocessed hybrid-QPT primal-lattice `BDD` wrapper over any basis-coordinate
`DGS` sampler `dgsCoords` and `PMF`-valued pool-fed dual-`BDD` oracle `poolBDD`. -/
noncomputable def regevPrimalBDDFromPoolPMF (P : RegevDGSParams)
    (dgsCoords : DGSInput → PMF (List ℤ))
    (poolBDD : ℕ → List (List ℤ) → BDDInput → PMF (List ℤ))
    (inp : BDDInput) : PMF (List ℤ) :=
  let dualInp := primalToScaledDualBDDInput inp
  let rSq := primalBDDWidthSq inp.basisB (P.q inp.secParam) (P.alphaSq inp.secParam) inp.distSq
  let N := bddPoolSize (P.m inp.secParam) dualInp.basisB dualInp.distSq
  (((PMF.iid (dgsCoords ⟨inp.secParam, dualInp.basisB, rSq⟩) N).map List.ofFn).bind fun pool =>
    poolBDD inp.secParam pool dualInp).map (primalDualPullback inp.basisB)

/-- Dimension-zero boundary contract for `regevPrimalBDDFromPoolPMF`. -/
theorem regevPrimalBDDFromPoolPMF_of_numRows_eq_zero (P : RegevDGSParams)
    (dgsCoords : DGSInput → PMF (List ℤ))
    (poolBDD : ℕ → List (List ℤ) → BDDInput → PMF (List ℤ))
    {inp : BDDInput} (h0 : inp.basisB.numRows = 0) :
    regevPrimalBDDFromPoolPMF P dgsCoords poolBDD inp = PMF.pure [] := by
  unfold regevPrimalBDDFromPoolPMF
  rw [show primalDualPullback inp.basisB = Function.const (List ℤ) [] from
    funext (primalDualPullback_of_numRows_eq_zero h0), PMF.map_const]

/-- Unconditional `IsHybridQPTOn` certificate for `regevPrimalBDDFromPoolPMF`. -/
theorem isHybridQPTOn_regevPrimalBDDFromPoolPMF (P : RegevDGSParams) (hP : P.PolyTime)
    {dgsCoords : DGSInput → PMF (List ℤ)}
    {poolBDD : ℕ → List (List ℤ) → BDDInput → PMF (List ℤ)}
    (hdgs : IsHybridQPTOn DGSInput.enc (encList encIntBin) dgsCoords)
    (hbdd : IsHybridQPTOn (encProd (encProd encUnary encDGSPool) BDDInput.enc) (encList encIntBin)
      (fun ⟨⟨κ, pool⟩, b⟩ => poolBDD κ pool b)) :
    IsHybridQPTOn BDDInput.enc (encList encIntBin)
      (regevPrimalBDDFromPoolPMF P dgsCoords poolBDD) := by
  have _ := hP.q
  have _ := hP.m
  have _ := hP.alphaSq
  have hdual : ComputableInPolyTime primalToScaledDualBDDInput BDDInput.enc BDDInput.enc :=
    computableInPolyTime_primalToScaledDualBDDInput (id' (encIn := BDDInput.enc))
  have hrSq : ComputableInPolyTime
      (fun inp : BDDInput =>
        primalBDDWidthSq inp.basisB (P.q inp.secParam) (P.alphaSq inp.secParam) inp.distSq)
      BDDInput.enc encRat :=
    computableInPolyTime_primalBDDWidthSq (by polytime) (by polytime) (by polytime) (by polytime)
  have hdgsIn : ComputableInPolyTime
      (fun inp : BDDInput =>
        (⟨inp.secParam, (primalToScaledDualBDDInput inp).basisB,
          primalBDDWidthSq inp.basisB (P.q inp.secParam) (P.alphaSq inp.secParam) inp.distSq⟩ :
          DGSInput))
      BDDInput.enc DGSInput.enc :=
    DGSInput.enc_mk_polyTime (by polytime) (by polytime) hrSq
  have hpoolN : ComputableInPolyTime
      (fun inp : BDDInput =>
        bddPoolSize (P.m inp.secParam) (primalToScaledDualBDDInput inp).basisB
          (primalToScaledDualBDDInput inp).distSq)
      BDDInput.enc encUnary :=
    computableInPolyTime_bddPoolSize (by polytime) (by polytime) (by polytime)
  have hpool := (hdgs.preprocess hdgsIn).iid_ofFn hpoolN
  have hprep : ComputableInPolyTime
      (fun x : BDDInput × List (List ℤ) =>
        ((x.1.secParam, x.2), primalToScaledDualBDDInput x.1))
      (encProd BDDInput.enc encDGSPool)
      (encProd (encProd encUnary encDGSPool) BDDInput.enc) := by polytime
  have hpull : ComputableInPolyTime
      (fun x : BDDInput × List ℤ => primalDualPullback x.1.basisB x.2)
      (encProd BDDInput.enc (encList encIntBin)) (encList encIntBin) :=
    computableInPolyTime_primalDualPullback (by polytime) (by polytime)
  exact (hpool.bind_with (hbdd.preprocess hprep)).map_with hpull

/-- Generic LLL-preprocessed hybrid-QPT primal-lattice `BDD` wrapper over any basis-coordinate
`DGS` sampler `dgsCoords` and `ProbComp` pool-fed dual-`BDD` oracle `poolBDD`. -/
noncomputable def regevPrimalBDDFromPool (P : RegevDGSParams)
    (dgsCoords : DGSInput → PMF (List ℤ))
    (poolBDD : ℕ → List (List ℤ) → BDDInput → ProbComp (List ℤ))
    (inp : BDDInput) : PMF (List ℤ) :=
  regevPrimalBDDFromPoolPMF P dgsCoords (fun κ pool b => ProbComp.eval (poolBDD κ pool b)) inp

/-- Dimension-zero boundary contract for `regevPrimalBDDFromPool`. -/
theorem regevPrimalBDDFromPool_of_numRows_eq_zero (P : RegevDGSParams)
    (dgsCoords : DGSInput → PMF (List ℤ))
    (poolBDD : ℕ → List (List ℤ) → BDDInput → ProbComp (List ℤ))
    {inp : BDDInput} (h0 : inp.basisB.numRows = 0) :
    regevPrimalBDDFromPool P dgsCoords poolBDD inp = PMF.pure [] :=
  regevPrimalBDDFromPoolPMF_of_numRows_eq_zero P dgsCoords _ h0

/-- Unconditional `IsHybridQPTOn` certificate for `regevPrimalBDDFromPool`. -/
theorem isHybridQPTOn_regevPrimalBDDFromPool (P : RegevDGSParams) (hP : P.PolyTime)
    {dgsCoords : DGSInput → PMF (List ℤ)}
    {poolBDD : ℕ → List (List ℤ) → BDDInput → ProbComp (List ℤ)}
    (hdgs : IsHybridQPTOn DGSInput.enc (encList encIntBin) dgsCoords)
    (hbdd : IsPPTOn (encProd (encProd encUnary encDGSPool) BDDInput.enc) (encList encIntBin)
      (fun p => poolBDD p.1.1 p.1.2 p.2)) :
    IsHybridQPTOn BDDInput.enc (encList encIntBin)
      (regevPrimalBDDFromPool P dgsCoords poolBDD) :=
  isHybridQPTOn_regevPrimalBDDFromPoolPMF P hP hdgs hbdd.isHybridQPTOn

/-- From `alphaSq < log (2 / (1 / 2) ^ smoothBits) / π` (`1 ≤ smoothBits`), deduce
`√alphaSq < √smoothBits`. -/
theorem sqrt_lt_sqrt_smoothBits {smoothBits : ℕ} {alphaSq : ℚ}
    (hsm : 1 ≤ smoothBits)
    (hα_lt : (alphaSq : ℝ) < Real.log (2 / (1 / 2 : ℝ) ^ smoothBits) / π) :
    √(alphaSq : ℝ) < √(smoothBits : ℝ) := by
  rcases le_or_gt alphaSq 0 with hα | hα
  · rw [Real.sqrt_eq_zero_of_nonpos (Rat.cast_nonpos.mpr hα)]
    exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr hsm)
  have hpow : (2 : ℝ) / (1 / 2 : ℝ) ^ smoothBits = 2 ^ (smoothBits + 1) := by
    rw [one_div, inv_pow, div_inv_eq_mul, mul_comm, ← pow_succ]
  have hlog : Real.log (2 / (1 / 2 : ℝ) ^ smoothBits) = ((smoothBits : ℝ) + 1) * Real.log 2 := by
    rw [hpow, Real.log_pow]
    push_cast
    ring
  have hs1 : (1 : ℝ) ≤ (smoothBits : ℝ) := Nat.one_le_cast.mpr hsm
  have h2log : 2 * Real.log 2 < π := by linarith only [Real.log_two_lt_d9, Real.pi_gt_three]
  have hlt : (alphaSq : ℝ) < (smoothBits : ℝ) := by
    refine hα_lt.trans ((div_lt_iff₀ Real.pi_pos).mpr ?_)
    rw [hlog]
    nlinarith [Real.log_pos one_lt_two]
  exact Real.sqrt_lt_sqrt (Rat.cast_nonneg.mpr hα.le) hlt

/-- Generic finite-parameter primal-lattice `BDD.IsSolution` recovery bound for
`regevPrimalBDDFromPoolPMF` on `intLattice B`, given a `DGS` closeness bound on
`D' = lllColsMatrix (scaledDualBasis B)` and a dual-`BDD` recovery bound for `poolBDD`. -/
-- game-spelling: exempt[ennreal-in-signature] (CloseTo uses ℝ≥0∞; matches RegevReduction)
theorem regevPrimalBDDFromPoolPMF_isSolution_prob_ge (P : RegevDGSParams)
    (dgsCoords : DGSInput → PMF (List ℤ))
    (poolBDD : ℕ → List (List ℤ) → BDDInput → PMF (List ℤ))
    {n smoothBits κ : ℕ} (hsm : n ≤ smoothBits)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (target : List ℚ) (hlen : target.length = n) (distSq : ℚ) (hdistSq : 0 < distSq)
    (hαq : 2 * √(n : ℝ) ≤ √(P.alphaSq κ : ℝ) * (P.q κ : ℝ))
    (hα_lt : (P.alphaSq κ : ℝ) < Real.log (2 / (1 / 2 : ℝ) ^ smoothBits) / π)
    (hsmooth : 2 * √(distSq : ℝ) * √(smoothBits : ℝ) ≤
      √(P.alphaSq κ : ℝ) * minimum (intLattice B))
    (hval : BDD.IsValidInstance (intLattice B) √(distSq : ℝ)
      (WithLp.toLp 2 fun i : Fin n => (target.getD i.val 0 : ℝ)))
    {δ_lwe δ_dgs : ℝ}
    (hdgs :
      let D' := lllColsMatrix (scaledDualBasis B)
      have hD' : D'.det ≠ 0 :=
        abs_ne_zero.mp ((lllColsMatrix_spec (det_scaledDualBasis_ne_zero hB)).2.1 ▸
          abs_ne_zero.mpr (det_scaledDualBasis_ne_zero hB))
      let rSq : ℚ := (B.det : ℚ) ^ 2 * P.alphaSq κ * (P.q κ : ℚ) ^ 2 / (2 * distSq)
      0 < n → (hrSq : 0 < rSq) →
      2 * √(n : ℝ) / √(P.alphaSq κ : ℝ) *
          smoothingParameter (intLattice D') ((1 / 2 : ℝ) ^ smoothBits) ≤ √(rSq : ℝ) →
      CloseTo (dgsCoords ⟨κ, RowTable.ofMatrix D', rSq⟩)
        ((discreteGaussian (intLattice D') √(rSq : ℝ)
            (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hrSq)) 0).map
          fun v => List.ofFn fun j => (intLatticeBasis D' hD').repr v j)
        (ENNReal.ofReal δ_dgs))
    (hbdd :
      let D' := lllColsMatrix (scaledDualBasis B)
      have hD' : D'.det ≠ 0 :=
        abs_ne_zero.mp ((lllColsMatrix_spec (det_scaledDualBasis_ne_zero hB)).2.1 ▸
          abs_ne_zero.mpr (det_scaledDualBasis_ne_zero hB))
      let rSq : ℚ := (B.det : ℚ) ^ 2 * P.alphaSq κ * (P.q κ : ℚ) ^ 2 / (2 * distSq)
      let dDual : ℚ := distSq / (B.det : ℚ) ^ 2
      0 < n → (hrSq : 0 < rSq) →
      √2 * (P.q κ : ℝ) * smoothingParameter (intLattice D') ((1 / 2 : ℝ) ^ smoothBits) ≤
        √(rSq : ℝ) →
      ∀ (t₀ : Fin n → ℚ) (c₀ : Fin n → ℤ),
        ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec D' c₀‖ ≤
          √(P.alphaSq κ : ℝ) * (P.q κ : ℝ) / (√2 * √(rSq : ℝ)) →
        ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec D' c₀‖ ^ 2 ≤ (dDual : ℝ) →
        CloseTo (dgsCoords ⟨κ, RowTable.ofMatrix D', rSq⟩)
          ((discreteGaussian (intLattice D') √(rSq : ℝ)
              (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hrSq)) 0).map
            fun v => List.ofFn fun j => (intLatticeBasis D' hD').repr v j)
          (ENNReal.ofReal δ_dgs) →
        let K := dualLiftRounds (RowTable.ofMatrix D') dDual
        1 - (K : ℝ) * (δ_lwe + (P.m κ : ℝ) *
            (3 * (1 / 2 : ℝ) ^ smoothBits + (δ_dgs + (1 / 2 : ℝ) ^ P.noiseBits κ))) ≤
          ((((PMF.iid (dgsCoords ⟨κ, RowTable.ofMatrix D', rSq⟩)
              (bddPoolSize (P.m κ) (RowTable.ofMatrix D') dDual)).map List.ofFn).bind fun pool =>
            poolBDD κ pool
              ⟨κ, RowTable.ofMatrix D', List.ofFn t₀, dDual⟩).toOuterMeasure
            {List.ofFn c₀}).toReal) :
    let ε : ℝ := (1 / 2 : ℝ) ^ smoothBits
    1 - ((2 * n - 1 : ℕ) : ℝ) *
        (δ_lwe + (P.m κ : ℝ) * (3 * ε + (δ_dgs + (1 / 2 : ℝ) ^ P.noiseBits κ))) ≤
      ((regevPrimalBDDFromPoolPMF P dgsCoords poolBDD ⟨κ, RowTable.ofMatrix B, target, distSq⟩
        ).toOuterMeasure
        {x : List ℤ | BDD.IsSolution (intLattice B) √(distSq : ℝ)
          (WithLp.toLp 2 fun i : Fin n => (target.getD i.val 0 : ℝ))
          (WithLp.toLp 2 fun i : Fin n => (x.getD i.val 0 : ℝ))}).toReal := by
  intro ε
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨x₀, hx₀, hd₀⟩ := hval
    have hsol0 : BDD.IsSolution (intLattice B) √(distSq : ℝ)
        (WithLp.toLp 2 fun i : Fin 0 => (target.getD i.val 0 : ℝ))
        (WithLp.toLp 2 fun i : Fin 0 => (([] : List ℤ).getD i.val 0 : ℝ)) := by
      simpa only [Subsingleton.elim _ x₀] using (⟨hx₀, hd₀⟩ : BDD.IsSolution _ _ _ x₀)
    rw [regevPrimalBDDFromPoolPMF_of_numRows_eq_zero P dgsCoords poolBDD
        (RowTable.numRows_ofMatrix B),
      PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq]
    simpa only [mul_zero, Nat.zero_sub, Nat.cast_zero, zero_mul, sub_zero, hsol0, ↓reduceIte,
      ENNReal.toReal_one] using (le_refl (1 : ℝ))
  have hα0 : 0 < P.alphaSq κ := alphaSq_pos_of_alpha_mul_q_ge hn hαq
  have hq0 : 0 < P.q κ := by
    by_contra hq
    rw [show P.q κ = 0 by omega, Nat.cast_zero, mul_zero] at hαq
    linarith [Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn : (0 : ℝ) < n)]
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa only [finrank_euclideanSpace_fin])
  have hmin : 2 * √(distSq : ℝ) < minimum (intLattice B) := by
    have hlt := mul_lt_mul_of_pos_right (sqrt_lt_sqrt_smoothBits (hn.trans_le hsm) hα_lt)
      (minimum_pos (ne_bot (intLattice B)))
    exact lt_of_mul_lt_mul_right (hsmooth.trans_lt (mul_comm √(smoothBits : ℝ) _ ▸ hlt))
      (Real.sqrt_nonneg _)
  let D' := lllColsMatrix (scaledDualBasis B)
  let rSq : ℚ := (B.det : ℚ) ^ 2 * P.alphaSq κ * (P.q κ : ℚ) ^ 2 / (2 * distSq)
  have hrSq_eq : primalBDDWidthSq (RowTable.ofMatrix B) (P.q κ) (P.alphaSq κ) distSq = rSq := by
    simp [primalBDDWidthSq, detIntTable_ofMatrix, rSq]
  have hη_ok : √2 * (P.q κ : ℝ) * smoothingParameter (intLattice D') ε ≤ √(rSq : ℝ) := by
    simpa only [hrSq_eq] using
      smoothing_lllScaledDual_le_sqrt_primalBDDWidthSq (q := P.q κ) hsm hB hdistSq hsmooth
  have htarget : 2 * √(n : ℝ) / √(P.alphaSq κ : ℝ) * smoothingParameter (intLattice D') ε ≤
      √(rSq : ℝ) :=
    (mul_le_mul_of_nonneg_right
      (((div_le_iff₀ (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hα0))).mpr (by linarith)).trans
        (le_mul_of_one_le_left (Nat.cast_nonneg _) (Real.one_le_sqrt.mpr (by norm_num))))
      (smoothingParameter_nonneg _ _)).trans hη_ok
  have hK_le : (dualLiftRounds (RowTable.ofMatrix D') (distSq / (B.det : ℚ) ^ 2) : ℝ) ≤
      ((2 * n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (dualLiftRounds_lllScaledDual_le hB hmin)
  refine primalBDD_isSolution_prob_ge_of_dual hB hlen hval
    (fun b => ((PMF.iid (dgsCoords ⟨κ, b.basisB,
        primalBDDWidthSq (RowTable.ofMatrix B) (P.q κ) (P.alphaSq κ) distSq⟩)
        (bddPoolSize (P.m κ) b.basisB b.distSq)).map List.ofFn).bind fun pool => poolBDD κ pool b)
    fun t₀ c₀ hnorm_le => ?_
  obtain ⟨hrSq, hdist_ok, hsq_ok⟩ := primalBDD_dual_dist_bounds hB hq0 hα0
    hdistSq (norm_nonneg _) hnorm_le
  rw [hrSq_eq] at hrSq hdist_ok ⊢
  have hb := hbdd hn hrSq hη_ok t₀ c₀ hdist_ok hsq_ok (hdgs hn hrSq htarget)
  have hKpos : (0 : ℝ) < (dualLiftRounds (RowTable.ofMatrix D') (distSq / (B.det : ℚ) ^ 2) : ℝ) :=
    Nat.cast_pos.mpr (by unfold dualLiftRounds; positivity)
  let ν := ((PMF.iid (dgsCoords ⟨κ, RowTable.ofMatrix D', rSq⟩)
      (bddPoolSize (P.m κ) (RowTable.ofMatrix D') (distSq / (B.det : ℚ) ^ 2))).map List.ofFn).bind
    fun pool => poolBDD κ pool ⟨κ, RowTable.ofMatrix D', List.ofFn t₀, distSq / (B.det : ℚ) ^ 2⟩
  have hper0 : 0 ≤ δ_lwe + (P.m κ : ℝ) * (3 * ε + (δ_dgs + (1 / 2 : ℝ) ^ P.noiseBits κ)) := by
    nlinarith [PMF.toOuterMeasure_toReal_add_compl ν {List.ofFn c₀},
      ENNReal.toReal_nonneg (a := ν.toOuterMeasure {List.ofFn c₀}ᶜ)]
  exact le_trans (by nlinarith) hb

/-- Generic finite-parameter primal-lattice `BDD.IsSolution` recovery bound for
`regevPrimalBDDFromPool` on `intLattice B`, given a `DGS` closeness bound on
`D' = lllColsMatrix (scaledDualBasis B)` and a dual-`BDD` recovery bound for `poolBDD`. -/
-- game-spelling: exempt[ennreal-in-signature] (CloseTo uses ℝ≥0∞; matches RegevReduction)
theorem regevPrimalBDDFromPool_isSolution_prob_ge (P : RegevDGSParams)
    (dgsCoords : DGSInput → PMF (List ℤ))
    (poolBDD : ℕ → List (List ℤ) → BDDInput → ProbComp (List ℤ))
    {n smoothBits κ : ℕ} (hsm : n ≤ smoothBits)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (target : List ℚ) (hlen : target.length = n) (distSq : ℚ) (hdistSq : 0 < distSq)
    (hαq : 2 * √(n : ℝ) ≤ √(P.alphaSq κ : ℝ) * (P.q κ : ℝ))
    (hα_lt : (P.alphaSq κ : ℝ) < Real.log (2 / (1 / 2 : ℝ) ^ smoothBits) / π)
    (hsmooth : 2 * √(distSq : ℝ) * √(smoothBits : ℝ) ≤
      √(P.alphaSq κ : ℝ) * minimum (intLattice B))
    (hval : BDD.IsValidInstance (intLattice B) √(distSq : ℝ)
      (WithLp.toLp 2 fun i : Fin n => (target.getD i.val 0 : ℝ)))
    {δ_lwe δ_dgs : ℝ}
    (hdgs :
      let D' := lllColsMatrix (scaledDualBasis B)
      have hD' : D'.det ≠ 0 :=
        abs_ne_zero.mp ((lllColsMatrix_spec (det_scaledDualBasis_ne_zero hB)).2.1 ▸
          abs_ne_zero.mpr (det_scaledDualBasis_ne_zero hB))
      let rSq : ℚ := (B.det : ℚ) ^ 2 * P.alphaSq κ * (P.q κ : ℚ) ^ 2 / (2 * distSq)
      0 < n → (hrSq : 0 < rSq) →
      2 * √(n : ℝ) / √(P.alphaSq κ : ℝ) *
          smoothingParameter (intLattice D') ((1 / 2 : ℝ) ^ smoothBits) ≤ √(rSq : ℝ) →
      CloseTo (dgsCoords ⟨κ, RowTable.ofMatrix D', rSq⟩)
        ((discreteGaussian (intLattice D') √(rSq : ℝ)
            (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hrSq)) 0).map
          fun v => List.ofFn fun j => (intLatticeBasis D' hD').repr v j)
        (ENNReal.ofReal δ_dgs))
    (hbdd :
      let D' := lllColsMatrix (scaledDualBasis B)
      have hD' : D'.det ≠ 0 :=
        abs_ne_zero.mp ((lllColsMatrix_spec (det_scaledDualBasis_ne_zero hB)).2.1 ▸
          abs_ne_zero.mpr (det_scaledDualBasis_ne_zero hB))
      let rSq : ℚ := (B.det : ℚ) ^ 2 * P.alphaSq κ * (P.q κ : ℚ) ^ 2 / (2 * distSq)
      let dDual : ℚ := distSq / (B.det : ℚ) ^ 2
      0 < n → (hrSq : 0 < rSq) →
      √2 * (P.q κ : ℝ) * smoothingParameter (intLattice D') ((1 / 2 : ℝ) ^ smoothBits) ≤
        √(rSq : ℝ) →
      ∀ (t₀ : Fin n → ℚ) (c₀ : Fin n → ℤ),
        ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec D' c₀‖ ≤
          √(P.alphaSq κ : ℝ) * (P.q κ : ℝ) / (√2 * √(rSq : ℝ)) →
        ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec D' c₀‖ ^ 2 ≤ (dDual : ℝ) →
        CloseTo (dgsCoords ⟨κ, RowTable.ofMatrix D', rSq⟩)
          ((discreteGaussian (intLattice D') √(rSq : ℝ)
              (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hrSq)) 0).map
            fun v => List.ofFn fun j => (intLatticeBasis D' hD').repr v j)
          (ENNReal.ofReal δ_dgs) →
        let K := dualLiftRounds (RowTable.ofMatrix D') dDual
        1 - (K : ℝ) * (δ_lwe + (P.m κ : ℝ) *
            (3 * (1 / 2 : ℝ) ^ smoothBits + (δ_dgs + (1 / 2 : ℝ) ^ P.noiseBits κ))) ≤
          ((((PMF.iid (dgsCoords ⟨κ, RowTable.ofMatrix D', rSq⟩)
              (bddPoolSize (P.m κ) (RowTable.ofMatrix D') dDual)).map List.ofFn).bind fun pool =>
            ProbComp.eval (poolBDD κ pool
              ⟨κ, RowTable.ofMatrix D', List.ofFn t₀, dDual⟩)).toOuterMeasure
            {List.ofFn c₀}).toReal) :
    let ε : ℝ := (1 / 2 : ℝ) ^ smoothBits
    1 - ((2 * n - 1 : ℕ) : ℝ) *
        (δ_lwe + (P.m κ : ℝ) * (3 * ε + (δ_dgs + (1 / 2 : ℝ) ^ P.noiseBits κ))) ≤
      ((regevPrimalBDDFromPool P dgsCoords poolBDD ⟨κ, RowTable.ofMatrix B, target, distSq⟩
        ).toOuterMeasure
        {x : List ℤ | BDD.IsSolution (intLattice B) √(distSq : ℝ)
          (WithLp.toLp 2 fun i : Fin n => (target.getD i.val 0 : ℝ))
          (WithLp.toLp 2 fun i : Fin n => (x.getD i.val 0 : ℝ))}).toReal :=
  regevPrimalBDDFromPoolPMF_isSolution_prob_ge P dgsCoords
    (fun κ pool b => ProbComp.eval (poolBDD κ pool b)) hsm B hB target hlen distSq hdistSq hαq
    hα_lt hsmooth hval hdgs hbdd

private theorem regevAsymp_tail_bounds {n U : ℕ} (hU : 1 ≤ U) (hbud : 2 ^ 36 * U ^ 8 ≤ 2 ^ n) :
    (1 / 2 : ℝ) ^ n ≤ 1 / ((2 : ℝ) ^ 36 * (U : ℝ) ^ 8) ∧
    (1 / 2 : ℝ) ^ n ≤ 1 / 32 ∧
    (1 / 2 : ℝ) ^ n ≤ 2 / ((2 : ℝ) ^ 34 * (U : ℝ) ^ 7) := by
  have hn : 36 ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp <|
    (Nat.le_mul_of_pos_right (2 ^ 36) (Nat.one_le_pow 8 U hU)).trans hbud
  have hε_bud : (1 / 2 : ℝ) ^ n ≤ 1 / ((2 : ℝ) ^ 36 * (U : ℝ) ^ 8) := by
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hbud)
  have hε32 : (1 / 2 : ℝ) ^ n ≤ 1 / 32 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 5 ≤ n)).trans (by norm_num)
  have hδ_bud : (1 / 2 : ℝ) ^ n ≤ 2 / ((2 : ℝ) ^ 34 * (U : ℝ) ^ 7) := hε_bud.trans <|
    (one_div_le_one_div_of_le (by positivity) (by
      exact_mod_cast Nat.mul_le_mul (show 2 ^ 34 ≤ 2 ^ 36 by decide)
        (Nat.pow_le_pow_right hU (by decide : 7 ≤ 8)))).trans
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  exact ⟨hε_bud, hε32, hδ_bud⟩

private theorem regevAsymp_gapSVP_bddErr_le {n M U : ℕ} (hU_ge : n * (M + 1) ≤ U) (hU : 1 ≤ U)
    (hbud : 2 ^ 36 * U ^ 8 ≤ 2 ^ n) :
    ((2 * n - 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ n + (M : ℝ) * (3 * (1 / 2 : ℝ) ^ n +
      (regevLLLDGSError n M (34 + 8 * Nat.clog 2 U) (12 + 2 * Nat.clog 2 U)
        (2 ^ 15 * (U * U * U)) ((1 / 2 : ℝ) ^ n) ((1 / 2 : ℝ) ^ n) +
        (1 / 2 : ℝ) ^ (34 + 8 * Nat.clog 2 U)))) ≤ 1 / 32 + 1 / 128 := by
  have hn : 36 ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp <|
    (Nat.le_mul_of_pos_right (2 ^ 36) (Nat.one_le_pow 8 U hU)).trans hbud
  have hU1 : (1 : ℝ) ≤ (U : ℝ) := Nat.one_le_cast.mpr hU
  obtain ⟨hε_bud, -, hδ_bud⟩ := regevAsymp_tail_bounds hU hbud
  have hinner := (regevAsymp_bddInner_le 1 (M := M) (U := U) hU_ge hε_bud hδ_bud).trans
    (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 32) (by
      nlinarith [show (32 : ℝ) ≤ (2 : ℝ) ^ (29 + 2 * 1) by norm_num, one_le_pow₀ hU1 (n := 6)]))
  have hKm : ((2 * n - 1 : ℕ) : ℝ) * (M : ℝ) ≤ 2 * (U : ℝ) := by
    exact_mod_cast (show (2 * n - 1) * M ≤ 2 * U from
      (by nlinarith [Nat.sub_le (2 * n) 1] : (2 * n - 1) * M ≤ 2 * (n * (M + 1))).trans
        (Nat.mul_le_mul_left 2 hU_ge))
  have hKm_dgs : ((2 * n - 1 : ℕ) : ℝ) * (M : ℝ) * regevLLLDGSError n M (34 + 8 * Nat.clog 2 U)
      (12 + 2 * Nat.clog 2 U) (2 ^ 15 * (U * U * U)) ((1 / 2 : ℝ) ^ n) ((1 / 2 : ℝ) ^ n) ≤
      1 / 128 := by
    refine (mul_le_mul hKm (regevAsymp_dgsError_le 1 (M := M) (U := U) (by omega) hU_ge hbud hε_bud
      hδ_bud) (regevLLLDGSError_nonneg ..) (by positivity)).trans ?_
    field_simp [show (U : ℝ) ≠ 0 by positivity]
    norm_num
  have h34 : 32 + 2 * 1 + 8 * Nat.clog 2 U = 34 + 8 * Nat.clog 2 U := by omega
  rw [h34] at hinner
  linarith only [hinner, hKm_dgs]

private theorem regevAsymp_sivp_eps_delta_bounds {n U : ℕ} (hnU : n ≤ U) (hU : 1 ≤ U) :
    1 / ((2 : ℝ) ^ 36 * (U : ℝ) ^ 8) ≤ 1 / 10 ∧
    ((4 * n : ℕ) : ℝ) * (1 / (512 * (U : ℝ))) ≤ 1 / 32 := by
  have hU1 : (1 : ℝ) ≤ (U : ℝ) := Nat.one_le_cast.mpr hU
  refine ⟨one_div_le_one_div_of_le (by norm_num) (by nlinarith [one_le_pow₀ hU1 (n := 8)]), ?_⟩
  have h4 : ((4 * n : ℕ) : ℝ) ≤ 4 * (U : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 4 hnU
  refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans ?_
  field_simp [show (U : ℝ) ≠ 0 by positivity]
  norm_num

/-! ### 5. Shared Solver-Agnostic Asymptotic `PMF`-Level Reduction Cores -/

private theorem regevAsymp_eventually_coords_closeTo {n q M U : ℕ → ℕ} {alphaSq : ℕ → ℚ}
    {Good : ℕ → Prop} {dgsCoords : DGSInput → PMF (List ℤ)}
    (hU_pt : ComputableInPolyTime U encUnary encUnary)
    (hn_grow : ∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ n κ)
    (hα : ∀ᶠ κ in atTop, alphaSq κ ≤ 1)
    (hαq : ∀ᶠ κ in atTop, 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ))
    (hU_ge : ∀ κ, n κ * (M κ + 1) ≤ U κ)
    (hdgs_lll :
      let P := RegevDGSParams.ofBudget q M alphaSq U
      ∀ᶠ κ in atTop, Good κ →
        2 ≤ q κ → 0 < alphaSq κ → alphaSq κ ≤ 1 →
        2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ) →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → (alphaSq κ : ℝ) < Real.log (2 / ε) / π →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (hB : B.det ≠ 0) (w : ℚ) (hw : 0 < w),
          let B' := lllColsMatrix B
          have hB' : B'.det ≠ 0 :=
            abs_ne_zero.mp ((lllColsMatrix_spec hB).2.1 ▸ abs_ne_zero.mpr hB)
          2 * √(n κ : ℝ) / √(alphaSq κ : ℝ) * smoothingParameter (intLattice B') ε ≤ √(w : ℝ) →
          CloseTo (dgsCoords ⟨κ, RowTable.ofMatrix B', w⟩)
            ((discreteGaussian (intLattice B') √(w : ℝ)
                (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hw)) 0).map
              fun v => List.ofFn fun j => (intLatticeBasis B' hB').repr v j)
            (ENNReal.ofReal (regevLLLDGSError (n κ) (P.m κ) (P.noiseBits κ) (P.precBits κ)
              (P.invStepEps κ) ε ((1 / 2 : ℝ) ^ n κ)))) :
    ∀ᶠ κ in atTop, 36 ≤ n κ ∧ 2 ^ 36 * (U κ) ^ 8 ≤ 2 ^ n κ ∧ 2 ≤ q κ ∧ 0 < alphaSq κ ∧
      alphaSq κ ≤ 1 ∧ 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ) ∧
      (Good κ →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / ((2 : ℝ) ^ 36 * (U κ : ℝ) ^ 8) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (hB : B.det ≠ 0) (w : ℚ) (hw : 0 < w),
          let B' := lllColsMatrix B
          have hB' : B'.det ≠ 0 :=
            abs_ne_zero.mp ((lllColsMatrix_spec hB).2.1 ▸ abs_ne_zero.mpr hB)
          2 * √(n κ : ℝ) / √(alphaSq κ : ℝ) * smoothingParameter (intLattice B') ε ≤ √(w : ℝ) →
          CloseTo (dgsCoords ⟨κ, RowTable.ofMatrix B', w⟩)
            ((discreteGaussian (intLattice B') √(w : ℝ)
                (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hw)) 0).map
              fun v => List.ofFn fun j => (intLatticeBasis B' hB').repr v j)
            (ENNReal.ofReal (1 / (512 * (U κ : ℝ))))) := by
  filter_upwards [eventually_budget_le_two_pow 36 hU_pt hn_grow, hα, hαq, hdgs_lll]
    with κ ⟨hn36, hbud⟩ hα1 hαqκ hlll
  have hα0 : 0 < alphaSq κ := alphaSq_pos_of_alpha_mul_q_ge (by omega) hαqκ
  have hq2 : 2 ≤ q κ := two_le_q_of_alpha_mul_q_ge (by omega) hα1 hαqκ
  refine ⟨hn36, hbud, hq2, hα0, hα1, hαqκ, fun hG ε hε0 hε_bud B hB w hw htarget => ?_⟩
  have hU1 : 1 ≤ U κ := (Nat.mul_pos (by omega) (Nat.succ_pos _)).trans_le (hU_ge κ)
  obtain ⟨-, -, hδ_bud⟩ := regevAsymp_tail_bounds hU1 hbud
  have hε32 : ε ≤ 1 / 32 := hε_bud.trans <|
    one_div_le_one_div_of_le (by norm_num)
      (by nlinarith [one_le_pow₀ (Nat.one_le_cast (α := ℝ).mpr hU1) (n := 8)])
  have hcl := hlll hG hq2 hα0 hα1 hαqκ hε0 (by linarith)
    (alphaSq_lt_log_of_le_one hε0 hε32 hα1) B hB w hw htarget
  have herr := regevAsymp_dgsError_le 1 (M := M κ) (by omega) (hU_ge κ) hbud hε_bud hδ_bud
  rw [show (2 : ℝ) ^ (8 + 1) = 512 by norm_num] at herr
  exact hcl.mono (ENNReal.ofReal_le_ofReal herr)

/-- Solver-agnostic asymptotic `IsHybridQPTOn` `DGS` reduction core over any `PMF`-valued
basis-coordinate sampler `dgsCoords` and mapped ambient-vector sampler `dgs`. -/
-- game-spelling: exempt[ennreal-in-signature] (CloseTo uses ℝ≥0∞; matches RegevReduction)
theorem regevAsymp_exists_hybridQPT_dgs {n q M invErr : ℕ → ℕ} {alphaSq : ℕ → ℚ}
    {Good : ℕ → Prop} {dgsCoords dgs : DGSInput → PMF (List ℤ)}
    (hn_pt : ComputableInPolyTime n encUnary encUnary)
    (hM_pt : ComputableInPolyTime M encUnary encUnary)
    (hinvErr_pt : ComputableInPolyTime invErr encUnary encUnary)
    (hn_grow : ∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ n κ)
    (hα : ∀ᶠ κ in atTop, alphaSq κ ≤ 1)
    (hαq : ∀ᶠ κ in atTop, 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ))
    (hdgs_pt : IsHybridQPTOn DGSInput.enc (encList encIntBin) dgs)
    (hdgs_eq : ∀ d, dgs d = (dgsCoords d).map (intTableMulVec d.basisB))
    (hdgs_lll :
      let P := RegevDGSParams.ofBudget q M alphaSq (RegevDGSParams.dgsBudget n M invErr)
      ∀ᶠ κ in atTop, Good κ →
        2 ≤ q κ → 0 < alphaSq κ → alphaSq κ ≤ 1 →
        2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ) →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → (alphaSq κ : ℝ) < Real.log (2 / ε) / π →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (hB : B.det ≠ 0) (w : ℚ) (hw : 0 < w),
          let B' := lllColsMatrix B
          have hB' : B'.det ≠ 0 :=
            abs_ne_zero.mp ((lllColsMatrix_spec hB).2.1 ▸ abs_ne_zero.mpr hB)
          2 * √(n κ : ℝ) / √(alphaSq κ : ℝ) * smoothingParameter (intLattice B') ε ≤ √(w : ℝ) →
          CloseTo (dgsCoords ⟨κ, RowTable.ofMatrix B', w⟩)
            ((discreteGaussian (intLattice B') √(w : ℝ)
                (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hw)) 0).map
              fun v => List.ofFn fun j => (intLatticeBasis B' hB').repr v j)
            (ENNReal.ofReal (regevLLLDGSError (n κ) (P.m κ) (P.noiseBits κ) (P.precBits κ)
              (P.invStepEps κ) ε ((1 / 2 : ℝ) ^ n κ)))) :
    ∃ S : DGSInput → PMF (List ℤ), IsHybridQPTOn DGSInput.enc (encList encIntBin) S ∧
      ∀ᶠ κ in atTop, Good κ →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ), B.det ≠ 0 → ∀ (w : ℚ) (hw : 0 < w),
          2 * √(n κ : ℝ) / √(alphaSq κ : ℝ) *
              smoothingParameter (intLattice B) ((1 / 2 : ℝ) ^ n κ) ≤ √(w : ℝ) →
          CloseTo (S ⟨κ, RowTable.ofMatrix B, w⟩)
            ((discreteGaussian (intLattice B) √(w : ℝ)
                (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hw)) 0).map intLatticeCoords)
            (ENNReal.ofReal (1 / ((invErr κ : ℝ) + 1))) := by
  let U := RegevDGSParams.dgsBudget n M invErr
  have hU_pt := RegevDGSParams.polyTime_dgsBudget hn_pt hM_pt hinvErr_pt
  let prep : DGSInput → DGSInput := fun d => ⟨d.secParam, lllIntTableCols d.basisB, d.widthSq⟩
  have hprep : ComputableInPolyTime prep DGSInput.enc DGSInput.enc := by
    have _ := computableInPolyTime_lllIntTableCols
    polytime [prep]
  refine ⟨fun d => dgs (prep d), hdgs_pt.preprocess hprep, ?_⟩
  have hev := regevAsymp_eventually_coords_closeTo hU_pt hn_grow hα hαq
    (fun _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) hdgs_lll
  filter_upwards [hev] with κ ⟨hn36, hbud, _, _, _, _, hcoords⟩ hG B hB w hw htarget
  obtain ⟨hB'_tbl, hB'_abs, hspan, -, -⟩ := lllColsMatrix_spec hB
  have hB' : (lllColsMatrix B).det ≠ 0 := abs_ne_zero.mp (hB'_abs ▸ abs_ne_zero.mpr hB)
  have hUpos : 0 < U κ :=
    Nat.mul_pos (Nat.mul_pos (by omega) (Nat.succ_pos _)) (Nat.succ_pos _)
  have hε_bud : (1 / 2 : ℝ) ^ n κ ≤ 1 / ((2 : ℝ) ^ 36 * (U κ : ℝ) ^ 8) := by
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hbud)
  have hcl := (hcoords hG (by positivity) hε_bud B hB w hw (hspan.symm ▸ htarget)).map
    (intTableMulVec (RowTable.ofMatrix (lllColsMatrix B)))
  rw [PMF.map_comp, show intTableMulVec (RowTable.ofMatrix (lllColsMatrix B)) ∘
      (fun v : intLattice (lllColsMatrix B) =>
        List.ofFn fun j => (intLatticeBasis (lllColsMatrix B) hB').repr v j) = intLatticeCoords
      from funext fun v => intTableMulVec_repr_eq_intLatticeCoords hB' v] at hcl
  have herr : 1 / (512 * (U κ : ℝ)) ≤ 1 / ((invErr κ : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by
      have hle : ((invErr κ : ℝ) + 1) ≤ (U κ : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left (invErr κ + 1)
          (Nat.mul_pos (by omega) (Nat.succ_pos _))
      linarith)
  rw [show prep ⟨κ, RowTable.ofMatrix B, w⟩ = ⟨κ, RowTable.ofMatrix (lllColsMatrix B), w⟩ by
    simp [prep, hB'_tbl], hdgs_eq,
    ← map_intLatticeCoords_discreteGaussian_eq hspan (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hw))]
  exact hcl.mono (ENNReal.ofReal_le_ofReal herr)

/-- Solver-agnostic asymptotic `IsHybridQPTOn` `SIVP` reduction core over any `PMF`-valued
basis-coordinate sampler `dgsCoords` and mapped ambient-vector sampler `dgs`. -/
-- game-spelling: exempt[ennreal-in-signature] (CloseTo uses ℝ≥0∞; matches RegevReduction)
theorem regevAsymp_exists_hybridQPT_sivp {n q M V : ℕ → ℕ} {alphaSq : ℕ → ℚ} {γ : ℕ → ℝ}
    {Good : ℕ → Prop} {k : ℕ} {C : ℝ} {dgsCoords dgs : DGSInput → PMF (List ℤ)}
    (hn_pt : ComputableInPolyTime n encUnary encUnary)
    (hM_pt : ComputableInPolyTime M encUnary encUnary)
    (hα_pt : ComputableInPolyTime alphaSq encUnary encRat)
    (hn_grow : ∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ n κ)
    (hα : ∀ᶠ κ in atTop, alphaSq κ ≤ 1)
    (hαq : ∀ᶠ κ in atTop, 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ))
    (hC0 : 0 ≤ C) (hkC : 10 * (k : ℝ) ≤ 3 * C ^ 2)
    (harg : ∀ᶠ κ in atTop, 36 ≤ n κ →
      2 * (n κ : ℝ) *
          (1 + 1 / (1 / ((2 : ℝ) ^ 36 * (RegevDGSParams.baseBudget n M κ : ℝ) ^ 8))) ≤
        (V κ : ℝ) ^ k)
    (hγ : ∀ᶠ κ in atTop, C * (n κ : ℝ) * √(Real.log (V κ : ℝ)) ≤ √(alphaSq κ : ℝ) * γ κ)
    (hdgs_pt : IsHybridQPTOn DGSInput.enc (encList encIntBin) dgs)
    (hdgs_eq : ∀ d, dgs d = (dgsCoords d).map (intTableMulVec d.basisB))
    (hdgs_lll :
      let P := RegevDGSParams.ofBudget q M alphaSq (RegevDGSParams.baseBudget n M)
      ∀ᶠ κ in atTop, Good κ →
        2 ≤ q κ → 0 < alphaSq κ → alphaSq κ ≤ 1 →
        2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ) →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → (alphaSq κ : ℝ) < Real.log (2 / ε) / π →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (hB : B.det ≠ 0) (w : ℚ) (hw : 0 < w),
          let B' := lllColsMatrix B
          have hB' : B'.det ≠ 0 :=
            abs_ne_zero.mp ((lllColsMatrix_spec hB).2.1 ▸ abs_ne_zero.mpr hB)
          2 * √(n κ : ℝ) / √(alphaSq κ : ℝ) * smoothingParameter (intLattice B') ε ≤ √(w : ℝ) →
          CloseTo (dgsCoords ⟨κ, RowTable.ofMatrix B', w⟩)
            ((discreteGaussian (intLattice B') √(w : ℝ)
                (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hw)) 0).map
              fun v => List.ofFn fun j => (intLatticeBasis B' hB').repr v j)
            (ENNReal.ofReal (regevLLLDGSError (n κ) (P.m κ) (P.noiseBits κ) (P.precBits κ)
              (P.invStepEps κ) ε ((1 / 2 : ℝ) ^ n κ)))) :
    ∃ A : GIVPInput → PMF IntTable, IsHybridQPTOn GIVPInput.enc IntTable.enc A ∧
      ∀ᶠ κ in atTop, Good κ →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (hB : B.det ≠ 0),
          (2 / 3 : ℝ) ≤ ((A ⟨κ, RowTable.ofMatrix B⟩).toOuterMeasure
            {T | ∃ U : Matrix (Fin (n κ)) (Fin (n κ)) ℤ, T = RowTable.ofMatrix U ∧
              SIVP.IsSolution (γ κ) (intLattice B) (intColCast B U hB)}).toReal := by
  let U := RegevDGSParams.baseBudget n M
  have hU_pt := RegevDGSParams.polyTime_baseBudget hn_pt hM_pt
  have hinv_pt : ComputableInPolyTime (fun κ => 2 ^ 36 * (U κ) ^ 8) encUnary encNat :=
    binary_mul.comp ((const (2 ^ 36)).prod (binary_pow' (unary_to_binary.comp hU_pt) (const 8)))
  refine ⟨fun inp => regevSIVPFromDGS alphaSq dgs (2 ^ 36 * (U inp.secParam) ^ 8) 4 inp,
    isHybridQPTOn_regevSIVPFromDGS hα_pt hdgs_pt hinv_pt (const 4), ?_⟩
  have hev := regevAsymp_eventually_coords_closeTo hU_pt hn_grow hα hαq (fun _ => le_rfl) hdgs_lll
  filter_upwards [hev, harg, hγ] with κ ⟨hn36, _, _, hα0, hα1, _, hcoords⟩ hargκ hγκ hG B hB
  let B' := lllColsMatrix B
  obtain ⟨hB'_tbl, hB'_abs, hspan, -, -⟩ := lllColsMatrix_spec hB
  have hB' : B'.det ≠ 0 := abs_ne_zero.mp (hB'_abs ▸ abs_ne_zero.mpr hB)
  have hU1_nat : 1 ≤ U κ := Nat.mul_pos (by omega) (Nat.succ_pos _)
  set ε : ℝ := 1 / ((2 : ℝ) ^ 36 * (U κ : ℝ) ^ 8)
  have hε0 : 0 < ε := by positivity
  obtain ⟨hε10, h4nδ⟩ := regevAsymp_sivp_eps_delta_bounds
    (Nat.le_mul_of_pos_right (n κ) (Nat.succ_pos _)) hU1_nat
  obtain ⟨hsc_ge, hsc2_fn⟩ := sivp_scaleSq_bounds (n := n κ) hα0
  set δ : ℝ := 1 / (512 * (U κ : ℝ))
  have hinv_ok : 1 ≤ ((2 ^ 36 * (U κ) ^ 8 : ℕ) : ℝ) * ε := by
    simp only [ε, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact (mul_one_div_cancel (by positivity)).ge
  have hbase := sivpGridPMFOfDGS_isSolution_sivp_prob_ge dgs ⌈4 * (n κ : ℚ) / alphaSq κ⌉₊
    (2 ^ 36 * (U κ) ^ 8) 4 κ B' hB' (hsc2_fn (by omega) hα1) hinv_ok hε10 δ.toNNReal
    fun w hw1 hw_lo _ => by
      have hw_pos : 0 < w := Rat.cast_pos.mp (Real.sqrt_pos.mp (lt_of_lt_of_le one_pos hw1))
      have hcl := (hcoords hG hε0 le_rfl B hB w hw_pos
        ((mul_le_mul_of_nonneg_right hsc_ge (smoothingParameter_nonneg _ _)).trans hw_lo)).map
        (intTableMulVec (RowTable.ofMatrix B'))
      rw [PMF.map_comp, show intTableMulVec (RowTable.ofMatrix B') ∘
          (fun v : intLattice B' => List.ofFn fun j => (intLatticeBasis B' hB').repr v j) =
          intLatticeCoords from
            funext fun v => intTableMulVec_repr_eq_intLatticeCoords hB' v] at hcl
      simpa only [hdgs_eq, ENNReal.ofReal, δ] using hcl
  rw [Real.coe_toNNReal δ (by positivity)] at hbase
  have hprob := sivp_prob_ge_of_dgsError (by omega) hα0 hα1 hε0.le hε10 h4nδ
  rw [regevSIVPFromDGS_eq]
  simp only [← hB'_tbl, RowTable.numRows_ofMatrix]
  exact (hprob.trans hbase).trans (PMF.toOuterMeasure_toReal_mono _ fun _ ⟨V, hV, hsol⟩ =>
    ⟨V, hV, sivp_isSolution_of_eq hspan _ _ _ (hsol.mono (sivp_factor_le_of_log_arg_le (by omega)
      hα1 hε0 (hargκ hn36) hC0 hkC hγκ))⟩)

/-- Solver-agnostic asymptotic `IsHybridQPTOn` `GapSVP` reduction core over any `PMF`-valued
primal-`BDD` solver `primalBDD` meeting the `RegevDGSParams.ofBudget` recovery bound. -/
theorem regevAsymp_exists_hybridQPT_gapSVP {n q M : ℕ → ℕ} {alphaSq : ℕ → ℚ} {γ : ℕ → ℝ}
    {Good : ℕ → Prop} {primalBDD : BDDInput → PMF (List ℤ)}
    (hn_pt : ComputableInPolyTime n encUnary encUnary)
    (hM_pt : ComputableInPolyTime M encUnary encUnary)
    (hn_grow : ∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ n κ)
    (hα : ∀ᶠ κ in atTop, alphaSq κ ≤ 1)
    (hαq : ∀ᶠ κ in atTop, 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ))
    (hγ : ∀ᶠ κ in atTop, 16 * (n κ : ℝ) ≤ √(alphaSq κ : ℝ) * γ κ)
    (hprimal_pt : IsHybridQPTOn BDDInput.enc (encList encIntBin) primalBDD)
    (hprimal_prob :
      let P := RegevDGSParams.ofBudget q M alphaSq (RegevDGSParams.baseBudget n M)
      ∀ᶠ κ in atTop, Good κ →
        2 ≤ q κ → 0 < alphaSq κ → alphaSq κ ≤ 1 →
        2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ) →
        (alphaSq κ : ℝ) < Real.log (2 / (1 / 2 : ℝ) ^ n κ) / π →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ), B.det ≠ 0 →
          ∀ (target : List ℚ), target.length = n κ → ∀ (distSq : ℚ), 0 < distSq →
          2 * √(distSq : ℝ) * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * minimum (intLattice B) →
          BDD.IsValidInstance (intLattice B) √(distSq : ℝ)
            (WithLp.toLp 2 fun i : Fin (n κ) => (target.getD i.val 0 : ℝ)) →
          let ε : ℝ := (1 / 2 : ℝ) ^ n κ
          let δ_dgs : ℝ :=
            regevLLLDGSError (n κ) (P.m κ) (P.noiseBits κ) (P.precBits κ) (P.invStepEps κ) ε ε
          1 - ((2 * n κ - 1 : ℕ) : ℝ) *
              (ε + (P.m κ : ℝ) * (3 * ε + (δ_dgs + (1 / 2 : ℝ) ^ P.noiseBits κ))) ≤
            ((primalBDD ⟨κ, RowTable.ofMatrix B, target, distSq⟩).toOuterMeasure
              {x : List ℤ | BDD.IsSolution (intLattice B) √(distSq : ℝ)
                (WithLp.toLp 2 fun i : Fin (n κ) => (target.getD i.val 0 : ℝ))
                (WithLp.toLp 2 fun i : Fin (n κ) => (x.getD i.val 0 : ℝ))}).toReal) :
    ∃ A : GapSVPInput → PMF Bool, IsHybridQPTOn GapSVPInput.enc encBool A ∧
      ∀ᶠ κ in atTop, Good κ →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ), B.det ≠ 0 → ∀ dSq : ℚ, 0 < dSq →
          (2 / 3 : ℝ) ≤ ((A ⟨κ, RowTable.ofMatrix B, dSq⟩).toOuterMeasure
            {b | GapSVP.IsCorrect (γ κ) (intLattice B) √(dSq : ℝ) b}).toReal := by
  let U := RegevDGSParams.baseBudget n M
  have hU_pt := RegevDGSParams.polyTime_baseBudget hn_pt hM_pt
  refine ⟨gapSVPOfBDDPMF primalBDD 4,
    isHybridQPTOn_gapSVPOfBDDPMF hprimal_pt (k := fun _ => 4) (const 4), ?_⟩
  filter_upwards [eventually_budget_le_two_pow 36 hU_pt hn_grow, hα, hαq, hγ, hprimal_prob]
    with κ ⟨hn36, hbud⟩ hα1 hαqκ hγκ hprobκ hG B hB dSq hdSq
  have hα0 : 0 < alphaSq κ := alphaSq_pos_of_alpha_mul_q_ge (by omega) hαqκ
  obtain ⟨hγ_sqrt, hγ1, hγ_sm⟩ := gapSVP_factor_bounds (by omega) hα1 hγκ
  refine GapSVP.isCorrect_prob_ge_of_yes_no hγ1 (by norm_num) (fun hyes => ?_) (fun hno => ?_)
  · have hy := gapSVPOfBDDPMF_yes_prob_ge primalBDD (by omega) 4 κ B hB hdSq hyes
    linarith [show (2 / 3 : ℝ) ≤ 1 - (2 / 3 : ℝ) ^ (4 : ℕ) by norm_num]
  · have hq2 : 2 ≤ q κ := two_le_q_of_alpha_mul_q_ge (by omega) hα1 hαqκ
    have hU1 : 1 ≤ U κ := Nat.mul_pos (by omega) (Nat.succ_pos _)
    obtain ⟨-, hε32, -⟩ := regevAsymp_tail_bounds hU1 hbud
    obtain ⟨hd'_pos, hd'_sqrt, -, hsmooth⟩ := gapSVP_no_primalBDD_bounds hdSq hγ_sqrt hγ_sm hno
    have herr := regevAsymp_gapSVP_bddErr_le (M := M κ) (U := U κ) le_rfl hU1 hbud
    have hno_p := gapSVPOfBDDPMF_no_prob_ge primalBDD 4 κ B hB hdSq hγ_sqrt hno
      (δ_BDD := 1 / 32 + 1 / 128) fun target hlen hval => by
        have hb := hprobκ hG hq2 hα0 hα1 hαqκ (alphaSq_lt_log_of_le_one (by positivity) hε32 hα1)
          B hB target hlen (64 * (n κ : ℚ) * dSq) hd'_pos hsmooth (hd'_sqrt.symm ▸ hval)
        rw [hd'_sqrt] at hb
        exact (sub_le_sub_left herr 1).trans hb
    have h4 : (1 / 4 : ℝ) ^ n κ ≤ 1 / 256 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 4 ≤ n κ)).trans (by norm_num)
    rw [Nat.cast_ofNat] at hno_p
    linarith

end Cslib.Crypto

end
