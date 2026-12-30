/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.SearchToDecision.Quantum
public import CslibFrontier.Crypto.Computational.Lattice.QuantumLatticeHardness
public import CslibFrontier.Crypto.Computational.Lattice.SIVPFromDGS
public import CslibFrontier.Foundations.Probability.Gaussian.RegevSample

import CslibFrontier.Crypto.Computational.Lattice.RegevQuantumOracleReduction

/-!
# Post-Quantum Worst-Case `DGS`, `SIVP`, and `GapSVP` Reductions from Prime Decision-LWE

Independent, unregistered rule-2 intermediate step toward `#23186` (background: [Regev2009]),
composing the post-quantum prime-modulus search-to-decision and good-secret amplification
reductions in `CslibFrontier.Crypto.Computational.LWE.SearchToDecision.Quantum` with the
quantum-oracle single-width `IsHybridQPTOn` worst-case lattice reductions in
`CslibFrontier.Crypto.Computational.Lattice.RegevQuantumOracleReduction`. This module is **not**
registered in `CslibFrontierResults/` and claims no exact theorem-level correspondence with
[Regev2009]; `#23186` remains open.

Without duplicating either upstream layer, this module proves:

1. **Constructive `IsHybridQPTOn` `DGS`, `SIVP_{ω((n / α) √(log κ))}`, and `GapSVP_{O(n / α)}`
   reductions** from:
   * any native uniform quantum `PrimeLWE.QuantumPrimeDecisionLWE` distinguisher
     (`UniformOracleCircuitFamily`, covering unitary `UniformCircuitFamily` and general mid-circuit
     channel `UniformChannelCircuitFamily` distinguishers via `ofCircuitFamily` and
     `toCircuitFamily`) with non-negligible advantage; and
   * any native uniform quantum good-secret distinguisher (`PrimeLWE.quantumGoodSecretSet`)
     achieving inverse-polynomial per-secret advantage on an inverse-polynomial fraction of secrets
     (even with arbitrary sign cancellations across secrets).
2. **Contrapositive post-quantum average-case hardness of `PrimeLWE.QuantumPrimeDecisionLWE`** from
   `WorstCaseQuantumSIVPHard` and `GapSVP.WorstCaseQuantumHard` for unary polynomial-time prime
   moduli `q ≤ poly(κ)`.

## Scope and model boundaries

* **Native uniform quantum LWE distinguishers (`UniformOracleCircuitFamily`, `UniformCircuitFamily`,
  `UniformChannelCircuitFamily`):** Covers zero-XOR-oracle uniform quantum circuits, unitary
  `{H, NOT, CNOT, Toffoli}` circuit families, and general quantum channel families with mid-circuit
  measurement, qubit reset, and classically controlled feed-forward (as well as classical uniform
  strict-PPT distinguishers via `QuantumPrimeDecisionLWE.toPrimeDecisionLWE`). No quantum advice or
  QROM access is included.
* **Hybrid quantum-classical worst-case solvers (`IsHybridQPTOn`, not `BQP`):** The resulting
  `DGS`, `SIVP`, and `GapSVP` algorithms are `noncomputable` `PMF` laws certified by
  `IsHybridQPTOn` (uniform strict oracle-PPT multi-tape Turing machines querying the stateless
  fresh-register `GateCode` measurement oracle), rather than single-circuit `BQP`.
* **Discrete `roundedGaussian` noise (not continuous `Ψ_α`) and unary prime moduli:** All LWE noise
  laws use discrete `roundedGaussian (q κ) √(alphaSq κ : ℝ)` bridged via
  `RegevQuantumOracleReduction` to fine-grid `torusGridGaussian`, and prime moduli satisfy
  `ComputableInPolyTime q encUnary encUnary` (`q ≤ poly(κ)`), inherited from the prime
  search-to-decision reduction in `SearchToDecision.Quantum`.
* **Approximation factors, `DGS` threshold, and rank growth:** All theorems assume super-logarithmic
  rank `n = ω(log κ)` over nonsingular integer bases in `ℤ^{n × n}`, `alphaSq κ ≤ 1`, and
  `2 * √n ≤ √alphaSq * q`, with the `2 * √n` `DGS` width threshold (rather than `√(2 * n)`).
  `GapSVP` holds for explicit `16 * n ≤ √alphaSq * γ` (`O(n / α)`) with no logarithmic loss; `SIVP`
  uses `∀ C : ℝ, ∀ᶠ κ, C * n * √(log (κ + 2)) ≤ √alphaSq * γ` (`SIVP_{ω((n / α) √(log κ))}`).

## Main results

* `Cslib.Crypto.exists_hybridQPT_dgs_of_quantumPrimeDecisionLWE_advantage`,
  `Cslib.Crypto.exists_hybridQPT_sivp_of_quantumPrimeDecisionLWE_advantage`,
  `Cslib.Crypto.exists_hybridQPT_gapSVP_of_quantumPrimeDecisionLWE_advantage`: constructive
  `IsHybridQPTOn` `DGS`, `SIVP_{ω((n / α) √(log κ))}`, and `GapSVP_{O(n / α)}` reductions from a
  non-negligible `UniformOracleCircuitFamily` distinguisher.
* `Cslib.Crypto.exists_hybridQPT_dgs_of_goodFraction_quantumPrimeDecisionLWE`,
  `Cslib.Crypto.exists_hybridQPT_sivp_of_goodFraction_quantumPrimeDecisionLWE`,
  `Cslib.Crypto.exists_hybridQPT_gapSVP_of_goodFraction_quantumPrimeDecisionLWE`: constructive
  `IsHybridQPTOn` `DGS`, `SIVP_{ω((n / α) √(log κ))}`, and `GapSVP_{O(n / α)}` reductions from a
  good-secret quantum distinguisher (`PrimeLWE.quantumGoodSecretSet`).
* `Cslib.Crypto.quantumPrimeDecisionLWE_of_worstCaseQuantumSIVPHard`,
  `Cslib.Crypto.quantumPrimeDecisionLWE_of_gapSVP_worstCaseQuantumHard`: contrapositive
  post-quantum `PrimeLWE.QuantumPrimeDecisionLWE` hardness for unary polynomial-time prime moduli.

## References

Cited only as general background (internal section, definition, theorem, lemma, and page locators
were not separately audited against the primary PDFs and are omitted):

* [A. K. Lenstra, H. W. Lenstra Jr., and L. Lovász, *Factoring polynomials with rational
  coefficients*][LenstraLenstraLovasz1982], via `RegevQuantumOracleReduction`.
* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures*][MicciancioRegev2007], via `RegevQuantumOracleReduction` and `SIVPFromDGS`.
* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and
  Cryptography*][Regev2009].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Cslib.Probability Cslib.Quantum Filter
open ProbabilityTheory Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime ZLattice
open scoped ENNReal NNReal Real

/-! ### 1. Composition Helpers -/

section Helpers

private theorem quantumAvgSearchProb_ge_of_forall_fixedSecret {κ n m q : ℕ} [NeZero q]
    {noise : PMF (ZMod q)} {F : UniformCircuitFamily} {p : ℝ}
    (h : ∀ s : Fin n → ZMod q,
      p ≤ (((PMF.pi fun _ : Fin m => discreteLWESample q s noise).bind fun X =>
        (quantumTorusLWESolverPMF F κ n q 0 m
          (List.ofFn fun i => lweSampleToList (X i))).map fun raw =>
          decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j)) true).toReal) :
    p ≤ (((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s =>
      (PMF.pi fun _ : Fin m => discreteLWESample q s noise).bind fun X =>
        (quantumTorusLWESolverPMF F κ n q 0 m
          (List.ofFn fun i => lweSampleToList (X i))).map fun raw =>
          decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j)) true).toReal := by
  rcases le_or_gt p 0 with hp | _
  · exact hp.trans ENNReal.toReal_nonneg
  · rw [← ENNReal.ofReal_le_iff_le_toReal (PMF.apply_ne_top _ _), PMF.bind_apply]
    calc ENNReal.ofReal p
        = (∑' s : Fin n → ZMod q, PMF.uniformOfFintype (Fin n → ZMod q) s) *
            ENNReal.ofReal p := by rw [PMF.tsum_coe, one_mul]
      _ = ∑' s : Fin n → ZMod q,
            PMF.uniformOfFintype (Fin n → ZMod q) s * ENNReal.ofReal p :=
          ENNReal.tsum_mul_right.symm
      _ ≤ ∑' s : Fin n → ZMod q,
            PMF.uniformOfFintype (Fin n → ZMod q) s *
              ((PMF.pi fun _ : Fin m => discreteLWESample q s noise).bind fun X =>
                (quantumTorusLWESolverPMF F κ n q 0 m
                  (List.ofFn fun i => lweSampleToList (X i))).map fun raw =>
                  decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j)) true := by
          refine tsum_le_tsum fun s => ?_
          gcongr
          rw [ENNReal.ofReal_le_iff_le_toReal (PMF.apply_ne_top _ _)]
          exact h s

private theorem lift_frequently_quantumWorstCaseSearch {A : Type*} {Cert : A → Prop}
    {Q : A → ℕ → Prop} {n q : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (q κ))]
    {noise : (κ : ℕ) → PMF (ZMod (q κ))}
    (hsearch : ∃ M : ℕ → ℕ, ComputableInPolyTime M encUnary encUnary ∧
      ∃ F_search : UniformCircuitFamily,
        ∃ᶠ κ in atTop, ∀ s : Fin (n κ) → ZMod (q κ),
          1 - ((2 : ℝ) ^ (1 : ℕ))⁻¹ ≤
            (((PMF.pi fun _ : Fin (M κ) => discreteLWESample (q κ) s (noise κ)).bind fun X =>
              (quantumTorusLWESolverPMF F_search κ (n κ) (q κ) 0 (M κ)
                (List.ofFn fun i => lweSampleToList (X i))).map fun raw =>
                decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s j)) true).toReal)
    (hcore : ∀ (M : ℕ → ℕ), ComputableInPolyTime M encUnary encUnary →
      ∀ (F_search : UniformCircuitFamily),
      ∃ a : A, Cert a ∧ ∀ᶠ κ in atTop,
        (((2 : ℕ) : ℝ)⁻¹ ≤
          (((PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ))).bind fun s =>
            (PMF.pi fun _ : Fin (M κ) => discreteLWESample (q κ) s (noise κ)).bind fun X =>
              (quantumTorusLWESolverPMF F_search κ (n κ) (q κ) 0 (M κ)
                (List.ofFn fun i => lweSampleToList (X i))).map fun raw =>
                decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s j)) true).toReal) →
        Q a κ) :
    ∃ a : A, Cert a ∧ ∃ᶠ κ in atTop, Q a κ := by
  obtain ⟨M, hM, F_search, hfreq⟩ := hsearch
  obtain ⟨a, ha, hev⟩ := hcore M hM F_search
  refine ⟨a, ha, (hfreq.and_eventually hev).mono fun κ ⟨hwin, haκ⟩ => haκ ?_⟩
  refine quantumAvgSearchProb_ge_of_forall_fixedSecret fun s => ?_
  exact (show ((2 : ℕ) : ℝ)⁻¹ = 1 - ((2 : ℝ) ^ (1 : ℕ))⁻¹ by norm_num).trans_le (hwin s)

private theorem lift_quantumPrimeDecisionLWE_advantage {A : Type*} {Cert : A → Prop}
    {Q : A → ℕ → Prop} {n m q : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (q κ))]
    {noise : (κ : ℕ) → PMF (ZMod (q κ))}
    (hn_pt : ComputableInPolyTime n encUnary encUnary)
    (hq_pt : ComputableInPolyTime q encUnary encUnary)
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (F : UniformOracleCircuitFamily)
    (hnonnegl : ¬ Negligible fun κ => Game.advantage
      (NativeQuantum.distinguishingGame (PrimeLWE.realEnsemble n m q noise) F κ)
      (NativeQuantum.distinguishingGame (PrimeLWE.uniformEnsemble n m q) F κ))
    (hcore : ∀ (M : ℕ → ℕ), ComputableInPolyTime M encUnary encUnary →
      ∀ (F_search : UniformCircuitFamily),
      ∃ a : A, Cert a ∧ ∀ᶠ κ in atTop,
        (((2 : ℕ) : ℝ)⁻¹ ≤
          (((PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ))).bind fun s =>
            (PMF.pi fun _ : Fin (M κ) => discreteLWESample (q κ) s (noise κ)).bind fun X =>
              (quantumTorusLWESolverPMF F_search κ (n κ) (q κ) 0 (M κ)
                (List.ofFn fun i => lweSampleToList (X i))).map fun raw =>
                decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s j)) true).toReal) →
        Q a κ) :
    ∃ a : A, Cert a ∧ ∃ᶠ κ in atTop, Q a κ :=
  lift_frequently_quantumWorstCaseSearch
    (PrimeLWE.exists_quantumWorstCaseSolver_of_nonnegl_advantage n m q (fun _ => 1) noise hn_pt
      hm_pt hq_pt (const 1) F hnonnegl) hcore

private theorem lift_goodFraction_quantumPrimeDecisionLWE {A : Type*} {Cert : A → Prop}
    {Q : A → ℕ → Prop} {n m q : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (q κ))]
    {noise : (κ : ℕ) → PMF (ZMod (q κ))}
    (hn_pt : ComputableInPolyTime n encUnary encUnary)
    (hq_pt : ComputableInPolyTime q encUnary encUnary)
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (F : UniformOracleCircuitFamily)
    {p_gap p_frac : ℕ → ℕ}
    (hp_gap : PolynomiallyBounded p_gap) (hp_gap_pos : ∀ κ, 0 < p_gap κ)
    (hp_frac : PolynomiallyBounded p_frac) (hp_frac_pos : ∀ κ, 0 < p_frac κ)
    (hfreq : ∃ᶠ κ in atTop,
      (p_frac κ : ℝ)⁻¹ ≤
        ((PrimeLWE.quantumGoodSecretSet (n κ) (m κ) (q κ) (noise κ) F κ
            (p_gap κ : ℝ)⁻¹).card : ℝ) / ((q κ : ℝ) ^ (n κ)))
    (hcore : ∀ (M : ℕ → ℕ), ComputableInPolyTime M encUnary encUnary →
      ∀ (F_search : UniformCircuitFamily),
      ∃ a : A, Cert a ∧ ∀ᶠ κ in atTop,
        (((2 : ℕ) : ℝ)⁻¹ ≤
          (((PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ))).bind fun s =>
            (PMF.pi fun _ : Fin (M κ) => discreteLWESample (q κ) s (noise κ)).bind fun X =>
              (quantumTorusLWESolverPMF F_search κ (n κ) (q κ) 0 (M κ)
                (List.ofFn fun i => lweSampleToList (X i))).map fun raw =>
                decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s j)) true).toReal) →
        Q a κ) :
    ∃ a : A, Cert a ∧ ∃ᶠ κ in atTop, Q a κ :=
  lift_frequently_quantumWorstCaseSearch
    (PrimeLWE.exists_quantumWorstCaseSolver_of_nonnegl_goodFraction n m q (fun _ => 1) noise hn_pt
      hm_pt hq_pt (const 1) F hp_gap hp_gap_pos hp_frac hp_frac_pos hfreq) hcore

end Helpers

/-! ### 2. Constructive Hybrid-QPT Reductions from Quantum Decision-LWE Distinguishers -/

section ConstructiveQuantumDecisionReductions

variable {n m q : ℕ → ℕ} {alphaSq : ℕ → ℚ}
  (hn_pt : ComputableInPolyTime n encUnary encUnary)
  (hq_pt : ComputableInPolyTime q encUnary encUnary)
  (hm_pt : ComputableInPolyTime m encUnary encUnary)
  (hα_pt : ComputableInPolyTime alphaSq encUnary encRat)
  (hn_grow : ∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ n κ)
  (hα : ∀ᶠ κ in atTop, alphaSq κ ≤ 1)
  (hαq : ∀ᶠ κ in atTop, 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ))

include hn_pt hq_pt hm_pt hα_pt hn_grow hα hαq

/-- Unregistered rule-2 intermediate step toward `#23186` (background: [Regev2009]): asymptotic
`IsHybridQPTOn` (not `BQP`) `DGS` reduction with `2 * √n` threshold (not `√(2 * n)`) from a native
uniform quantum `PrimeLWE.QuantumPrimeDecisionLWE` distinguisher (`UniformOracleCircuitFamily`)
over discrete `roundedGaussian` noise (not continuous `Ψ_α`) and unary polynomial-time prime moduli
`q ≤ poly(κ)`, accurate within `1 / (invErr κ + 1)` on every full-rank integer lattice at
infinitely many `κ`. -/
-- game-spelling: exempt[ennreal-in-signature] (CloseTo uses ℝ≥0∞; matches RegevReduction)
theorem exists_hybridQPT_dgs_of_quantumPrimeDecisionLWE_advantage [∀ κ, Fact (Nat.Prime (q κ))]
    {invErr : ℕ → ℕ} (hinvErr_pt : ComputableInPolyTime invErr encUnary encUnary)
    (F : UniformOracleCircuitFamily)
    (hnonnegl : ¬ Negligible fun κ => Game.advantage
      (NativeQuantum.distinguishingGame
        (PrimeLWE.realEnsemble n m q fun κ => roundedGaussian (q κ) √(alphaSq κ : ℝ)) F κ)
      (NativeQuantum.distinguishingGame (PrimeLWE.uniformEnsemble n m q) F κ)) :
    ∃ S : DGSInput → PMF (List ℤ), IsHybridQPTOn DGSInput.enc (encList encIntBin) S ∧
      ∃ᶠ κ in atTop,
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (_hB : B.det ≠ 0) (w : ℚ) (hw : 0 < w),
          2 * √(n κ : ℝ) / √(alphaSq κ : ℝ) *
              smoothingParameter (intLattice B) ((1 / 2 : ℝ) ^ n κ) ≤ √(w : ℝ) →
          CloseTo (S ⟨κ, RowTable.ofMatrix B, w⟩)
            ((discreteGaussian (intLattice B) √(w : ℝ)
                (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hw)) 0).map intLatticeCoords)
            (ENNReal.ofReal (1 / ((invErr κ : ℝ) + 1))) :=
  lift_quantumPrimeDecisionLWE_advantage hn_pt hq_pt hm_pt F hnonnegl fun _ hM F_search =>
    exists_hybridQPT_dgs_of_singleWidth_quantumAvgSearchLWE hn_pt (unary_to_binary.comp' hq_pt) hM
      (const 2) hα_pt hn_grow (Eventually.of_forall fun _ => by decide) hα hαq hinvErr_pt F_search

/-- Unregistered rule-2 intermediate step toward `#23186` (background: [Regev2009]): asymptotic
`IsHybridQPTOn` (not `BQP`) `SIVP_{ω((n / α) √(log κ))}` reduction from a native uniform quantum
`PrimeLWE.QuantumPrimeDecisionLWE` distinguisher (`UniformOracleCircuitFamily`) over discrete
`roundedGaussian` noise (not continuous `Ψ_α`) and unary polynomial-time prime moduli
`q ≤ poly(κ)`. -/
theorem exists_hybridQPT_sivp_of_quantumPrimeDecisionLWE_advantage [∀ κ, Fact (Nat.Prime (q κ))]
    {γ : ℕ → ℝ}
    (hγ : ∀ C : ℝ, ∀ᶠ κ in atTop,
      C * (n κ : ℝ) * √(Real.log ((κ : ℝ) + 2)) ≤ √(alphaSq κ : ℝ) * γ κ)
    (F : UniformOracleCircuitFamily)
    (hnonnegl : ¬ Negligible fun κ => Game.advantage
      (NativeQuantum.distinguishingGame
        (PrimeLWE.realEnsemble n m q fun κ => roundedGaussian (q κ) √(alphaSq κ : ℝ)) F κ)
      (NativeQuantum.distinguishingGame (PrimeLWE.uniformEnsemble n m q) F κ)) :
    ∃ A : GIVPInput → PMF IntTable, IsHybridQPTOn GIVPInput.enc IntTable.enc A ∧
      ∃ᶠ κ in atTop,
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (hB : B.det ≠ 0),
          (2 / 3 : ℝ) ≤ ((A ⟨κ, RowTable.ofMatrix B⟩).toOuterMeasure
            {T | ∃ U : Matrix (Fin (n κ)) (Fin (n κ)) ℤ, T = RowTable.ofMatrix U ∧
              SIVP.IsSolution (γ κ) (intLattice B) (intColCast B U hB)}).toReal :=
  lift_quantumPrimeDecisionLWE_advantage hn_pt hq_pt hm_pt F hnonnegl fun _ hM F_search =>
    exists_hybridQPT_sivp_of_singleWidth_quantumAvgSearchLWE hn_pt (unary_to_binary.comp' hq_pt) hM
      (const 2) hα_pt hn_grow (Eventually.of_forall fun _ => by decide) hα hαq
      (eventually_sivp_factor_of_omega hn_pt hM (const 2) hγ) F_search

/-- Unregistered rule-2 intermediate step toward `#23186` (background: [Regev2009]): asymptotic
`IsHybridQPTOn` (not `BQP`) `GapSVP_{O(n / α)}` reduction (with explicit `16 * n ≤ √alphaSq * γ`)
from a native uniform quantum `PrimeLWE.QuantumPrimeDecisionLWE` distinguisher
(`UniformOracleCircuitFamily`) over discrete `roundedGaussian` noise (not continuous `Ψ_α`) and
unary polynomial-time prime moduli `q ≤ poly(κ)`. -/
theorem exists_hybridQPT_gapSVP_of_quantumPrimeDecisionLWE_advantage [∀ κ, Fact (Nat.Prime (q κ))]
    {γ : ℕ → ℝ} (hγ : ∀ᶠ κ in atTop, 16 * (n κ : ℝ) ≤ √(alphaSq κ : ℝ) * γ κ)
    (F : UniformOracleCircuitFamily)
    (hnonnegl : ¬ Negligible fun κ => Game.advantage
      (NativeQuantum.distinguishingGame
        (PrimeLWE.realEnsemble n m q fun κ => roundedGaussian (q κ) √(alphaSq κ : ℝ)) F κ)
      (NativeQuantum.distinguishingGame (PrimeLWE.uniformEnsemble n m q) F κ)) :
    ∃ A : GapSVPInput → PMF Bool, IsHybridQPTOn GapSVPInput.enc encBool A ∧
      ∃ᶠ κ in atTop,
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ), B.det ≠ 0 → ∀ dSq : ℚ, 0 < dSq →
          (2 / 3 : ℝ) ≤ ((A ⟨κ, RowTable.ofMatrix B, dSq⟩).toOuterMeasure
            {b | GapSVP.IsCorrect (γ κ) (intLattice B) √(dSq : ℝ) b}).toReal :=
  lift_quantumPrimeDecisionLWE_advantage hn_pt hq_pt hm_pt F hnonnegl fun _ hM F_search =>
    exists_hybridQPT_gapSVP_of_singleWidth_quantumAvgSearchLWE hn_pt (unary_to_binary.comp' hq_pt)
      hM (const 2) hα_pt hn_grow (Eventually.of_forall fun _ => by decide) hα hαq hγ F_search

/-- Unregistered rule-2 intermediate step toward `#23186` (background: [Regev2009]): asymptotic
`IsHybridQPTOn` (not `BQP`) `DGS` reduction with `2 * √n` threshold (not `√(2 * n)`) from a native
uniform quantum good-secret distinguisher (`PrimeLWE.quantumGoodSecretSet`, handling arbitrary sign
cancellations across secrets) over discrete `roundedGaussian` noise (not continuous `Ψ_α`) and
unary polynomial-time prime moduli `q ≤ poly(κ)`. -/
-- game-spelling: exempt[ennreal-in-signature] (CloseTo uses ℝ≥0∞; matches RegevReduction)
theorem exists_hybridQPT_dgs_of_goodFraction_quantumPrimeDecisionLWE [∀ κ, Fact (Nat.Prime (q κ))]
    {invErr : ℕ → ℕ} (hinvErr_pt : ComputableInPolyTime invErr encUnary encUnary)
    (F : UniformOracleCircuitFamily)
    {p_gap p_frac : ℕ → ℕ}
    (hp_gap : PolynomiallyBounded p_gap) (hp_gap_pos : ∀ κ, 0 < p_gap κ)
    (hp_frac : PolynomiallyBounded p_frac) (hp_frac_pos : ∀ κ, 0 < p_frac κ)
    (hfreq : ∃ᶠ κ in atTop,
      (p_frac κ : ℝ)⁻¹ ≤
        ((PrimeLWE.quantumGoodSecretSet (n κ) (m κ) (q κ) (roundedGaussian (q κ) √(alphaSq κ : ℝ))
            F κ (p_gap κ : ℝ)⁻¹).card : ℝ) / ((q κ : ℝ) ^ (n κ))) :
    ∃ S : DGSInput → PMF (List ℤ), IsHybridQPTOn DGSInput.enc (encList encIntBin) S ∧
      ∃ᶠ κ in atTop,
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (_hB : B.det ≠ 0) (w : ℚ) (hw : 0 < w),
          2 * √(n κ : ℝ) / √(alphaSq κ : ℝ) *
              smoothingParameter (intLattice B) ((1 / 2 : ℝ) ^ n κ) ≤ √(w : ℝ) →
          CloseTo (S ⟨κ, RowTable.ofMatrix B, w⟩)
            ((discreteGaussian (intLattice B) √(w : ℝ)
                (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hw)) 0).map intLatticeCoords)
            (ENNReal.ofReal (1 / ((invErr κ : ℝ) + 1))) :=
  lift_goodFraction_quantumPrimeDecisionLWE hn_pt hq_pt hm_pt F hp_gap hp_gap_pos hp_frac
    hp_frac_pos hfreq fun _ hM F_search =>
      exists_hybridQPT_dgs_of_singleWidth_quantumAvgSearchLWE hn_pt (unary_to_binary.comp' hq_pt)
        hM (const 2) hα_pt hn_grow (Eventually.of_forall fun _ => by decide) hα hαq hinvErr_pt
        F_search

/-- Unregistered rule-2 intermediate step toward `#23186` (background: [Regev2009]): asymptotic
`IsHybridQPTOn` (not `BQP`) `SIVP_{ω((n / α) √(log κ))}` reduction from a native uniform quantum
good-secret distinguisher (`PrimeLWE.quantumGoodSecretSet`) over discrete `roundedGaussian` noise
(not continuous `Ψ_α`) and unary polynomial-time prime moduli `q ≤ poly(κ)`. -/
theorem exists_hybridQPT_sivp_of_goodFraction_quantumPrimeDecisionLWE
    [∀ κ, Fact (Nat.Prime (q κ))] {γ : ℕ → ℝ}
    (hγ : ∀ C : ℝ, ∀ᶠ κ in atTop,
      C * (n κ : ℝ) * √(Real.log ((κ : ℝ) + 2)) ≤ √(alphaSq κ : ℝ) * γ κ)
    (F : UniformOracleCircuitFamily)
    {p_gap p_frac : ℕ → ℕ}
    (hp_gap : PolynomiallyBounded p_gap) (hp_gap_pos : ∀ κ, 0 < p_gap κ)
    (hp_frac : PolynomiallyBounded p_frac) (hp_frac_pos : ∀ κ, 0 < p_frac κ)
    (hfreq : ∃ᶠ κ in atTop,
      (p_frac κ : ℝ)⁻¹ ≤
        ((PrimeLWE.quantumGoodSecretSet (n κ) (m κ) (q κ) (roundedGaussian (q κ) √(alphaSq κ : ℝ))
            F κ (p_gap κ : ℝ)⁻¹).card : ℝ) / ((q κ : ℝ) ^ (n κ))) :
    ∃ A : GIVPInput → PMF IntTable, IsHybridQPTOn GIVPInput.enc IntTable.enc A ∧
      ∃ᶠ κ in atTop,
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (hB : B.det ≠ 0),
          (2 / 3 : ℝ) ≤ ((A ⟨κ, RowTable.ofMatrix B⟩).toOuterMeasure
            {T | ∃ U : Matrix (Fin (n κ)) (Fin (n κ)) ℤ, T = RowTable.ofMatrix U ∧
              SIVP.IsSolution (γ κ) (intLattice B) (intColCast B U hB)}).toReal :=
  lift_goodFraction_quantumPrimeDecisionLWE hn_pt hq_pt hm_pt F hp_gap hp_gap_pos hp_frac
    hp_frac_pos hfreq fun _ hM F_search =>
      exists_hybridQPT_sivp_of_singleWidth_quantumAvgSearchLWE hn_pt (unary_to_binary.comp' hq_pt)
        hM (const 2) hα_pt hn_grow (Eventually.of_forall fun _ => by decide) hα hαq
        (eventually_sivp_factor_of_omega hn_pt hM (const 2) hγ) F_search

/-- Unregistered rule-2 intermediate step toward `#23186` (background: [Regev2009]): asymptotic
`IsHybridQPTOn` (not `BQP`) `GapSVP_{O(n / α)}` reduction (with explicit `16 * n ≤ √alphaSq * γ`)
from a native uniform quantum good-secret distinguisher (`PrimeLWE.quantumGoodSecretSet`) over
discrete `roundedGaussian` noise (not continuous `Ψ_α`) and unary polynomial-time prime moduli
`q ≤ poly(κ)`. -/
theorem exists_hybridQPT_gapSVP_of_goodFraction_quantumPrimeDecisionLWE
    [∀ κ, Fact (Nat.Prime (q κ))] {γ : ℕ → ℝ}
    (hγ : ∀ᶠ κ in atTop, 16 * (n κ : ℝ) ≤ √(alphaSq κ : ℝ) * γ κ)
    (F : UniformOracleCircuitFamily)
    {p_gap p_frac : ℕ → ℕ}
    (hp_gap : PolynomiallyBounded p_gap) (hp_gap_pos : ∀ κ, 0 < p_gap κ)
    (hp_frac : PolynomiallyBounded p_frac) (hp_frac_pos : ∀ κ, 0 < p_frac κ)
    (hfreq : ∃ᶠ κ in atTop,
      (p_frac κ : ℝ)⁻¹ ≤
        ((PrimeLWE.quantumGoodSecretSet (n κ) (m κ) (q κ) (roundedGaussian (q κ) √(alphaSq κ : ℝ))
            F κ (p_gap κ : ℝ)⁻¹).card : ℝ) / ((q κ : ℝ) ^ (n κ))) :
    ∃ A : GapSVPInput → PMF Bool, IsHybridQPTOn GapSVPInput.enc encBool A ∧
      ∃ᶠ κ in atTop,
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ), B.det ≠ 0 → ∀ dSq : ℚ, 0 < dSq →
          (2 / 3 : ℝ) ≤ ((A ⟨κ, RowTable.ofMatrix B, dSq⟩).toOuterMeasure
            {b | GapSVP.IsCorrect (γ κ) (intLattice B) √(dSq : ℝ) b}).toReal :=
  lift_goodFraction_quantumPrimeDecisionLWE hn_pt hq_pt hm_pt F hp_gap hp_gap_pos hp_frac
    hp_frac_pos hfreq fun _ hM F_search =>
      exists_hybridQPT_gapSVP_of_singleWidth_quantumAvgSearchLWE hn_pt
        (unary_to_binary.comp' hq_pt) hM (const 2) hα_pt hn_grow
        (Eventually.of_forall fun _ => by decide) hα hαq hγ F_search

end ConstructiveQuantumDecisionReductions

/-! ### 3. Contrapositive Post-Quantum `QuantumPrimeDecisionLWE` Hardness -/

section ContrapositiveQuantumDecisionHardness

variable {n m q : ℕ → ℕ} {alphaSq : ℕ → ℚ}

/-- Unregistered rule-2 intermediate step toward `#23186` (background: [Regev2009]): contrapositive
post-quantum average-case hardness of `PrimeLWE.QuantumPrimeDecisionLWE` against native uniform
quantum distinguishers (`UniformOracleCircuitFamily`, hence also unitary `UniformCircuitFamily`,
general `UniformChannelCircuitFamily`, and classical strict-PPT distinguishers) over discrete
`roundedGaussian` noise (not continuous `Ψ_α`) and unary polynomial-time prime moduli `q ≤ poly(κ)`,
from `IsHybridQPTOn` (not `BQP`) `WorstCaseQuantumSIVPHard` at `SIVP_{ω((n / α) √(log κ))}` (via
the internal `2 * √n` `DGS` threshold). -/
theorem quantumPrimeDecisionLWE_of_worstCaseQuantumSIVPHard [∀ κ, Fact (Nat.Prime (q κ))]
    {γ : ℕ → ℝ}
    (hn_pt : ComputableInPolyTime n encUnary encUnary)
    (hq_pt : ComputableInPolyTime q encUnary encUnary)
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (hα_pt : ComputableInPolyTime alphaSq encUnary encRat)
    (hn_grow : ∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ n κ)
    (hα : ∀ᶠ κ in atTop, alphaSq κ ≤ 1)
    (hαq : ∀ᶠ κ in atTop, 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ))
    (hγ : ∀ C : ℝ, ∀ᶠ κ in atTop,
      C * (n κ : ℝ) * √(Real.log ((κ : ℝ) + 2)) ≤ √(alphaSq κ : ℝ) * γ κ)
    (hSIVP : WorstCaseQuantumSIVPHard n γ) :
    PrimeLWE.QuantumPrimeDecisionLWE n m q fun κ => roundedGaussian (q κ) √(alphaSq κ : ℝ) := by
  rw [PrimeLWE.quantumPrimeDecisionLWE_iff]
  intro F
  by_contra hnonnegl
  obtain ⟨A, hA, hfreq⟩ := exists_hybridQPT_sivp_of_quantumPrimeDecisionLWE_advantage
    hn_pt hq_pt hm_pt hα_pt hn_grow hα hαq hγ F hnonnegl
  exact hSIVP.2 A hA hfreq

/-- Unregistered rule-2 intermediate step toward `#23186` (background: [Regev2009]): contrapositive
post-quantum average-case hardness of `PrimeLWE.QuantumPrimeDecisionLWE` against native uniform
quantum distinguishers (`UniformOracleCircuitFamily`, hence also unitary `UniformCircuitFamily`,
general `UniformChannelCircuitFamily`, and classical strict-PPT distinguishers) over discrete
`roundedGaussian` noise (not continuous `Ψ_α`) and unary polynomial-time prime moduli `q ≤ poly(κ)`,
from `IsHybridQPTOn` (not `BQP`) `GapSVP.WorstCaseQuantumHard` at explicit `16 * n ≤ √alphaSq * γ`
(`GapSVP_{O(n / α)}`, via the internal `2 * √n` `DGS` threshold). -/
theorem quantumPrimeDecisionLWE_of_gapSVP_worstCaseQuantumHard [∀ κ, Fact (Nat.Prime (q κ))]
    {γ : ℕ → ℝ}
    (hn_pt : ComputableInPolyTime n encUnary encUnary)
    (hq_pt : ComputableInPolyTime q encUnary encUnary)
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (hα_pt : ComputableInPolyTime alphaSq encUnary encRat)
    (hn_grow : ∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ n κ)
    (hα : ∀ᶠ κ in atTop, alphaSq κ ≤ 1)
    (hαq : ∀ᶠ κ in atTop, 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ))
    (hγ : ∀ᶠ κ in atTop, 16 * (n κ : ℝ) ≤ √(alphaSq κ : ℝ) * γ κ)
    (hGap : GapSVP.WorstCaseQuantumHard n γ) :
    PrimeLWE.QuantumPrimeDecisionLWE n m q fun κ => roundedGaussian (q κ) √(alphaSq κ : ℝ) := by
  rw [PrimeLWE.quantumPrimeDecisionLWE_iff]
  intro F
  by_contra hnonnegl
  obtain ⟨A, hA, hfreq⟩ := exists_hybridQPT_gapSVP_of_quantumPrimeDecisionLWE_advantage
    hn_pt hq_pt hm_pt hα_pt hn_grow hα hαq hγ F hnonnegl
  exact hGap.2 A hA hfreq

end ContrapositiveQuantumDecisionHardness

end Cslib.Crypto
