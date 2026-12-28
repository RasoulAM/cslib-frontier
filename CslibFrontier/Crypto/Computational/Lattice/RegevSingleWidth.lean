/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Crypto.Computational.LWE.PrimeModulus
public import CslibFrontier.Crypto.Computational.LWE.WidthSweep
public import CslibFrontier.Crypto.Computational.Lattice.GapSVPHard
public import CslibFrontier.Crypto.Computational.Lattice.SIVPFromDGS

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Crypto.Computational.Lattice.PrimalBDDFromDual
import CslibFrontier.Crypto.Computational.Lattice.QuantumDGSFromLWE
import CslibFrontier.Crypto.Computational.Lattice.TorusQuantumDGS
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.Ring

/-!
# Single-Width Worst-Case `DGS`, `SIVP`, and `GapSVP` Reductions from Search-LWE

Independent, unregistered rule-2 intermediate step toward `#23186` (after [Regev2009]), wiring
the unknown-width search-LWE sweep (`CslibFrontier.Crypto.Computational.LWE.WidthSweep`) through
`TorusQuantumDGS`, `RegevParams`, `SIVPFromDGS`, and `GapSVPFromBDD` to prove constructive
asymptotic `IsHybridQPTOn` reductions for `DGS`, `SIVP_{Õ(n / α)}`, and `GapSVP_{O(n / α)}` from
a single-width `α`, `1 / poly`-success, uniform-secret classical strict-PPT search-LWE solver.
This module is **not** registered in `CslibFrontierResults/` and claims no exact theorem-level
correspondence with [Regev2009].

## Scope and model boundaries

* **Classical strict-PPT solver `W` (not a quantum oracle):** The assumed search-LWE solver `W` is
  a classical uniform strict-PPT algorithm (`IsPPTOn` / `IsPPT encBits`), not a quantum oracle,
  because `QuantumDGSFromLWE` compiles a saved-coin classical `BDD` evaluator reversibly into
  `GateCode`.
* **Hybrid quantum-classical model (`IsHybridQPTOn`, not `BQP`):** The resulting `DGS`, `SIVP`, and
  `GapSVP` algorithms are `noncomputable` `PMF` laws certified by `IsHybridQPTOn` (uniform strict
  oracle-PPT multi-tape Turing machines querying a stateless fresh-register, full
  computational-basis measurement oracle over `GateCode = {H, NOT, CNOT, Toffoli}`), rather than
  single-circuit `BQP`.
* **Discrete fine-grid torus / rounded Gaussian vs. continuous `Ψ_α`:** Covers single-width
  discrete fine-grid torus (`torusGridGaussian q g √alphaSq` on `ZMod (q * 2 ^ g)`),
  rounded-Gaussian (`roundedGaussian q √alphaSq` on `ZMod q`), and word-level
  `PrimeLWE.searchGame` solvers, rather than the continuous torus Gaussian `Ψ_α`. Search-to-
  decision reductions are not treated here.
* **Width threshold (`2 * √n` vs. `√(2 * n)`) and rank growth:** The `DGS` target threshold carries
  `2 * √n` rather than `√(2 * n)`, and the asymptotic theorems assume super-logarithmic rank
  `n = ω(log κ)` over nonsingular integer bases in `ℤ^{n × n}`; the `SIVP` approximation factor
  carries `√(log (n * (m + 1) * (p + 1) + 2))` (`O(√(log n))` when `m, p = poly(n)`).

## Main results

* `Cslib.Crypto.exists_hybridQPT_dgs_of_singleWidth_torusLWE`,
  `Cslib.Crypto.exists_hybridQPT_dgs_of_singleWidth_avgSearchLWE`,
  `Cslib.Crypto.exists_hybridQPT_dgs_of_singleWidth_primeSearchLWE`: asymptotic `IsHybridQPTOn`
  `DGS` reductions from a single-width `1 / poly`-success classical search-LWE solver.
* `Cslib.Crypto.exists_hybridQPT_sivp_of_singleWidth_torusLWE`,
  `Cslib.Crypto.exists_hybridQPT_sivp_of_singleWidth_avgSearchLWE`,
  `Cslib.Crypto.exists_hybridQPT_sivp_of_singleWidth_primeSearchLWE`: asymptotic `IsHybridQPTOn`
  `SIVP_{Õ(n / α)}` reductions from a single-width `1 / poly`-success classical search-LWE solver.
* `Cslib.Crypto.exists_hybridQPT_gapSVP_of_singleWidth_torusLWE`,
  `Cslib.Crypto.exists_hybridQPT_gapSVP_of_singleWidth_avgSearchLWE`,
  `Cslib.Crypto.exists_hybridQPT_gapSVP_of_singleWidth_primeSearchLWE`: asymptotic `IsHybridQPTOn`
  `GapSVP_{O(n / α)}` reductions from a single-width `1 / poly`-success classical search-LWE solver.

## References

Cited only as general background (internal section, theorem, and page locators were not separately
audited against the primary PDFs and are omitted):

* [A. K. Lenstra, H. W. Lenstra Jr., and L. Lovász, *Factoring polynomials with rational
  coefficients*][LenstraLenstraLovasz1982], via `LLLPolyTime` and `PrimalBDDFromDual`.
* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures*][MicciancioRegev2007], via `SIVPFromDGS` and `PrimalBDDFromDual`.
* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and
  Cryptography*][Regev2009].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Algorithms.LatticeReduction Cslib.Crypto.LLL Cslib.Crypto.LWE.TorusGrid
open Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Cslib.Probability Cslib.Probability.PMF
open Cslib.ProbComp Cslib.Quantum Filter Module ProbabilityTheory ZLattice
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators ENNReal NNReal Real _root_.Matrix RealInnerProductSpace
open scoped Matrix.Norms.L2Operator Cslib.Crypto.LWE.TorusGrid
open scoped BDDInput DGSInput GapSVPInput GIVPInput IntTable QAdicLiftInput QuantumDGSInput
open scoped RatTable RegevScheduleInput RegevStepInput RegevStepParams RegevTorusInput

/-! ### 1. Asymptotic Single-Width Reduction Helpers -/

section SingleWidthHelpers

private noncomputable def swSweptSolver (n q g m p : ℕ → ℕ) (alphaSq : ℕ → ℚ)
    (W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)) (κ : ℕ) :
    List (List ℕ × ℕ) → ProbComp (List ℤ) :=
  sweepWidthTorusLWESolver (n κ) (q κ) (g κ) (m κ) (sweepRerandWidth (n κ) (q κ) (p κ)) 10
    (ampTrials (p κ) (n κ)) (sweepGridSteps (m κ) (p κ)) (sweepNoisePrec (m κ) (p κ))
    (alphaSq κ) (W κ)

private theorem sw_asymp_err_bounds {n U : ℕ} (hn : 36 ≤ n) (hU : 1 ≤ U)
    (hbud : 2 ^ 36 * U ^ 8 ≤ 2 ^ n) :
    (1 / 2 : ℝ) ^ n ≤ 1 / ((2 : ℝ) ^ 36 * (U : ℝ) ^ 8) ∧
    (1 / 2 : ℝ) ^ n ≤ 1 / 32 ∧
    (1 / 2 : ℝ) ^ n ≤ 2 / ((2 : ℝ) ^ 34 * (U : ℝ) ^ 7) := by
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

private theorem sw_sivp_arg_le {n m p : ℕ} (hn : 36 ≤ n) :
    let V : ℕ := n * (m + 1) * (p + 1) + 2
    let U : ℕ := n * (sweepTotalSamples m p n + 1)
    2 * (n : ℝ) * (1 + 1 / (1 / ((2 : ℝ) ^ 36 * (U : ℝ) ^ 8))) ≤ (V : ℝ) ^ (57 : ℕ) := by
  intro V U
  rw [one_div_one_div]
  have hmp : 1 ≤ (m + 1) * (p + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos p)
  have hV38 : 38 ≤ V := by dsimp [V]; nlinarith
  have hnV : n ≤ V := by dsimp [V]; nlinarith
  have htr : ampTrials p n ≤ 4 * V := by
    have h1 : 2 * p * (n + 1) ≤ 4 * (n * (p + 1)) := by nlinarith
    have h2 : n * (p + 1) ≤ n * (m + 1) * (p + 1) :=
      Nat.mul_le_mul_right (p + 1) (Nat.le_mul_of_pos_right n (Nat.succ_pos m))
    dsimp [ampTrials, V]; omega
  have htrm : ampTrials p n * m ≤ 4 * V := by dsimp [ampTrials, V]; nlinarith
  have hclog_le : Nat.clog 2 ((sweepGridSteps m p + 1) * ampTrials p n + 1) ≤ 3 * V := by
    have hG : sweepGridSteps m p + 1 ≤ 5 * V := by dsimp [sweepGridSteps, V]; nlinarith
    have hprod : (sweepGridSteps m p + 1) * ampTrials p n + 1 ≤ V ^ 3 := by
      have hmul := Nat.mul_le_mul hG htr
      nlinarith [show V ^ 3 = V * V ^ 2 by ring, Nat.one_le_pow 2 V (by omega),
        show 5 * V * (4 * V) = 20 * V ^ 2 by ring]
    exact (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr <| hprod.trans <|
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3).trans_eq (by rw [← pow_mul, mul_comm])
  have hU_le : U ≤ 81000 * V ^ 2 := by
    have hM_le : sweepTotalSamples m p n + 1 ≤ 81000 * V := by
      dsimp [sweepTotalSamples, sweepVerSamples]; linarith [htrm, hclog_le, hnV, hV38]
    exact (Nat.mul_le_mul hnV hM_le).trans_eq (by ring)
  have hU1 : 1 ≤ 2 ^ 36 * U ^ 8 :=
    Nat.mul_pos (by positivity) (Nat.one_le_pow 8 U (Nat.mul_pos (by omega) (Nat.succ_pos _)))
  exact_mod_cast (show 2 * n * (1 + 2 ^ 36 * U ^ 8) ≤ V ^ 57 from calc
    2 * n * (1 + 2 ^ 36 * U ^ 8) ≤ 2 * V * (2 ^ 37 * U ^ 8) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hnV) (by omega)
    _ = 2 ^ 38 * V * U ^ 8 := by ring
    _ ≤ 38 ^ 8 * V * (38 ^ 4 * V ^ 2) ^ 8 :=
        Nat.mul_le_mul (Nat.mul_le_mul_right V (by decide : 2 ^ 38 ≤ 38 ^ 8))
          (Nat.pow_le_pow_left
            (hU_le.trans (Nat.mul_le_mul_right _ (by decide : 81000 ≤ 38 ^ 4))) 8)
    _ = (38 ^ 8 * (38 ^ 4) ^ 8) * (V * (V ^ 2) ^ 8) := by rw [mul_pow]; ac_rfl
    _ = 38 ^ 40 * V ^ 17 := by
        rw [← pow_mul, ← pow_mul, ← pow_add,
          show V * V ^ (2 * 8) = V ^ 17 from (pow_succ' V 16).symm]
    _ ≤ V ^ 40 * V ^ 17 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hV38 40)
    _ = V ^ 57 := by rw [← pow_add])

private def swBaseU (n m p : ℕ → ℕ) (κ : ℕ) : ℕ :=
  n κ * (sweepTotalSamples (m κ) (p κ) (n κ) + 1)

private theorem pt_swBaseU {n m p : ℕ → ℕ}
    (hn_pt : ComputableInPolyTime n encUnary encUnary)
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (hp_pt : ComputableInPolyTime p encUnary encUnary) :
    ComputableInPolyTime (swBaseU n m p) encUnary encUnary := by
  have _ := computableInPolyTime_sweepTotalSamples hm_pt hp_pt hn_pt
  realize_ppt [swBaseU]

private def swParams (n q m p : ℕ → ℕ) (alphaSq : ℕ → ℚ) (U : ℕ → ℕ) : RegevDGSParams where
  q := q
  m := fun κ => sweepTotalSamples (m κ) (p κ) (n κ)
  alphaSq := alphaSq
  noiseBits := fun κ => 34 + 8 * Nat.clog 2 (U κ)
  precBits := fun κ => 12 + 2 * Nat.clog 2 (U κ)
  invStepEps := fun κ => 2 ^ 15 * (U κ * U κ * U κ)

private theorem swParams_polyTime {n q m p U : ℕ → ℕ} {alphaSq : ℕ → ℚ}
    (hn : ComputableInPolyTime n encUnary encUnary) (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime m encUnary encUnary) (hp : ComputableInPolyTime p encUnary encUnary)
    (hα : ComputableInPolyTime alphaSq encUnary encRat)
    (hU : ComputableInPolyTime U encUnary encUnary) :
    (swParams n q m p alphaSq U).PolyTime := by
  have _ := binary_clog_two.comp (unary_to_binary.comp hU)
  exact ⟨hq, computableInPolyTime_sweepTotalSamples hm hp hn, hα, by realize_ppt [swParams],
    by realize_ppt [swParams], by realize_ppt [swParams]⟩

end SingleWidthHelpers

/-! ### 2. Asymptotic Single-Width `IsHybridQPTOn` `DGS`, `SIVP`, and `GapSVP` Reductions -/

section SingleWidthAsymptotics

attribute [local irreducible] encRat encIntBin encNat encUnary
  sweepGridSteps sweepAddedNoiseSq sweepRerandWidth sweepNoisePrec sweepGridDepth
  sweepVerSamples sweepTotalSamples

private theorem isPPTOn_swSweptSolver {n q g m p : ℕ → ℕ} {alphaSq : ℕ → ℚ}
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hn : ComputableInPolyTime n encUnary encUnary) (hq : ComputableInPolyTime q encUnary encNat)
    (hg : ComputableInPolyTime g encUnary encUnary) (hm : ComputableInPolyTime m encUnary encUnary)
    (hp : ComputableInPolyTime p encUnary encUnary)
    (hα : ComputableInPolyTime alphaSq encUnary encRat)
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun x => W x.1 x.2)) :
    IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin)
      (fun x => swSweptSolver n q g m p alphaSq W x.1 x.2) :=
  isPPTOn_sweepWidthTorusLWESolver hn hq hg hm (computableInPolyTime_sweepRerandWidth hn hq hp)
    (const 10) (computableInPolyTime_ampTrials hp hn) (computableInPolyTime_sweepGridSteps hm hp)
    (computableInPolyTime_sweepNoisePrec hm hp) hα hW

variable {n q m p : ℕ → ℕ} {alphaSq : ℕ → ℚ}

private noncomputable abbrev swTorusAvgProb (n q g m : ℕ) [NeZero q] (alphaSq : ℚ)
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) : ℝ :=
  (((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
    (PMF.pi fun _ : Fin m =>
        torusGridLWESample q g s' (torusGridGaussian q g √(alphaSq : ℝ))).bind fun X =>
      (ProbComp.eval (W (List.ofFn fun i => torusGridSampleToList (X i)))).map fun raw =>
        decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)) true).toReal

section SingleWidthCore

variable {g : ℕ → ℕ}
  (hn_pt : ComputableInPolyTime n encUnary encUnary)
  (hq_pt : ComputableInPolyTime q encUnary encNat)
  (hg_pt : ComputableInPolyTime g encUnary encUnary)
  (hm_pt : ComputableInPolyTime m encUnary encUnary)
  (hp_pt : ComputableInPolyTime p encUnary encUnary)
  (hα_pt : ComputableInPolyTime alphaSq encUnary encRat)
  (W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ))
  (hW_pt : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun x => W x.1 x.2))

include hn_pt hq_pt hg_pt hm_pt hp_pt hα_pt W hW_pt

private theorem sw_eventually_coords_closeTo [∀ κ, NeZero (q κ)] {U : ℕ → ℕ}
    (hU_pt : ComputableInPolyTime U encUnary encUnary)
    (hn_grow : ∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ n κ)
    (hp_pos : ∀ᶠ κ in atTop, 0 < p κ) (hα : ∀ᶠ κ in atTop, alphaSq κ ≤ 1)
    (hαq : ∀ᶠ κ in atTop, 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ))
    (hg_ge : ∀ᶠ κ in atTop, sweepGridDepth (m κ) (p κ) (alphaSq κ) ≤ g κ)
    (hU_ge : ∀ κ, n κ * (sweepTotalSamples (m κ) (p κ) (n κ) + 1) ≤ U κ) :
    let P := swParams n q m p alphaSq U
    let hP := swParams_polyTime hn_pt hq_pt hm_pt hp_pt hα_pt hU_pt
    let hSW := isPPTOn_swSweptSolver hn_pt hq_pt hg_pt hm_pt hp_pt hα_pt hW_pt
    ∀ᶠ κ in atTop, 36 ≤ n κ ∧ 2 ^ 36 * (U κ) ^ 8 ≤ 2 ^ n κ ∧ 2 ≤ q κ ∧ 0 < alphaSq κ ∧
      alphaSq κ ≤ 1 ∧ 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ) ∧
      ((7 / 8 : ℝ) * (p κ : ℝ)⁻¹ ≤ swTorusAvgProb (n κ) (q κ) (g κ) (m κ) (alphaSq κ) (W κ) →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / ((2 : ℝ) ^ 36 * (U κ : ℝ) ^ 8) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (hB : B.det ≠ 0) (w : ℚ) (hw : 0 < w),
          let B' := lllColsMatrix B
          have hB' : B'.det ≠ 0 :=
            abs_ne_zero.mp ((lllColsMatrix_spec hB).2.1 ▸ abs_ne_zero.mpr hB)
          2 * √(n κ : ℝ) / √(alphaSq κ : ℝ) * smoothingParameter (intLattice B') ε ≤ √(w : ℝ) →
          CloseTo (torusDGSCoords P hP hg_pt hSW ⟨κ, RowTable.ofMatrix B', w⟩)
            ((discreteGaussian (intLattice B') √(w : ℝ)
                (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hw)) 0).map
              fun v => List.ofFn fun j => (intLatticeBasis B' hB').repr v j)
            (ENNReal.ofReal (1 / (512 * (U κ : ℝ))))) := by
  intro P hP hSW
  filter_upwards [eventually_budget_le_two_pow 36 hU_pt hn_grow, hp_pos, hα, hαq, hg_ge]
    with κ ⟨hn36, hbud⟩ hpκ hα1 hαqκ hgκ
  have hα0 : 0 < alphaSq κ := alphaSq_pos_of_alpha_mul_q_ge (by omega) hαqκ
  have hq2 : 2 ≤ q κ := two_le_q_of_alpha_mul_q_ge (by omega) hα1 hαqκ
  refine ⟨hn36, hbud, hq2, hα0, hα1, hαqκ, fun hWκ ε hε0 hε_bud B hB w hw htarget => ?_⟩
  have hU1 : 1 ≤ U κ := (Nat.mul_pos (by omega) (Nat.succ_pos _)).trans_le (hU_ge κ)
  obtain ⟨-, -, hδ_bud⟩ := sw_asymp_err_bounds hn36 hU1 hbud
  have hε32 : ε ≤ 1 / 32 := hε_bud.trans <|
    one_div_le_one_div_of_le (by norm_num)
      (by nlinarith [one_le_pow₀ (Nat.one_le_cast (α := ℝ).mpr hU1) (n := 8)])
  have hW_int : letI : NeZero (q κ) := ⟨by omega⟩
      ∀ (s : Fin (n κ) → ZMod (q κ)) (β : ℝ),
        β ∈ Set.Icc (√(alphaSq κ : ℝ) / √2) √(alphaSq κ : ℝ) →
        1 - (1 / 2 : ℝ) ^ n κ ≤ (((PMF.pi fun _ : Fin (sweepTotalSamples (m κ) (p κ) (n κ)) =>
          torusGridLWESample (q κ) (g κ) s (torusGridGaussian (q κ) (g κ) β)).bind fun X =>
          ProbComp.eval (swSweptSolver n q g m p alphaSq W κ
            (List.ofFn fun i => torusGridSampleToList (X i)))).toOuterMeasure
          {raw | ∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s j}).toReal := fun s β hβ =>
    succProb_sweepWidthTorusLWESolver_of_seven_eighths hpκ s hα0 hα1 hgκ le_rfl
      (le_trans (by positivity) hβ.1) hβ.2 (W κ) hWκ
  have hcl := closeTo_torusDGSCoords_lll P hP hg_pt hSW hB hq2 hw hαqκ hε0 (by linarith)
    (alphaSq_lt_log_of_le_one hε0 hε32 hα1) htarget hW_int
  have herr := regevAsymp_dgsError_le 1 (M := P.m κ) (by omega) (hU_ge κ) hbud hε_bud hδ_bud
  rw [show (2 : ℝ) ^ (8 + 1) = 512 by norm_num] at herr
  exact hcl.mono (ENNReal.ofReal_le_ofReal herr)

private theorem exists_hybridQPT_dgs_of_sw_core [∀ κ, NeZero (q κ)] {invErr : ℕ → ℕ}
    (hinvErr_pt : ComputableInPolyTime invErr encUnary encUnary)
    (hn_grow : ∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ n κ)
    (hp_pos : ∀ᶠ κ in atTop, 0 < p κ) (hα : ∀ᶠ κ in atTop, alphaSq κ ≤ 1)
    (hαq : ∀ᶠ κ in atTop, 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ))
    (hg_ge : ∀ᶠ κ in atTop, sweepGridDepth (m κ) (p κ) (alphaSq κ) ≤ g κ) :
    ∃ S : DGSInput → PMF (List ℤ), IsHybridQPTOn DGSInput.enc (encList encIntBin) S ∧
      ∀ᶠ κ in atTop,
        ((7 / 8 : ℝ) * (p κ : ℝ)⁻¹ ≤ swTorusAvgProb (n κ) (q κ) (g κ) (m κ) (alphaSq κ) (W κ)) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (_hB : B.det ≠ 0) (w : ℚ) (hw : 0 < w),
          2 * √(n κ : ℝ) / √(alphaSq κ : ℝ) *
              smoothingParameter (intLattice B) ((1 / 2 : ℝ) ^ n κ) ≤ √(w : ℝ) →
          CloseTo (S ⟨κ, RowTable.ofMatrix B, w⟩)
            ((discreteGaussian (intLattice B) √(w : ℝ)
                (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hw)) 0).map intLatticeCoords)
            (ENNReal.ofReal (1 / ((invErr κ : ℝ) + 1))) := by
  let U : ℕ → ℕ := fun κ => n κ * (sweepTotalSamples (m κ) (p κ) (n κ) + 1) * (invErr κ + 1)
  have _ := computableInPolyTime_sweepTotalSamples hm_pt hp_pt hn_pt
  have hU_pt : ComputableInPolyTime U encUnary encUnary := by realize_ppt [U]
  let P := swParams n q m p alphaSq U
  have hP := swParams_polyTime hn_pt hq_pt hm_pt hp_pt hα_pt hU_pt
  have hSW := isPPTOn_swSweptSolver hn_pt hq_pt hg_pt hm_pt hp_pt hα_pt hW_pt
  let prep : DGSInput → DGSInput := fun d => ⟨d.secParam, lllIntTableCols d.basisB, d.widthSq⟩
  have hprep : ComputableInPolyTime prep DGSInput.enc DGSInput.enc := by
    have hid := id' (encIn := DGSInput.enc)
    exact DGSInput.enc_mk_polyTime (DGSInput.enc_secParam_polyTime hid)
      (computableInPolyTime_lllIntTableCols.comp (DGSInput.enc_basisB_polyTime hid))
      (DGSInput.enc_widthSq_polyTime hid)
  refine ⟨fun d => torusDGS P hP hg_pt hSW (prep d),
    (isHybridQPTOn_torusDGS P hP hg_pt hSW).preprocess hprep, ?_⟩
  have hev := sw_eventually_coords_closeTo hn_pt hq_pt hg_pt hm_pt hp_pt hα_pt W hW_pt hU_pt
    hn_grow hp_pos hα hαq hg_ge (fun κ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  filter_upwards [hev] with κ ⟨hn36, hbud, _, _, _, _, hcoords⟩ hWκ B hB w hw htarget
  obtain ⟨hB'_tbl, hB'_abs, hspan, -, -⟩ := lllColsMatrix_spec hB
  have hB' : (lllColsMatrix B).det ≠ 0 := abs_ne_zero.mp (hB'_abs ▸ abs_ne_zero.mpr hB)
  have hε_bud : (1 / 2 : ℝ) ^ n κ ≤ 1 / ((2 : ℝ) ^ 36 * (U κ : ℝ) ^ 8) := by
    rw [one_div_pow]; exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hbud)
  have hcl := (hcoords hWκ (by positivity) hε_bud B hB w hw (hspan.symm ▸ htarget)).map
    (intTableMulVec (RowTable.ofMatrix (lllColsMatrix B)))
  have hcomp : intTableMulVec (RowTable.ofMatrix (lllColsMatrix B)) ∘
      (fun v : intLattice (lllColsMatrix B) =>
        List.ofFn fun j => (intLatticeBasis (lllColsMatrix B) hB').repr v j) =
      intLatticeCoords := funext fun v => intTableMulVec_repr_eq_intLatticeCoords hB' v
  rw [PMF.map_comp, hcomp] at hcl
  have herr3 : 1 / (512 * (U κ : ℝ)) ≤ 1 / ((invErr κ : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by
      have hle : ((invErr κ : ℝ) + 1) ≤ (U κ : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left (invErr κ + 1)
          (Nat.mul_pos (by omega) (Nat.succ_pos _))
      linarith)
  rw [show prep ⟨κ, RowTable.ofMatrix B, w⟩ = ⟨κ, RowTable.ofMatrix (lllColsMatrix B), w⟩ by
    simp [prep, hB'_tbl], torusDGS_eq_map,
    ← map_intLatticeCoords_discreteGaussian_eq hspan (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hw))]
  exact hcl.mono (ENNReal.ofReal_le_ofReal herr3)

private theorem exists_hybridQPT_sivp_of_sw_core [∀ κ, NeZero (q κ)] {γ : ℕ → ℝ}
    (hn_grow : ∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ n κ)
    (hp_pos : ∀ᶠ κ in atTop, 0 < p κ) (hα : ∀ᶠ κ in atTop, alphaSq κ ≤ 1)
    (hαq : ∀ᶠ κ in atTop, 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ))
    (hg_ge : ∀ᶠ κ in atTop, sweepGridDepth (m κ) (p κ) (alphaSq κ) ≤ g κ)
    (hγ : ∀ᶠ κ in atTop,
      16 * (n κ : ℝ) * √(Real.log ((n κ * (m κ + 1) * (p κ + 1) + 2 : ℕ) : ℝ)) ≤
        √(alphaSq κ : ℝ) * γ κ) :
    ∃ A : GIVPInput → PMF IntTable, IsHybridQPTOn GIVPInput.enc IntTable.enc A ∧
      ∀ᶠ κ in atTop,
        ((7 / 8 : ℝ) * (p κ : ℝ)⁻¹ ≤ swTorusAvgProb (n κ) (q κ) (g κ) (m κ) (alphaSq κ) (W κ)) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (hB : B.det ≠ 0),
          (2 / 3 : ℝ) ≤ ((A ⟨κ, RowTable.ofMatrix B⟩).toOuterMeasure
            {T | ∃ U : Matrix (Fin (n κ)) (Fin (n κ)) ℤ, T = RowTable.ofMatrix U ∧
              SIVP.IsSolution (γ κ) (intLattice B) (intColCast B U hB)}).toReal := by
  have hU_pt := pt_swBaseU hn_pt hm_pt hp_pt
  let P := swParams n q m p alphaSq (swBaseU n m p)
  have hP := swParams_polyTime hn_pt hq_pt hm_pt hp_pt hα_pt hU_pt
  have hSW := isPPTOn_swSweptSolver hn_pt hq_pt hg_pt hm_pt hp_pt hα_pt hW_pt
  have _ := unary_to_binary.comp hU_pt
  have hinv_pt :
      ComputableInPolyTime (fun κ => 2 ^ 36 * (swBaseU n m p κ) ^ 8) encUnary encNat := by
    realize_ppt
  refine ⟨fun inp => torusSIVPFromLWE P hP hg_pt hSW (2 ^ 36 * (swBaseU n m p inp.secParam) ^ 8)
      4 inp, isHybridQPTOn_torusSIVPFromLWE P hP hg_pt hSW hinv_pt (const 4), ?_⟩
  filter_upwards [sw_eventually_coords_closeTo hn_pt hq_pt hg_pt hm_pt hp_pt hα_pt W hW_pt hU_pt
    hn_grow hp_pos hα hαq hg_ge (fun _ => le_rfl), hγ]
    with κ ⟨hn36, hbud, _, hα0, hα1, _, hcoords⟩ hγκ hWκ B hB
  let B' := lllColsMatrix B
  obtain ⟨hB'_tbl, hB'_abs, hspan, -, -⟩ := lllColsMatrix_spec hB
  have hB' : B'.det ≠ 0 := abs_ne_zero.mp (hB'_abs ▸ abs_ne_zero.mpr hB)
  have hU1 : (1 : ℝ) ≤ (swBaseU n m p κ : ℝ) :=
    Nat.one_le_cast.mpr (by dsimp [swBaseU]; nlinarith)
  set ε : ℝ := 1 / ((2 : ℝ) ^ 36 * (swBaseU n m p κ : ℝ) ^ 8)
  have hε0 : 0 < ε := by positivity
  have hε10 : ε ≤ 1 / 10 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith [one_le_pow₀ hU1 (n := 8)])
  have hinv_ok : 1 ≤ ((2 ^ 36 * (swBaseU n m p κ) ^ 8 : ℕ) : ℝ) * ε := by
    simp only [ε, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact (mul_one_div_cancel (by positivity)).ge
  set scaleSq : ℕ := ⌈4 * (n κ : ℚ) / alphaSq κ⌉₊
  obtain ⟨hsc_ge, hsc2_fn⟩ := sivp_scaleSq_bounds (n := n κ) hα0
  set δ : ℝ := 1 / (512 * (swBaseU n m p κ : ℝ))
  have hbase := sivpGridPMFOfDGS_isSolution_sivp_prob_ge (torusDGS P hP hg_pt hSW) scaleSq
    (2 ^ 36 * (swBaseU n m p κ) ^ 8) 4 κ B' hB' (hsc2_fn (by omega) hα1) hinv_ok hε10 δ.toNNReal
    fun w hw1 hw_lo _ => by
      have hw_pos : 0 < w := Rat.cast_pos.mp (Real.sqrt_pos.mp (lt_of_lt_of_le one_pos hw1))
      have hcl := (hcoords hWκ hε0 le_rfl B hB w hw_pos
        ((mul_le_mul_of_nonneg_right hsc_ge (smoothingParameter_nonneg _ _)).trans hw_lo)).map
        (intTableMulVec (RowTable.ofMatrix B'))
      rw [PMF.map_comp, show intTableMulVec (RowTable.ofMatrix B') ∘
        (fun v : intLattice B' => List.ofFn fun j => (intLatticeBasis B' hB').repr v j) =
        intLatticeCoords from funext fun v => intTableMulVec_repr_eq_intLatticeCoords hB' v] at hcl
      simpa only [torusDGS_eq_map, ENNReal.ofReal, δ] using hcl
  rw [Real.coe_toNNReal δ (by positivity)] at hbase
  have h4nδ : ((4 * n κ : ℕ) : ℝ) * δ ≤ 1 / 32 := by
    have h4 : ((4 * n κ : ℕ) : ℝ) ≤ 4 * (swBaseU n m p κ : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans ?_
    dsimp only [δ]
    field_simp [show (swBaseU n m p κ : ℝ) ≠ 0 by positivity]
    norm_num
  have hprob := sivp_prob_ge_of_dgsError (by omega) hα0 hα1 hε0.le hε10 h4nδ
  rw [torusSIVPFromLWE_eq]
  simp only [← hB'_tbl, RowTable.numRows_ofMatrix]
  exact (hprob.trans hbase).trans (toOuterMeasure_toReal_mono _ fun _ ⟨V, hV, hsol⟩ =>
    ⟨V, hV, sivp_isSolution_of_eq hspan _ _ _ (hsol.mono (sivp_factor_le_of_log_arg_le (by omega)
      hα1 hε0 (sw_sivp_arg_le hn36) (by norm_num) (by norm_num) hγκ))⟩)

private theorem exists_hybridQPT_gapSVP_of_sw_core [∀ κ, NeZero (q κ)] {γ : ℕ → ℝ}
    (hn_grow : ∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ n κ)
    (hp_pos : ∀ᶠ κ in atTop, 0 < p κ) (hα : ∀ᶠ κ in atTop, alphaSq κ ≤ 1)
    (hαq : ∀ᶠ κ in atTop, 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ))
    (hg_ge : ∀ᶠ κ in atTop, sweepGridDepth (m κ) (p κ) (alphaSq κ) ≤ g κ)
    (hγ : ∀ᶠ κ in atTop, 16 * (n κ : ℝ) ≤ √(alphaSq κ : ℝ) * γ κ) :
    ∃ A : GapSVPInput → PMF Bool, IsHybridQPTOn GapSVPInput.enc encBool A ∧
      ∀ᶠ κ in atTop,
        ((7 / 8 : ℝ) * (p κ : ℝ)⁻¹ ≤ swTorusAvgProb (n κ) (q κ) (g κ) (m κ) (alphaSq κ) (W κ)) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ), B.det ≠ 0 → ∀ dSq : ℚ, 0 < dSq →
          (2 / 3 : ℝ) ≤ ((A ⟨κ, RowTable.ofMatrix B, dSq⟩).toOuterMeasure
            {b | GapSVP.IsCorrect (γ κ) (intLattice B) √(dSq : ℝ) b}).toReal := by
  let P := swParams n q m p alphaSq (swBaseU n m p)
  have hU_pt := pt_swBaseU hn_pt hm_pt hp_pt
  have hP := swParams_polyTime hn_pt hq_pt hm_pt hp_pt hα_pt hU_pt
  have hSW := isPPTOn_swSweptSolver hn_pt hq_pt hg_pt hm_pt hp_pt hα_pt hW_pt
  refine ⟨gapSVPOfBDDPMF (torusPrimalBDDFromLWE P hP hg_pt hSW) 4,
    isHybridQPTOn_gapSVPOfBDDPMF (isHybridQPTOn_torusPrimalBDDFromLWE P hP hg_pt hSW)
      (k := fun _ => 4) (const 4), ?_⟩
  filter_upwards [eventually_budget_le_two_pow 36 hU_pt hn_grow, hp_pos, hα, hαq, hg_ge, hγ]
    with κ ⟨hn36, hbud⟩ hpκ hα1 hαqκ hgκ hγκ hWκ B hB dSq hdSq
  have hα0 : 0 < alphaSq κ := alphaSq_pos_of_alpha_mul_q_ge (by omega) hαqκ
  obtain ⟨hγ_sqrt, hγ1, hγ_sm⟩ := gapSVP_factor_bounds (by omega) hα1 hγκ
  refine GapSVP.isCorrect_prob_ge_of_yes_no hγ1 (by norm_num) (fun hyes => ?_) (fun hno => ?_)
  · have hy := gapSVPOfBDDPMF_yes_prob_ge (torusPrimalBDDFromLWE P hP hg_pt hSW) (by omega) 4 κ
      B hB hdSq hyes
    linarith [show (2 / 3 : ℝ) ≤ 1 - (2 / 3 : ℝ) ^ (4 : ℕ) by norm_num]
  · set U := swBaseU n m p κ
    have hq2 : 2 ≤ q κ := two_le_q_of_alpha_mul_q_ge (by omega) hα1 hαqκ
    have hU1_nat : 1 ≤ U := Nat.mul_pos (by omega) (Nat.succ_pos _)
    have hU1 : (1 : ℝ) ≤ (U : ℝ) := Nat.one_le_cast.mpr hU1_nat
    obtain ⟨hε_bud, hε32, hδ_bud⟩ := sw_asymp_err_bounds hn36 hU1_nat hbud
    obtain ⟨hd'_pos, hd'_sqrt, -, hsmooth⟩ := gapSVP_no_primalBDD_bounds hdSq hγ_sqrt hγ_sm hno
    have hinner := (regevAsymp_bddInner_le 1 (M := P.m κ) (U := U) le_rfl hε_bud hδ_bud).trans
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 32)
        (by nlinarith [show (32 : ℝ) ≤ (2 : ℝ) ^ (29 + 2 * 1) by norm_num,
          one_le_pow₀ hU1 (n := 6)]))
    have hdgs := regevAsymp_dgsError_le 1 (M := P.m κ) (U := U) (by omega) le_rfl hbud hε_bud hδ_bud
    have hKm_dgs : ((2 * n κ - 1 : ℕ) : ℝ) * (P.m κ : ℝ) * regevLLLDGSError (n κ) (P.m κ)
        (P.noiseBits κ) (P.precBits κ) (P.invStepEps κ) ((1 / 2 : ℝ) ^ n κ)
        ((1 / 2 : ℝ) ^ n κ) ≤ 1 / 128 := by
      have hKm : ((2 * n κ - 1 : ℕ) : ℝ) * (P.m κ : ℝ) ≤ 2 * (U : ℝ) := by
        exact_mod_cast (show (2 * n κ - 1) * P.m κ ≤ 2 * (n κ * (P.m κ + 1)) by
          nlinarith [Nat.sub_le (2 * n κ) 1])
      refine (mul_le_mul hKm hdgs (regevLLLDGSError_nonneg ..) (by positivity)).trans ?_
      field_simp [show (U : ℝ) ≠ 0 by positivity]; norm_num
    have hno_p := gapSVPOfBDDPMF_no_prob_ge (torusPrimalBDDFromLWE P hP hg_pt hSW) 4 κ B hB hdSq
      hγ_sqrt hno (δ_BDD := 1 / 32 + 1 / 128) fun target hlen hval => by
        have : NeZero (P.q κ) := inferInstanceAs (NeZero (q κ))
        have hb := torusPrimalBDDFromLWE_isSolution_prob_ge P hP hg_pt hSW le_rfl hq2 B hB target
          hlen (64 * (n κ : ℚ) * dSq) hd'_pos hαqκ (alphaSq_lt_log_of_le_one (by positivity) hε32
          hα1) hsmooth (hd'_sqrt.symm ▸ hval) (δ_lwe := (1 / 2 : ℝ) ^ n κ)
          (fun s β hβ => succProb_sweepWidthTorusLWESolver_of_seven_eighths hpκ s hα0 hα1 hgκ le_rfl
            (le_trans (by positivity) hβ.1) hβ.2 (W κ) hWκ)
        rw [hd'_sqrt] at hb
        refine le_trans ?_ hb
        change _ ≤ 1 - ((2 * n κ - 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ n κ + (P.m κ : ℝ) *
          (3 * (1 / 2 : ℝ) ^ n κ + (regevLLLDGSError (n κ) (P.m κ) (P.noiseBits κ) (P.precBits κ)
            (P.invStepEps κ) ((1 / 2 : ℝ) ^ n κ) ((1 / 2 : ℝ) ^ n κ) +
            (1 / 2 : ℝ) ^ (32 + 2 * 1 + 8 * Nat.clog 2 U))))
        linarith only [hinner, hKm_dgs]
    have h4 : (1 / 4 : ℝ) ^ n κ ≤ 1 / 256 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 4 ≤ n κ)).trans (by norm_num)
    rw [Nat.cast_ofNat] at hno_p; linarith

end SingleWidthCore

private theorem sw_lift_torus {A : Type*} {Cert : A → Prop} [∀ κ, NeZero (q κ)] {g : ℕ → ℕ}
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)} {Q : A → ℕ → Prop}
    (h : ∃ a : A, Cert a ∧ ∀ᶠ κ in atTop,
      ((7 / 8 : ℝ) * (p κ : ℝ)⁻¹ ≤ swTorusAvgProb (n κ) (q κ) (g κ) (m κ) (alphaSq κ) (W κ)) →
      Q a κ) :
    ∃ a : A, Cert a ∧ ∀ᶠ κ in atTop,
      ((p κ : ℝ)⁻¹ ≤ swTorusAvgProb (n κ) (q κ) (g κ) (m κ) (alphaSq κ) (W κ)) → Q a κ :=
  let ⟨a, ha, hev⟩ := h
  ⟨a, ha, hev.mono fun _ hκ hWκ => hκ <|
    (mul_le_of_le_one_left (inv_nonneg.mpr (Nat.cast_nonneg _)) (by norm_num)).trans hWκ⟩

private theorem sw_lift_avg {A : Type*} {Cert : A → Prop} [∀ κ, NeZero (q κ)] {Q : A → ℕ → Prop}
    (hq_pt : ComputableInPolyTime q encUnary encNat)
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (hp_pt : ComputableInPolyTime p encUnary encUnary)
    (hα_pt : ComputableInPolyTime alphaSq encUnary encRat)
    (hn_grow : ∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ n κ)
    (hp_pos : ∀ᶠ κ in atTop, 0 < p κ)
    (hαq : ∀ᶠ κ in atTop, 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ))
    (W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW_pt : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun x => W x.1 x.2))
    (hcore : ∀ (g : ℕ → ℕ), ComputableInPolyTime g encUnary encUnary →
      ∀ (W' : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)),
      IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun x => W' x.1 x.2) →
      (∀ᶠ κ in atTop, sweepGridDepth (m κ) (p κ) (alphaSq κ) ≤ g κ) →
      ∃ a : A, Cert a ∧ ∀ᶠ κ in atTop,
        ((7 / 8 : ℝ) * (p κ : ℝ)⁻¹ ≤ swTorusAvgProb (n κ) (q κ) (g κ) (m κ) (alphaSq κ) (W' κ)) →
        Q a κ) :
    ∃ a : A, Cert a ∧ ∀ᶠ κ in atTop,
      ((p κ : ℝ)⁻¹ ≤
        (((PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ))).bind fun s' =>
          (PMF.pi fun _ : Fin (m κ) =>
              discreteLWESample (q κ) s' (roundedGaussian (q κ) √(alphaSq κ : ℝ))).bind fun X =>
            (ProbComp.eval (W κ (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
              decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s' j)) true).toReal) →
      Q a κ := by
  have hg_pt := computableInPolyTime_sweepGridDepth hm_pt hp_pt hα_pt
  obtain ⟨a, ha, hev⟩ := hcore (fun κ => sweepGridDepth (m κ) (p κ) (alphaSq κ)) hg_pt
    (fun κ => discretizeTorusSolver (q κ) (sweepGridDepth (m κ) (p κ) (alphaSq κ)) (W κ))
    (isPPTOn_discretizeTorusSolver hq_pt hg_pt hW_pt) (Eventually.of_forall fun _ => le_rfl)
  refine ⟨a, ha, ?_⟩
  filter_upwards [hev, hp_pos, hαq, hn_grow 1, eventually_ge_atTop 1] with κ hκ hpκ hαqκ hn1 hκ1 hWκ
  have hlog1 : 1 ≤ Nat.log 2 (κ + 1) := Nat.le_log_of_pow_le Nat.one_lt_two (by omega)
  exact hκ (succProb_discretizeTorusSolver_sweepGridDepth_ge hpκ
    (alphaSq_pos_of_alpha_mul_q_ge (by nlinarith) hαqκ) le_rfl (W κ) hWκ)

private theorem sw_lift_prime {A : Type*} {Cert : A → Prop} [∀ κ, Fact (Nat.Prime (q κ))]
    {Q : A → ℕ → Prop} (W : ℕ → List Bool → ProbComp (List Bool))
    (h : ∃ a : A, Cert a ∧ ∀ᶠ κ in atTop,
      ((p κ : ℝ)⁻¹ ≤
        (((PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ))).bind fun s' =>
          (PMF.pi fun _ : Fin (m κ) =>
              discreteLWESample (q κ) s' (roundedGaussian (q κ) √(alphaSq κ : ℝ))).bind fun X =>
            (ProbComp.eval (wordSolverToListSolver (q κ) (W κ)
              (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
              decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s' j)) true).toReal) →
      Q a κ) :
    ∃ a : A, Cert a ∧ ∀ᶠ κ in atTop,
      ((p κ : ℝ)⁻¹ ≤ (Game.succProbability (PrimeLWE.searchGame (n κ) (m κ) (q κ)
        (roundedGaussian (q κ) √(alphaSq κ : ℝ)) (W κ)) : ℝ)) → Q a κ :=
  let ⟨a, ha, hev⟩ := h
  ⟨a, ha, hev.mono fun κ hκ hWκ => hκ
    (hWκ.trans (succProb_wordSolverToListSolver_ge_primeSearchGame _ (W κ)))⟩

section PublicReductions

variable
  (hn_pt : ComputableInPolyTime n encUnary encUnary)
  (hq_pt : ComputableInPolyTime q encUnary encNat)
  (hm_pt : ComputableInPolyTime m encUnary encUnary)
  (hp_pt : ComputableInPolyTime p encUnary encUnary)
  (hα_pt : ComputableInPolyTime alphaSq encUnary encRat)
  (hn_grow : ∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ n κ)
  (hp_pos : ∀ᶠ κ in atTop, 0 < p κ)
  (hα : ∀ᶠ κ in atTop, alphaSq κ ≤ 1)
  (hαq : ∀ᶠ κ in atTop, 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ))

include hn_pt hq_pt hm_pt hp_pt hα_pt hn_grow hp_pos hα hαq

/-- Unregistered rule-2 intermediate step toward `#23186` (after [Regev2009]): asymptotic
`IsHybridQPTOn` (not `BQP`) `DGS` reduction with `2 * √n` threshold (not `√(2 * n)`) from a
classical strict-PPT (not quantum-oracle) single-width `1 / poly`-success discrete fine-grid torus
search-LWE solver. -/
-- game-spelling: exempt[ennreal-in-signature] (CloseTo uses ℝ≥0∞; matches RegevReduction)
theorem exists_hybridQPT_dgs_of_singleWidth_torusLWE [∀ κ, NeZero (q κ)] {g invErr : ℕ → ℕ}
    (hg_pt : ComputableInPolyTime g encUnary encUnary)
    (hinvErr_pt : ComputableInPolyTime invErr encUnary encUnary)
    (hg_ge : ∀ᶠ κ in atTop, sweepGridDepth (m κ) (p κ) (alphaSq κ) ≤ g κ)
    (W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW_pt : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun x => W x.1 x.2)) :
    ∃ S : DGSInput → PMF (List ℤ), IsHybridQPTOn DGSInput.enc (encList encIntBin) S ∧
      ∀ᶠ κ in atTop,
        ((p κ : ℝ)⁻¹ ≤
          (((PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ))).bind fun s' =>
            (PMF.pi fun _ : Fin (m κ) =>
                torusGridLWESample (q κ) (g κ) s'
                  (torusGridGaussian (q κ) (g κ) √(alphaSq κ : ℝ))).bind fun X =>
              (ProbComp.eval (W κ (List.ofFn fun i => torusGridSampleToList (X i)))).map fun raw =>
                decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s' j)) true).toReal) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (_hB : B.det ≠ 0) (w : ℚ) (hw : 0 < w),
          2 * √(n κ : ℝ) / √(alphaSq κ : ℝ) *
              smoothingParameter (intLattice B) ((1 / 2 : ℝ) ^ n κ) ≤ √(w : ℝ) →
          CloseTo (S ⟨κ, RowTable.ofMatrix B, w⟩)
            ((discreteGaussian (intLattice B) √(w : ℝ)
                (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hw)) 0).map intLatticeCoords)
            (ENNReal.ofReal (1 / ((invErr κ : ℝ) + 1))) :=
  sw_lift_torus (exists_hybridQPT_dgs_of_sw_core hn_pt hq_pt hg_pt hm_pt hp_pt hα_pt W hW_pt
    hinvErr_pt hn_grow hp_pos hα hαq hg_ge)

/-- Unregistered rule-2 intermediate step toward `#23186` (after [Regev2009]): asymptotic
`IsHybridQPTOn` (not `BQP`) `DGS` reduction with `2 * √n` threshold (not `√(2 * n)`) from a
classical strict-PPT (not quantum-oracle) single-width `1 / poly`-success discrete rounded-Gaussian
search-LWE solver. -/
-- game-spelling: exempt[ennreal-in-signature] (CloseTo uses ℝ≥0∞; matches RegevReduction)
theorem exists_hybridQPT_dgs_of_singleWidth_avgSearchLWE [∀ κ, NeZero (q κ)] {invErr : ℕ → ℕ}
    (hinvErr_pt : ComputableInPolyTime invErr encUnary encUnary)
    (W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW_pt : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun x => W x.1 x.2)) :
    ∃ S : DGSInput → PMF (List ℤ), IsHybridQPTOn DGSInput.enc (encList encIntBin) S ∧
      ∀ᶠ κ in atTop,
        ((p κ : ℝ)⁻¹ ≤
          (((PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ))).bind fun s' =>
            (PMF.pi fun _ : Fin (m κ) =>
                discreteLWESample (q κ) s' (roundedGaussian (q κ) √(alphaSq κ : ℝ))).bind fun X =>
              (ProbComp.eval (W κ (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
                decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s' j)) true).toReal) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (_hB : B.det ≠ 0) (w : ℚ) (hw : 0 < w),
          2 * √(n κ : ℝ) / √(alphaSq κ : ℝ) *
              smoothingParameter (intLattice B) ((1 / 2 : ℝ) ^ n κ) ≤ √(w : ℝ) →
          CloseTo (S ⟨κ, RowTable.ofMatrix B, w⟩)
            ((discreteGaussian (intLattice B) √(w : ℝ)
                (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hw)) 0).map intLatticeCoords)
            (ENNReal.ofReal (1 / ((invErr κ : ℝ) + 1))) :=
  sw_lift_avg hq_pt hm_pt hp_pt hα_pt hn_grow hp_pos hαq W hW_pt fun _ hg_pt W' hW'_pt hg_ge =>
    exists_hybridQPT_dgs_of_sw_core hn_pt hq_pt hg_pt hm_pt hp_pt hα_pt W' hW'_pt hinvErr_pt
      hn_grow hp_pos hα hαq hg_ge

/-- Unregistered rule-2 intermediate step toward `#23186` (after [Regev2009]): asymptotic
`IsHybridQPTOn` (not `BQP`) `DGS` reduction with `2 * √n` threshold (not `√(2 * n)`) from a
classical strict-PPT (not quantum-oracle) single-width `1 / poly`-success `PrimeLWE.searchGame`
solver over discrete rounded-Gaussian noise. -/
-- game-spelling: exempt[ennreal-in-signature] (CloseTo uses ℝ≥0∞; matches RegevReduction)
theorem exists_hybridQPT_dgs_of_singleWidth_primeSearchLWE [∀ κ, Fact (Nat.Prime (q κ))]
    {invErr : ℕ → ℕ} (hinvErr_pt : ComputableInPolyTime invErr encUnary encUnary)
    (W : ℕ → List Bool → ProbComp (List Bool)) (hW_pt : IsPPT encBits W) :
    ∃ S : DGSInput → PMF (List ℤ), IsHybridQPTOn DGSInput.enc (encList encIntBin) S ∧
      ∀ᶠ κ in atTop,
        ((p κ : ℝ)⁻¹ ≤
          (Game.succProbability
            (PrimeLWE.searchGame (n κ) (m κ) (q κ) (roundedGaussian (q κ) √(alphaSq κ : ℝ))
              (W κ)) : ℝ)) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (_hB : B.det ≠ 0) (w : ℚ) (hw : 0 < w),
          2 * √(n κ : ℝ) / √(alphaSq κ : ℝ) *
              smoothingParameter (intLattice B) ((1 / 2 : ℝ) ^ n κ) ≤ √(w : ℝ) →
          CloseTo (S ⟨κ, RowTable.ofMatrix B, w⟩)
            ((discreteGaussian (intLattice B) √(w : ℝ)
                (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hw)) 0).map intLatticeCoords)
            (ENNReal.ofReal (1 / ((invErr κ : ℝ) + 1))) :=
  sw_lift_prime W <| exists_hybridQPT_dgs_of_singleWidth_avgSearchLWE hn_pt hq_pt hm_pt hp_pt hα_pt
    hn_grow hp_pos hα hαq hinvErr_pt (fun κ => wordSolverToListSolver (q κ) (W κ))
    (isPPTOn_wordSolverToListSolver hq_pt hW_pt.on)

/-- Unregistered rule-2 intermediate step toward `#23186` (after [Regev2009]): asymptotic
`IsHybridQPTOn` (not `BQP`) `SIVP_{Õ(n / α)}` reduction from a classical strict-PPT (not
quantum-oracle) single-width `1 / poly`-success discrete fine-grid torus search-LWE solver. -/
theorem exists_hybridQPT_sivp_of_singleWidth_torusLWE [∀ κ, NeZero (q κ)] {g : ℕ → ℕ} {γ : ℕ → ℝ}
    (hg_pt : ComputableInPolyTime g encUnary encUnary)
    (hg_ge : ∀ᶠ κ in atTop, sweepGridDepth (m κ) (p κ) (alphaSq κ) ≤ g κ)
    (hγ : ∀ᶠ κ in atTop,
      16 * (n κ : ℝ) * √(Real.log ((n κ * (m κ + 1) * (p κ + 1) + 2 : ℕ) : ℝ)) ≤
        √(alphaSq κ : ℝ) * γ κ)
    (W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW_pt : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun x => W x.1 x.2)) :
    ∃ A : GIVPInput → PMF IntTable, IsHybridQPTOn GIVPInput.enc IntTable.enc A ∧
      ∀ᶠ κ in atTop,
        ((p κ : ℝ)⁻¹ ≤
          (((PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ))).bind fun s' =>
            (PMF.pi fun _ : Fin (m κ) =>
                torusGridLWESample (q κ) (g κ) s'
                  (torusGridGaussian (q κ) (g κ) √(alphaSq κ : ℝ))).bind fun X =>
              (ProbComp.eval (W κ (List.ofFn fun i => torusGridSampleToList (X i)))).map fun raw =>
                decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s' j)) true).toReal) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (hB : B.det ≠ 0),
          (2 / 3 : ℝ) ≤ ((A ⟨κ, RowTable.ofMatrix B⟩).toOuterMeasure
            {T | ∃ U : Matrix (Fin (n κ)) (Fin (n κ)) ℤ, T = RowTable.ofMatrix U ∧
              SIVP.IsSolution (γ κ) (intLattice B) (intColCast B U hB)}).toReal :=
  sw_lift_torus (exists_hybridQPT_sivp_of_sw_core hn_pt hq_pt hg_pt hm_pt hp_pt hα_pt W hW_pt
    hn_grow hp_pos hα hαq hg_ge hγ)

/-- Unregistered rule-2 intermediate step toward `#23186` (after [Regev2009]): asymptotic
`IsHybridQPTOn` (not `BQP`) `SIVP_{Õ(n / α)}` reduction from a classical strict-PPT (not
quantum-oracle) single-width `1 / poly`-success discrete rounded-Gaussian search-LWE solver. -/
theorem exists_hybridQPT_sivp_of_singleWidth_avgSearchLWE [∀ κ, NeZero (q κ)] {γ : ℕ → ℝ}
    (hγ : ∀ᶠ κ in atTop,
      16 * (n κ : ℝ) * √(Real.log ((n κ * (m κ + 1) * (p κ + 1) + 2 : ℕ) : ℝ)) ≤
        √(alphaSq κ : ℝ) * γ κ)
    (W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW_pt : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun x => W x.1 x.2)) :
    ∃ A : GIVPInput → PMF IntTable, IsHybridQPTOn GIVPInput.enc IntTable.enc A ∧
      ∀ᶠ κ in atTop,
        ((p κ : ℝ)⁻¹ ≤
          (((PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ))).bind fun s' =>
            (PMF.pi fun _ : Fin (m κ) =>
                discreteLWESample (q κ) s' (roundedGaussian (q κ) √(alphaSq κ : ℝ))).bind fun X =>
              (ProbComp.eval (W κ (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
                decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s' j)) true).toReal) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (hB : B.det ≠ 0),
          (2 / 3 : ℝ) ≤ ((A ⟨κ, RowTable.ofMatrix B⟩).toOuterMeasure
            {T | ∃ U : Matrix (Fin (n κ)) (Fin (n κ)) ℤ, T = RowTable.ofMatrix U ∧
              SIVP.IsSolution (γ κ) (intLattice B) (intColCast B U hB)}).toReal :=
  sw_lift_avg hq_pt hm_pt hp_pt hα_pt hn_grow hp_pos hαq W hW_pt fun _ hg_pt W' hW'_pt hg_ge =>
    exists_hybridQPT_sivp_of_sw_core hn_pt hq_pt hg_pt hm_pt hp_pt hα_pt W' hW'_pt
      hn_grow hp_pos hα hαq hg_ge hγ

/-- Unregistered rule-2 intermediate step toward `#23186` (after [Regev2009]): asymptotic
`IsHybridQPTOn` (not `BQP`) `SIVP_{Õ(n / α)}` reduction from a classical strict-PPT (not
quantum-oracle) single-width `1 / poly`-success `PrimeLWE.searchGame` solver over discrete
rounded-Gaussian noise. -/
theorem exists_hybridQPT_sivp_of_singleWidth_primeSearchLWE [∀ κ, Fact (Nat.Prime (q κ))]
    {γ : ℕ → ℝ} (hγ : ∀ᶠ κ in atTop,
      16 * (n κ : ℝ) * √(Real.log ((n κ * (m κ + 1) * (p κ + 1) + 2 : ℕ) : ℝ)) ≤
        √(alphaSq κ : ℝ) * γ κ)
    (W : ℕ → List Bool → ProbComp (List Bool)) (hW_pt : IsPPT encBits W) :
    ∃ A : GIVPInput → PMF IntTable, IsHybridQPTOn GIVPInput.enc IntTable.enc A ∧
      ∀ᶠ κ in atTop,
        ((p κ : ℝ)⁻¹ ≤
          (Game.succProbability
            (PrimeLWE.searchGame (n κ) (m κ) (q κ) (roundedGaussian (q κ) √(alphaSq κ : ℝ))
              (W κ)) : ℝ)) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (hB : B.det ≠ 0),
          (2 / 3 : ℝ) ≤ ((A ⟨κ, RowTable.ofMatrix B⟩).toOuterMeasure
            {T | ∃ U : Matrix (Fin (n κ)) (Fin (n κ)) ℤ, T = RowTable.ofMatrix U ∧
              SIVP.IsSolution (γ κ) (intLattice B) (intColCast B U hB)}).toReal :=
  sw_lift_prime W <| exists_hybridQPT_sivp_of_singleWidth_avgSearchLWE hn_pt hq_pt hm_pt hp_pt hα_pt
    hn_grow hp_pos hα hαq hγ (fun κ => wordSolverToListSolver (q κ) (W κ))
    (isPPTOn_wordSolverToListSolver hq_pt hW_pt.on)

/-- Unregistered rule-2 intermediate step toward `#23186` (after [Regev2009]): asymptotic
`IsHybridQPTOn` (not `BQP`) `GapSVP_{O(n / α)}` reduction from a classical strict-PPT (not
quantum-oracle) single-width `1 / poly`-success discrete fine-grid torus search-LWE solver. -/
theorem exists_hybridQPT_gapSVP_of_singleWidth_torusLWE [∀ κ, NeZero (q κ)] {g : ℕ → ℕ} {γ : ℕ → ℝ}
    (hg_pt : ComputableInPolyTime g encUnary encUnary)
    (hg_ge : ∀ᶠ κ in atTop, sweepGridDepth (m κ) (p κ) (alphaSq κ) ≤ g κ)
    (hγ : ∀ᶠ κ in atTop, 16 * (n κ : ℝ) ≤ √(alphaSq κ : ℝ) * γ κ)
    (W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW_pt : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun x => W x.1 x.2)) :
    ∃ A : GapSVPInput → PMF Bool, IsHybridQPTOn GapSVPInput.enc encBool A ∧
      ∀ᶠ κ in atTop,
        ((p κ : ℝ)⁻¹ ≤
          (((PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ))).bind fun s' =>
            (PMF.pi fun _ : Fin (m κ) =>
                torusGridLWESample (q κ) (g κ) s'
                  (torusGridGaussian (q κ) (g κ) √(alphaSq κ : ℝ))).bind fun X =>
              (ProbComp.eval (W κ (List.ofFn fun i => torusGridSampleToList (X i)))).map fun raw =>
                decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s' j)) true).toReal) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ), B.det ≠ 0 → ∀ dSq : ℚ, 0 < dSq →
          (2 / 3 : ℝ) ≤ ((A ⟨κ, RowTable.ofMatrix B, dSq⟩).toOuterMeasure
            {b | GapSVP.IsCorrect (γ κ) (intLattice B) √(dSq : ℝ) b}).toReal :=
  sw_lift_torus (exists_hybridQPT_gapSVP_of_sw_core hn_pt hq_pt hg_pt hm_pt hp_pt hα_pt W hW_pt
    hn_grow hp_pos hα hαq hg_ge hγ)

/-- Unregistered rule-2 intermediate step toward `#23186` (after [Regev2009]): asymptotic
`IsHybridQPTOn` (not `BQP`) `GapSVP_{O(n / α)}` reduction from a classical strict-PPT (not
quantum-oracle) single-width `1 / poly`-success discrete rounded-Gaussian search-LWE solver. -/
theorem exists_hybridQPT_gapSVP_of_singleWidth_avgSearchLWE [∀ κ, NeZero (q κ)] {γ : ℕ → ℝ}
    (hγ : ∀ᶠ κ in atTop, 16 * (n κ : ℝ) ≤ √(alphaSq κ : ℝ) * γ κ)
    (W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW_pt : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun x => W x.1 x.2)) :
    ∃ A : GapSVPInput → PMF Bool, IsHybridQPTOn GapSVPInput.enc encBool A ∧
      ∀ᶠ κ in atTop,
        ((p κ : ℝ)⁻¹ ≤
          (((PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ))).bind fun s' =>
            (PMF.pi fun _ : Fin (m κ) =>
                discreteLWESample (q κ) s' (roundedGaussian (q κ) √(alphaSq κ : ℝ))).bind fun X =>
              (ProbComp.eval (W κ (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
                decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s' j)) true).toReal) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ), B.det ≠ 0 → ∀ dSq : ℚ, 0 < dSq →
          (2 / 3 : ℝ) ≤ ((A ⟨κ, RowTable.ofMatrix B, dSq⟩).toOuterMeasure
            {b | GapSVP.IsCorrect (γ κ) (intLattice B) √(dSq : ℝ) b}).toReal :=
  sw_lift_avg hq_pt hm_pt hp_pt hα_pt hn_grow hp_pos hαq W hW_pt fun _ hg_pt W' hW'_pt hg_ge =>
    exists_hybridQPT_gapSVP_of_sw_core hn_pt hq_pt hg_pt hm_pt hp_pt hα_pt W' hW'_pt
      hn_grow hp_pos hα hαq hg_ge hγ

/-- Unregistered rule-2 intermediate step toward `#23186` (after [Regev2009]): asymptotic
`IsHybridQPTOn` (not `BQP`) `GapSVP_{O(n / α)}` reduction from a classical strict-PPT (not
quantum-oracle) single-width `1 / poly`-success `PrimeLWE.searchGame` solver over discrete
rounded-Gaussian noise. -/
theorem exists_hybridQPT_gapSVP_of_singleWidth_primeSearchLWE [∀ κ, Fact (Nat.Prime (q κ))]
    {γ : ℕ → ℝ} (hγ : ∀ᶠ κ in atTop, 16 * (n κ : ℝ) ≤ √(alphaSq κ : ℝ) * γ κ)
    (W : ℕ → List Bool → ProbComp (List Bool)) (hW_pt : IsPPT encBits W) :
    ∃ A : GapSVPInput → PMF Bool, IsHybridQPTOn GapSVPInput.enc encBool A ∧
      ∀ᶠ κ in atTop,
        ((p κ : ℝ)⁻¹ ≤
          (Game.succProbability
            (PrimeLWE.searchGame (n κ) (m κ) (q κ) (roundedGaussian (q κ) √(alphaSq κ : ℝ))
              (W κ)) : ℝ)) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ), B.det ≠ 0 → ∀ dSq : ℚ, 0 < dSq →
          (2 / 3 : ℝ) ≤ ((A ⟨κ, RowTable.ofMatrix B, dSq⟩).toOuterMeasure
            {b | GapSVP.IsCorrect (γ κ) (intLattice B) √(dSq : ℝ) b}).toReal :=
  sw_lift_prime W <| exists_hybridQPT_gapSVP_of_singleWidth_avgSearchLWE hn_pt hq_pt hm_pt hp_pt
    hα_pt hn_grow hp_pos hα hαq hγ (fun κ => wordSolverToListSolver (q κ) (W κ))
    (isPPTOn_wordSolverToListSolver hq_pt hW_pt.on)

end PublicReductions

end SingleWidthAsymptotics

end Cslib.Crypto

end

/-! ### 3. Polynomial-Modulus Prime Schedule Non-Vacuity Witness -/

section Witnesses

open Cslib Cslib.Crypto Filter
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped Real

-- Polynomial-modulus prime schedule non-vacuity witness discharging every asymptotic parameter
-- hypothesis of `exists_hybridQPT_{dgs,sivp,gapSVP}_of_singleWidth_primeSearchLWE` simultaneously.
private example :
    let n : ℕ → ℕ := id
    let m : ℕ → ℕ := fun κ => 4 * (κ + 2)
    let p : ℕ → ℕ := fun κ => κ + 2
    let invErr : ℕ → ℕ := id
    let q : ℕ → ℕ := fun κ => Cslib.bertrandPrime (2 * ((κ + 2) * (κ + 2)))
    let alphaSq : ℕ → ℚ := fun κ => 1 / ((κ + 2 : ℕ) : ℚ) ^ 2
    let γ_sivp : ℕ → ℝ := fun κ => 32 * (κ : ℝ) * ((κ : ℝ) + 2) * √(Real.log ((κ : ℝ) + 3))
    let γ_gap : ℕ → ℝ := fun κ => 16 * (κ : ℝ) * ((κ : ℝ) + 2)
    (∀ κ, (q κ).Prime ∧ q κ ≤ 4 * (κ + 2) ^ 2) ∧
    ComputableInPolyTime n encUnary encUnary ∧
    ComputableInPolyTime m encUnary encUnary ∧
    ComputableInPolyTime p encUnary encUnary ∧
    ComputableInPolyTime invErr encUnary encUnary ∧
    ComputableInPolyTime q encUnary encNat ∧
    ComputableInPolyTime alphaSq encUnary encRat ∧
    (∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ n κ) ∧
    (∀ᶠ κ in atTop, 0 < p κ) ∧
    (∀ᶠ κ in atTop, alphaSq κ ≤ 1) ∧
    (∀ᶠ κ in atTop, 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ)) ∧
    (∀ᶠ κ in atTop,
      16 * (n κ : ℝ) * √(Real.log ((n κ * (m κ + 1) * (p κ + 1) + 2 : ℕ) : ℝ)) ≤
        √(alphaSq κ : ℝ) * γ_sivp κ) ∧
    (∀ᶠ κ in atTop, 16 * (n κ : ℝ) ≤ √(alphaSq κ : ℝ) * γ_gap κ) := by
  intro n m p invErr q alphaSq γ_sivp γ_gap
  have hk2 : ComputableInPolyTime (fun κ => κ + 2) encUnary encUnary := by realize_ppt
  have _ : ComputableInPolyTime (fun κ => ((κ + 2 : ℕ) : ℚ)) encUnary encRat :=
    rat_natCast.comp (unary_to_binary.comp hk2)
  have hsqrt (κ : ℕ) : √((alphaSq κ : ℚ) : ℝ) = 1 / ((κ : ℝ) + 2) := by
    have hpos : (0 : ℝ) ≤ (κ : ℝ) + 2 := by positivity
    rw [show ((alphaSq κ : ℚ) : ℝ) = 1 / ((κ : ℝ) + 2) ^ 2 by
      dsimp [alphaSq]; push_cast; rfl, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hpos]
  refine ⟨fun κ => ?_, id', by realize_ppt, hk2, id',
    unary_to_binary.comp (unary_bertrandPrime (by realize_ppt)), by realize_ppt [alphaSq],
    fun c => (Nat.eventually_add_mul_log_add_le 0 c 1 Nat.one_lt_two).mono fun _ h => by
      simpa only [zero_add, n, id_eq] using h,
    Eventually.of_forall fun κ => Nat.succ_pos _,
    Eventually.of_forall fun κ => div_le_one_of_le₀ (by
      have h2 : (2 : ℚ) ≤ ((κ + 2 : ℕ) : ℚ) := by exact_mod_cast (by omega : 2 ≤ κ + 2)
      nlinarith) (by positivity),
    Eventually.of_forall fun κ => ?_, (eventually_ge_atTop 2).mono fun κ hκ => ?_,
    Eventually.of_forall fun κ => ?_⟩
  · obtain ⟨hp, -, hhi⟩ := Cslib.bertrandPrime_spec (B := 2 * ((κ + 2) * (κ + 2))) (by positivity)
    exact ⟨hp, by nlinarith⟩
  · have hlo : 2 * ((κ : ℝ) + 2) ^ 2 < (q κ : ℝ) := by
      have h := (Cslib.bertrandPrime_spec (B := 2 * ((κ + 2) * (κ + 2))) (by positivity)).2.1
      exact_mod_cast (by nlinarith : 2 * (κ + 2) ^ 2 < q κ)
    have hsk : √(κ : ℝ) ≤ (κ : ℝ) + 2 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    rw [hsqrt, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    simp only [n, id_eq]; nlinarith
  · have harg : ((κ * (4 * (κ + 2) + 1) * (κ + 2 + 1) + 2 : ℕ) : ℝ) ≤ ((κ : ℝ) + 3) ^ (4 : ℕ) := by
      exact_mod_cast (show κ * (4 * (κ + 2) + 1) * (κ + 2 + 1) + 2 ≤ (κ + 3) ^ 4 by
        have h1 : 4 * (κ + 2) + 1 ≤ 4 * (κ + 3) := by omega
        have h2 : κ * (4 * (κ + 2) + 1) * (κ + 3) ≤ 4 * (κ + 3) ^ 3 := by
          have := Nat.mul_le_mul (Nat.mul_le_mul (show κ ≤ κ + 3 by omega) h1) (le_refl (κ + 3))
          linarith [show (κ + 3) * (4 * (κ + 3)) * (κ + 3) = 4 * (κ + 3) ^ 3 by ring]
        have h3 : 5 ≤ κ + 3 := by omega
        nlinarith [show (κ + 3) ^ 4 = (κ + 3) * (κ + 3) ^ 3 by ring,
          show 125 ≤ (κ + 3) ^ 3 by nlinarith [show 25 ≤ (κ + 3) ^ 2 by nlinarith]])
    have hlog : Real.log ((κ * (4 * (κ + 2) + 1) * (κ + 2 + 1) + 2 : ℕ) : ℝ) ≤
        4 * Real.log ((κ : ℝ) + 3) := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) harg
    have hsr : √(Real.log ((κ * (4 * (κ + 2) + 1) * (κ + 2 + 1) + 2 : ℕ) : ℝ)) ≤
        2 * √(Real.log ((κ : ℝ) + 3)) :=
      (Real.sqrt_le_sqrt hlog).trans_eq <| by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
    rw [hsqrt]; simp only [n, m, p, id_eq, γ_sivp]
    rw [show 1 / ((κ : ℝ) + 2) * (32 * (κ : ℝ) * ((κ : ℝ) + 2) * √(Real.log ((κ : ℝ) + 3))) =
        32 * (κ : ℝ) * √(Real.log ((κ : ℝ) + 3)) by field_simp [show (κ : ℝ) + 2 ≠ 0 by positivity]]
    nlinarith only [hsr, Nat.cast_nonneg (α := ℝ) κ]
  · rw [hsqrt]; simp only [n, id_eq, γ_gap]
    exact le_of_eq (by field_simp [show (κ : ℝ) + 2 ≠ 0 by positivity])

end Witnesses
