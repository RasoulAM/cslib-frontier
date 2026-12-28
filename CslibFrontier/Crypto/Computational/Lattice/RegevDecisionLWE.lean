/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LWE.SearchToDecision.WorstCase
public import CslibFrontier.Crypto.Computational.Lattice.QuantumLatticeHardness
public import CslibFrontier.Crypto.Computational.Lattice.SIVPFromDGS
public import CslibFrontier.Foundations.Probability.Gaussian.RegevSample

import CslibFrontier.Crypto.Computational.Lattice.RegevSingleWidth
import CslibFrontier.Tactic.PolyTime

/-!
# Worst-Case Quantum `DGS`, `SIVP`, and `GapSVP` Reductions from Classical Prime Decision-LWE

Independent, unregistered rule-2 intermediate step toward `#23186` and `#3673` (background:
[Regev2009]), composing the classical strict-PPT prime-modulus search-to-decision and good-secret
amplification reductions in `CslibFrontier.Crypto.Computational.LWE.SearchToDecision.WorstCase`
with the single-width `IsHybridQPTOn` worst-case lattice reductions in
`CslibFrontier.Crypto.Computational.Lattice.RegevSingleWidth`, while leaving open the gaps to
classical strict-PPT LWE adversaries (rather than quantum or arbitrary oracles), `IsHybridQPTOn`
(rather than single-circuit `BQP`), discrete `roundedGaussian` noise (rather than continuous
`Ψ_α`), the `2 * √n` `DGS` width threshold (rather than `√(2 * n)`), unary `q ≤ poly(κ)` for
decision-LWE, and `PrimeLWE.PrimeSearchLWE` currently marked `novel` in
`manual/programs-crypto-and-probability/assumptions.md`. This module is **not** registered in
`CslibFrontierResults/` and claims no exact theorem-level correspondence with [Regev2009].

Without duplicating either upstream layer, this module proves:

1. **Constructive `IsHybridQPTOn` `DGS`, `SIVP_{ω((n / α) √(log κ))}`, and `GapSVP_{O(n / α)}`
   reductions** from:
   * any classical uniform strict-PPT `PrimeLWE.PrimeDecisionLWE` distinguisher with non-negligible
     advantage; and
   * any classical uniform strict-PPT good-secret distinguisher (`PrimeLWE.goodSecretSet`)
     achieving inverse-polynomial per-secret advantage on an inverse-polynomial fraction of secrets
     (even with arbitrary sign cancellations across secrets).
2. **Contrapositive average-case hardness of `PrimeLWE.PrimeSearchLWE` and
   `PrimeLWE.PrimeDecisionLWE`** from `WorstCaseQuantumSIVPHard` and `GapSVP.WorstCaseQuantumHard`.

## Scope and model boundaries

* **Classical strict-PPT LWE adversaries (`IsPPT`, not quantum or arbitrary oracles):** Both
  decision distinguishers and search solvers are classical uniform strict-PPT algorithms
  (`IsPPT encBool` / `IsPPT encBits`), inherited from `RegevSingleWidth` (which compiles the
  classical search-LWE subroutine reversibly into `GateCode`).
* **Hybrid quantum-classical worst-case solvers (`IsHybridQPTOn`, not `BQP`):** The resulting
  `DGS`, `SIVP`, and `GapSVP` algorithms are `noncomputable` `PMF` laws certified by
  `IsHybridQPTOn` (uniform strict oracle-PPT multi-tape Turing machines querying the stateless
  fresh-register `GateCode` measurement oracle), rather than single-circuit `BQP`.
* **Discrete `roundedGaussian` noise (not continuous `Ψ_α`) and `PrimeSearchLWE` status:** All
  LWE noise laws use discrete `roundedGaussian (q κ) √(alphaSq κ : ℝ)` bridged via
  `RegevSingleWidth` to discrete fine-grid `torusGridGaussian` rather than continuous `Ψ_α`.
  `PrimeLWE.PrimeSearchLWE` is currently marked `novel` in
  `manual/programs-crypto-and-probability/assumptions.md`.
* **Modulus schedules:** The `PrimeSearchLWE` hardness theorems accept arbitrary binary
  polynomial-time prime moduli (`ComputableInPolyTime q encUnary encNat`), covering both
  polynomial and superpolynomial prime moduli. The `PrimeDecisionLWE` and good-secret reductions
  require unary polynomial-time prime moduli (`ComputableInPolyTime q encUnary encUnary`,
  `q ≤ poly(κ)`), inherited from the coordinate-by-coordinate prime search-to-decision reduction in
  `SearchToDecision.WorstCase`.
* **Approximation factors, `DGS` threshold, and rank growth:** All theorems assume super-logarithmic
  rank `n = ω(log κ)` over nonsingular integer bases in `ℤ^{n × n}`, `alphaSq κ ≤ 1`, and
  `2 * √n ≤ √alphaSq * q`, with the `2 * √n` `DGS` width threshold (rather than `√(2 * n)`).
  `GapSVP` holds for explicit `16 * n ≤ √alphaSq * γ` (`O(n / α)`) with no logarithmic loss; `SIVP`
  uses `∀ C : ℝ, ∀ᶠ κ, C * n * √(log (κ + 2)) ≤ √alphaSq * γ` (`SIVP_{ω((n / α) √(log κ))}`,
  matching `MR07Asymptotic.SISEll2_of_worstCaseSIVPHard`) to absorb the adversary-dependent
  polynomial sample count `M κ` and inverse-success bound `p κ` inside `RegevSingleWidth`'s
  `√(log (n * (M + 1) * (p + 1) + 2))` factor.

## Main results

* `Cslib.Crypto.exists_hybridQPT_dgs_of_primeDecisionLWE_advantage`,
  `Cslib.Crypto.exists_hybridQPT_sivp_of_primeDecisionLWE_advantage`,
  `Cslib.Crypto.exists_hybridQPT_gapSVP_of_primeDecisionLWE_advantage`: constructive `IsHybridQPTOn`
  `DGS`, `SIVP_{ω((n / α) √(log κ))}`, and `GapSVP_{O(n / α)}` reductions from a non-negligible
  `PrimeDecisionLWE` distinguisher.
* `Cslib.Crypto.exists_hybridQPT_dgs_of_goodFraction_primeDecisionLWE`,
  `Cslib.Crypto.exists_hybridQPT_sivp_of_goodFraction_primeDecisionLWE`,
  `Cslib.Crypto.exists_hybridQPT_gapSVP_of_goodFraction_primeDecisionLWE`: constructive
  `IsHybridQPTOn` `DGS`, `SIVP_{ω((n / α) √(log κ))}`, and `GapSVP_{O(n / α)}` reductions from a
  good-secret distinguisher (`PrimeLWE.goodSecretSet`).
* `Cslib.Crypto.primeSearchLWE_of_worstCaseQuantumSIVPHard`,
  `Cslib.Crypto.primeSearchLWE_of_gapSVP_worstCaseQuantumHard`: contrapositive `PrimeSearchLWE`
  hardness for binary polynomial-time prime moduli.
* `Cslib.Crypto.primeDecisionLWE_of_worstCaseQuantumSIVPHard`,
  `Cslib.Crypto.primeDecisionLWE_of_gapSVP_worstCaseQuantumHard`: contrapositive `PrimeDecisionLWE`
  hardness for unary polynomial-time prime moduli.

## References

Cited only as general background (internal section, definition, theorem, lemma, and page locators
were not separately audited against the primary PDFs and are omitted):

* [A. K. Lenstra, H. W. Lenstra Jr., and L. Lovász, *Factoring polynomials with rational
  coefficients*][LenstraLenstraLovasz1982], via `RegevSingleWidth`.
* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures*][MicciancioRegev2007], via `RegevSingleWidth` and `SIVPFromDGS`.
* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and
  Cryptography*][Regev2009].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Cslib.Probability Cslib.Quantum Filter
open ProbabilityTheory Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime ZLattice
open scoped ENNReal NNReal Real

/-! ### 1. Internal Composition Helpers -/

section Helpers

private theorem searchGame_succProbability_ge_of_forall_fixedSecret {n m q : ℕ}
    [Fact (Nat.Prime q)] {noise : PMF (ZMod q)} {solver : List Bool → ProbComp (List Bool)}
    {p : ℝ}
    (h : ∀ s : Fin n → ZMod q,
      p ≤ (Game.succProbability (PrimeLWE.fixedSecretSearchGame n m q noise s solver) : ℝ)) :
    p ≤ (Game.succProbability (PrimeLWE.searchGame n m q noise solver) : ℝ) := by
  rcases le_or_gt p 0 with hp | _
  · exact hp.trans (NNReal.coe_nonneg _)
  · rw [Game.coe_succProbability, ← ENNReal.ofReal_le_iff_le_toReal (PMF.apply_ne_top _ _),
      PrimeLWE.searchGame_eq_bind_fixedSecretSearchGame, PMF.bind_apply]
    calc ENNReal.ofReal p
        = (∑' s : Fin n → ZMod q, PMF.uniformOfFintype (Fin n → ZMod q) s) *
            ENNReal.ofReal p := by rw [PMF.tsum_coe, one_mul]
      _ = ∑' s : Fin n → ZMod q,
            PMF.uniformOfFintype (Fin n → ZMod q) s * ENNReal.ofReal p :=
          ENNReal.tsum_mul_right.symm
      _ ≤ ∑' s : Fin n → ZMod q,
            PMF.uniformOfFintype (Fin n → ZMod q) s *
              PrimeLWE.fixedSecretSearchGame n m q noise s solver true := by
          refine tsum_le_tsum fun s => ?_
          gcongr
          rw [ENNReal.ofReal_le_iff_le_toReal (PMF.apply_ne_top _ _)]
          simpa only [Game.coe_succProbability] using h s

private theorem eventually_sivp_factor_of_omega {n m p : ℕ → ℕ} {alphaSq : ℕ → ℚ} {γ : ℕ → ℝ}
    (hn_pt : ComputableInPolyTime n encUnary encUnary)
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (hp_pt : ComputableInPolyTime p encUnary encUnary)
    (hγ : ∀ C : ℝ, ∀ᶠ κ in atTop,
      C * (n κ : ℝ) * √(Real.log ((κ : ℝ) + 2)) ≤ √(alphaSq κ : ℝ) * γ κ) :
    ∀ᶠ κ in atTop,
      16 * (n κ : ℝ) * √(Real.log ((n κ * (m κ + 1) * (p κ + 1) + 2 : ℕ) : ℝ)) ≤
        √(alphaSq κ : ℝ) * γ κ := by
  let V : ℕ → ℕ := fun κ => n κ * (m κ + 1) * (p κ + 1) + 2
  have hV_pt : ComputableInPolyTime V encUnary encUnary := by polytime [V]
  obtain ⟨c, d, hcd⟩ := hV_pt.polyBounded_length.exists_le
  filter_upwards [hγ (16 * √((d + 1 : ℕ) : ℝ)), eventually_ge_atTop c] with κ hγκ hκc
  have hV_nat : V κ ≤ (κ + 2) ^ (d + 1) := calc
    V κ ≤ c * (κ + 1) ^ d := by simpa only [encUnary_apply, List.length_replicate] using hcd κ
    _ ≤ (κ + 2) * (κ + 2) ^ d :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) d)
    _ = (κ + 2) ^ (d + 1) := by rw [pow_succ']
  have hV_le : (V κ : ℝ) ≤ ((κ : ℝ) + 2) ^ (d + 1) := by exact_mod_cast hV_nat
  have hlog : Real.log (V κ : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * Real.log ((κ : ℝ) + 2) := by
    have h := Real.log_le_log (by dsimp [V]; positivity) hV_le
    rwa [Real.log_pow] at h
  have hsqrt : √(Real.log (V κ : ℝ)) ≤ √((d + 1 : ℕ) : ℝ) * √(Real.log ((κ : ℝ) + 2)) := by
    calc √(Real.log (V κ : ℝ))
        ≤ √(((d + 1 : ℕ) : ℝ) * Real.log ((κ : ℝ) + 2)) := Real.sqrt_le_sqrt hlog
      _ = √((d + 1 : ℕ) : ℝ) * √(Real.log ((κ : ℝ) + 2)) :=
          Real.sqrt_mul (Nat.cast_nonneg _) _
  calc 16 * (n κ : ℝ) * √(Real.log (V κ : ℝ))
      ≤ 16 * (n κ : ℝ) * (√((d + 1 : ℕ) : ℝ) * √(Real.log ((κ : ℝ) + 2))) := by gcongr
    _ = 16 * √((d + 1 : ℕ) : ℝ) * (n κ : ℝ) * √(Real.log ((κ : ℝ) + 2)) := by ring
    _ ≤ √(alphaSq κ : ℝ) * γ κ := hγκ

private theorem exists_poly_of_not_negligible_search {n m q : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (q κ))] {noise : (κ : ℕ) → PMF (ZMod (q κ))}
    {W : ℕ → List Bool → ProbComp (List Bool)}
    (hnonnegl : ¬ Negligible fun κ =>
      Game.succProbability (PrimeLWE.searchGame (n κ) (m κ) (q κ) (noise κ) (W κ))) :
    ∃ p : ℕ → ℕ, ComputableInPolyTime p encUnary encUnary ∧
      (∀ᶠ κ in atTop, 0 < p κ) ∧
      ∃ᶠ κ in atTop, (p κ : ℝ)⁻¹ ≤
        (Game.succProbability (PrimeLWE.searchGame (n κ) (m κ) (q κ) (noise κ) (W κ)) : ℝ) := by
  obtain ⟨c, d, hc_pos, hfreq⟩ := PrimeLWE.exists_poly_upper_pos hnonnegl
  refine ⟨fun κ => c * (κ + 1) ^ d, by fun_prop,
    Eventually.of_forall fun _ => by positivity, hfreq.mono fun _ h => h.le⟩

private theorem lift_frequently_worstCaseSearch {A : Type*} {Cert : A → Prop} {Q : A → ℕ → Prop}
    {n q : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (q κ))] {noise : (κ : ℕ) → PMF (ZMod (q κ))}
    (hsearch : ∃ M : ℕ → ℕ, ComputableInPolyTime M encUnary encUnary ∧
      ∃ solver : ℕ → List Bool → ProbComp (List Bool), IsPPT encBits solver ∧
        ∃ᶠ κ in atTop, ∀ s : Fin (n κ) → ZMod (q κ),
          1 - ((2 : ℝ) ^ (1 : ℕ))⁻¹ ≤
            Game.succProbability
              (PrimeLWE.fixedSecretSearchGame (n κ) (M κ) (q κ) (noise κ) s (solver κ)))
    (hcore : ∀ (M : ℕ → ℕ), ComputableInPolyTime M encUnary encUnary →
      ∀ (W : ℕ → List Bool → ProbComp (List Bool)), IsPPT encBits W →
      ∃ a : A, Cert a ∧ ∀ᶠ κ in atTop,
        (((2 : ℕ) : ℝ)⁻¹ ≤
          (Game.succProbability (PrimeLWE.searchGame (n κ) (M κ) (q κ) (noise κ) (W κ)) : ℝ)) →
        Q a κ) :
    ∃ a : A, Cert a ∧ ∃ᶠ κ in atTop, Q a κ := by
  obtain ⟨M, hM, solver, hsolver, hfreq⟩ := hsearch
  obtain ⟨a, ha, hev⟩ := hcore M hM solver hsolver
  refine ⟨a, ha, (hfreq.and_eventually hev).mono fun κ ⟨hwin, haκ⟩ => haκ ?_⟩
  refine searchGame_succProbability_ge_of_forall_fixedSecret fun s => ?_
  exact (show ((2 : ℕ) : ℝ)⁻¹ = 1 - ((2 : ℝ) ^ (1 : ℕ))⁻¹ by norm_num).trans_le (hwin s)

private theorem lift_primeDecisionLWE_advantage {A : Type*} {Cert : A → Prop} {Q : A → ℕ → Prop}
    {n m q : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (q κ))] {noise : (κ : ℕ) → PMF (ZMod (q κ))}
    (hn_pt : ComputableInPolyTime n encUnary encUnary)
    (hq_pt : ComputableInPolyTime q encUnary encUnary)
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (D : Distinguisher) (hD_pt : IsPPT encBool D)
    (hnonnegl : ¬ Negligible fun κ => Game.advantage
      (distinguishingGame (PrimeLWE.realEnsemble n m q noise κ) (D κ))
      (distinguishingGame (PrimeLWE.uniformEnsemble n m q κ) (D κ)))
    (hcore : ∀ (M : ℕ → ℕ), ComputableInPolyTime M encUnary encUnary →
      ∀ (W : ℕ → List Bool → ProbComp (List Bool)), IsPPT encBits W →
      ∃ a : A, Cert a ∧ ∀ᶠ κ in atTop,
        (((2 : ℕ) : ℝ)⁻¹ ≤
          (Game.succProbability (PrimeLWE.searchGame (n κ) (M κ) (q κ) (noise κ) (W κ)) : ℝ)) →
        Q a κ) :
    ∃ a : A, Cert a ∧ ∃ᶠ κ in atTop, Q a κ :=
  lift_frequently_worstCaseSearch
    (PrimeLWE.exists_worstCaseSolver_of_nonnegl_advantage n m q (fun _ => 1) noise hn_pt hm_pt
      hq_pt (const 1) D hD_pt hnonnegl) hcore

private theorem lift_goodFraction_primeDecisionLWE {A : Type*} {Cert : A → Prop} {Q : A → ℕ → Prop}
    {n m q : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (q κ))] {noise : (κ : ℕ) → PMF (ZMod (q κ))}
    (hn_pt : ComputableInPolyTime n encUnary encUnary)
    (hq_pt : ComputableInPolyTime q encUnary encUnary)
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (D : Distinguisher) (hD_pt : IsPPT encBool D)
    {p_gap p_frac : ℕ → ℕ}
    (hp_gap : PolynomiallyBounded p_gap) (hp_gap_pos : ∀ κ, 0 < p_gap κ)
    (hp_frac : PolynomiallyBounded p_frac) (hp_frac_pos : ∀ κ, 0 < p_frac κ)
    (hfreq : ∃ᶠ κ in atTop,
      (p_frac κ : ℝ)⁻¹ ≤
        ((PrimeLWE.goodSecretSet (n κ) (m κ) (q κ) (noise κ) (D κ) (p_gap κ : ℝ)⁻¹).card : ℝ) /
          ((q κ : ℝ) ^ (n κ)))
    (hcore : ∀ (M : ℕ → ℕ), ComputableInPolyTime M encUnary encUnary →
      ∀ (W : ℕ → List Bool → ProbComp (List Bool)), IsPPT encBits W →
      ∃ a : A, Cert a ∧ ∀ᶠ κ in atTop,
        (((2 : ℕ) : ℝ)⁻¹ ≤
          (Game.succProbability (PrimeLWE.searchGame (n κ) (M κ) (q κ) (noise κ) (W κ)) : ℝ)) →
        Q a κ) :
    ∃ a : A, Cert a ∧ ∃ᶠ κ in atTop, Q a κ :=
  lift_frequently_worstCaseSearch
    (PrimeLWE.exists_worstCaseSolver_of_nonnegl_goodFraction n m q (fun _ => 1) noise hn_pt hm_pt
      hq_pt (const 1) D hD_pt hp_gap hp_gap_pos hp_frac hp_frac_pos hfreq) hcore

private theorem eventually_two_pos : ∀ᶠ _ : ℕ in atTop, 0 < (2 : ℕ) :=
  Eventually.of_forall fun _ => by decide

end Helpers

/-! ### 2. Constructive Hybrid-QPT Reductions from Classical `PrimeDecisionLWE` Distinguishers -/

section ConstructiveDecisionReductions

variable {n m q : ℕ → ℕ} {alphaSq : ℕ → ℚ}
  (hn_pt : ComputableInPolyTime n encUnary encUnary)
  (hq_pt : ComputableInPolyTime q encUnary encUnary)
  (hm_pt : ComputableInPolyTime m encUnary encUnary)
  (hα_pt : ComputableInPolyTime alphaSq encUnary encRat)
  (hn_grow : ∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ n κ)
  (hα : ∀ᶠ κ in atTop, alphaSq κ ≤ 1)
  (hαq : ∀ᶠ κ in atTop, 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ))

include hn_pt hq_pt hm_pt hα_pt hn_grow hα hαq

/-- Unregistered rule-2 intermediate step toward `#23186` and `#3673` (background: [Regev2009]):
asymptotic `IsHybridQPTOn` (not `BQP`) `DGS` reduction with `2 * √n` threshold (not `√(2 * n)`)
from a classical strict-PPT (not quantum or arbitrary oracle) `PrimeLWE.PrimeDecisionLWE`
distinguisher over discrete `roundedGaussian` noise (not continuous `Ψ_α`) and unary
polynomial-time prime moduli `q ≤ poly(κ)`, accurate within `1 / (invErr κ + 1)` on every
full-rank integer lattice at infinitely many `κ`. -/
-- game-spelling: exempt[ennreal-in-signature] (CloseTo uses ℝ≥0∞; matches RegevSingleWidth)
theorem exists_hybridQPT_dgs_of_primeDecisionLWE_advantage [∀ κ, Fact (Nat.Prime (q κ))]
    {invErr : ℕ → ℕ} (hinvErr_pt : ComputableInPolyTime invErr encUnary encUnary)
    (D : Distinguisher) (hD_pt : IsPPT encBool D)
    (hnonnegl : ¬ Negligible fun κ => Game.advantage
      (distinguishingGame
        (PrimeLWE.realEnsemble n m q (fun κ => roundedGaussian (q κ) √(alphaSq κ : ℝ)) κ) (D κ))
      (distinguishingGame (PrimeLWE.uniformEnsemble n m q κ) (D κ))) :
    ∃ S : DGSInput → PMF (List ℤ), IsHybridQPTOn DGSInput.enc (encList encIntBin) S ∧
      ∃ᶠ κ in atTop,
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (_hB : B.det ≠ 0) (w : ℚ) (hw : 0 < w),
          2 * √(n κ : ℝ) / √(alphaSq κ : ℝ) *
              smoothingParameter (intLattice B) ((1 / 2 : ℝ) ^ n κ) ≤ √(w : ℝ) →
          CloseTo (S ⟨κ, RowTable.ofMatrix B, w⟩)
            ((discreteGaussian (intLattice B) √(w : ℝ)
                (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hw)) 0).map intLatticeCoords)
            (ENNReal.ofReal (1 / ((invErr κ : ℝ) + 1))) :=
  lift_primeDecisionLWE_advantage hn_pt hq_pt hm_pt D hD_pt hnonnegl fun _ hM W hW =>
    exists_hybridQPT_dgs_of_singleWidth_primeSearchLWE hn_pt (unary_to_binary.comp' hq_pt) hM
      (const 2) hα_pt hn_grow eventually_two_pos hα hαq hinvErr_pt W hW

/-- Unregistered rule-2 intermediate step toward `#23186` and `#3673` (background: [Regev2009]):
asymptotic `IsHybridQPTOn` (not `BQP`) `SIVP_{ω((n / α) √(log κ))}` reduction from a classical
strict-PPT (not quantum or arbitrary oracle) `PrimeLWE.PrimeDecisionLWE` distinguisher over
discrete `roundedGaussian` noise (not continuous `Ψ_α`) and unary polynomial-time prime moduli
`q ≤ poly(κ)`. -/
theorem exists_hybridQPT_sivp_of_primeDecisionLWE_advantage [∀ κ, Fact (Nat.Prime (q κ))]
    {γ : ℕ → ℝ}
    (hγ : ∀ C : ℝ, ∀ᶠ κ in atTop,
      C * (n κ : ℝ) * √(Real.log ((κ : ℝ) + 2)) ≤ √(alphaSq κ : ℝ) * γ κ)
    (D : Distinguisher) (hD_pt : IsPPT encBool D)
    (hnonnegl : ¬ Negligible fun κ => Game.advantage
      (distinguishingGame
        (PrimeLWE.realEnsemble n m q (fun κ => roundedGaussian (q κ) √(alphaSq κ : ℝ)) κ) (D κ))
      (distinguishingGame (PrimeLWE.uniformEnsemble n m q κ) (D κ))) :
    ∃ A : GIVPInput → PMF IntTable, IsHybridQPTOn GIVPInput.enc IntTable.enc A ∧
      ∃ᶠ κ in atTop,
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (hB : B.det ≠ 0),
          (2 / 3 : ℝ) ≤ ((A ⟨κ, RowTable.ofMatrix B⟩).toOuterMeasure
            {T | ∃ U : Matrix (Fin (n κ)) (Fin (n κ)) ℤ, T = RowTable.ofMatrix U ∧
              SIVP.IsSolution (γ κ) (intLattice B) (intColCast B U hB)}).toReal :=
  lift_primeDecisionLWE_advantage hn_pt hq_pt hm_pt D hD_pt hnonnegl fun _ hM W hW =>
    exists_hybridQPT_sivp_of_singleWidth_primeSearchLWE hn_pt (unary_to_binary.comp' hq_pt) hM
      (const 2) hα_pt hn_grow eventually_two_pos hα hαq
      (eventually_sivp_factor_of_omega hn_pt hM (const 2) hγ) W hW

/-- Unregistered rule-2 intermediate step toward `#23186` and `#3673` (background: [Regev2009]):
asymptotic `IsHybridQPTOn` (not `BQP`) `GapSVP_{O(n / α)}` reduction (with explicit
`16 * n ≤ √alphaSq * γ`) from a classical strict-PPT (not quantum or arbitrary oracle)
`PrimeLWE.PrimeDecisionLWE` distinguisher over discrete `roundedGaussian` noise (not continuous
`Ψ_α`) and unary polynomial-time prime moduli `q ≤ poly(κ)`. -/
theorem exists_hybridQPT_gapSVP_of_primeDecisionLWE_advantage [∀ κ, Fact (Nat.Prime (q κ))]
    {γ : ℕ → ℝ} (hγ : ∀ᶠ κ in atTop, 16 * (n κ : ℝ) ≤ √(alphaSq κ : ℝ) * γ κ)
    (D : Distinguisher) (hD_pt : IsPPT encBool D)
    (hnonnegl : ¬ Negligible fun κ => Game.advantage
      (distinguishingGame
        (PrimeLWE.realEnsemble n m q (fun κ => roundedGaussian (q κ) √(alphaSq κ : ℝ)) κ) (D κ))
      (distinguishingGame (PrimeLWE.uniformEnsemble n m q κ) (D κ))) :
    ∃ A : GapSVPInput → PMF Bool, IsHybridQPTOn GapSVPInput.enc encBool A ∧
      ∃ᶠ κ in atTop,
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ), B.det ≠ 0 → ∀ dSq : ℚ, 0 < dSq →
          (2 / 3 : ℝ) ≤ ((A ⟨κ, RowTable.ofMatrix B, dSq⟩).toOuterMeasure
            {b | GapSVP.IsCorrect (γ κ) (intLattice B) √(dSq : ℝ) b}).toReal :=
  lift_primeDecisionLWE_advantage hn_pt hq_pt hm_pt D hD_pt hnonnegl fun _ hM W hW =>
    exists_hybridQPT_gapSVP_of_singleWidth_primeSearchLWE hn_pt (unary_to_binary.comp' hq_pt) hM
      (const 2) hα_pt hn_grow eventually_two_pos hα hαq hγ W hW

/-- Unregistered rule-2 intermediate step toward `#23186` and `#3673` (background: [Regev2009]):
asymptotic `IsHybridQPTOn` (not `BQP`) `DGS` reduction with `2 * √n` threshold (not `√(2 * n)`)
from a classical strict-PPT (not quantum or arbitrary oracle) good-secret distinguisher
(`PrimeLWE.goodSecretSet`, handling arbitrary sign cancellations across secrets) over discrete
`roundedGaussian` noise (not continuous `Ψ_α`) and unary polynomial-time prime moduli
`q ≤ poly(κ)`. -/
-- game-spelling: exempt[ennreal-in-signature] (CloseTo uses ℝ≥0∞; matches RegevSingleWidth)
theorem exists_hybridQPT_dgs_of_goodFraction_primeDecisionLWE [∀ κ, Fact (Nat.Prime (q κ))]
    {invErr : ℕ → ℕ} (hinvErr_pt : ComputableInPolyTime invErr encUnary encUnary)
    (D : Distinguisher) (hD_pt : IsPPT encBool D)
    {p_gap p_frac : ℕ → ℕ}
    (hp_gap : PolynomiallyBounded p_gap) (hp_gap_pos : ∀ κ, 0 < p_gap κ)
    (hp_frac : PolynomiallyBounded p_frac) (hp_frac_pos : ∀ κ, 0 < p_frac κ)
    (hfreq : ∃ᶠ κ in atTop,
      (p_frac κ : ℝ)⁻¹ ≤
        ((PrimeLWE.goodSecretSet (n κ) (m κ) (q κ) (roundedGaussian (q κ) √(alphaSq κ : ℝ))
            (D κ) (p_gap κ : ℝ)⁻¹).card : ℝ) / ((q κ : ℝ) ^ (n κ))) :
    ∃ S : DGSInput → PMF (List ℤ), IsHybridQPTOn DGSInput.enc (encList encIntBin) S ∧
      ∃ᶠ κ in atTop,
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (_hB : B.det ≠ 0) (w : ℚ) (hw : 0 < w),
          2 * √(n κ : ℝ) / √(alphaSq κ : ℝ) *
              smoothingParameter (intLattice B) ((1 / 2 : ℝ) ^ n κ) ≤ √(w : ℝ) →
          CloseTo (S ⟨κ, RowTable.ofMatrix B, w⟩)
            ((discreteGaussian (intLattice B) √(w : ℝ)
                (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hw)) 0).map intLatticeCoords)
            (ENNReal.ofReal (1 / ((invErr κ : ℝ) + 1))) :=
  lift_goodFraction_primeDecisionLWE hn_pt hq_pt hm_pt D hD_pt hp_gap hp_gap_pos hp_frac hp_frac_pos
    hfreq fun _ hM W hW => exists_hybridQPT_dgs_of_singleWidth_primeSearchLWE hn_pt
      (unary_to_binary.comp' hq_pt) hM (const 2) hα_pt hn_grow eventually_two_pos hα hαq hinvErr_pt
      W hW

/-- Unregistered rule-2 intermediate step toward `#23186` and `#3673` (background: [Regev2009]):
asymptotic `IsHybridQPTOn` (not `BQP`) `SIVP_{ω((n / α) √(log κ))}` reduction from a classical
strict-PPT (not quantum or arbitrary oracle) good-secret distinguisher (`PrimeLWE.goodSecretSet`)
over discrete `roundedGaussian` noise (not continuous `Ψ_α`) and unary polynomial-time prime
moduli `q ≤ poly(κ)`. -/
theorem exists_hybridQPT_sivp_of_goodFraction_primeDecisionLWE [∀ κ, Fact (Nat.Prime (q κ))]
    {γ : ℕ → ℝ}
    (hγ : ∀ C : ℝ, ∀ᶠ κ in atTop,
      C * (n κ : ℝ) * √(Real.log ((κ : ℝ) + 2)) ≤ √(alphaSq κ : ℝ) * γ κ)
    (D : Distinguisher) (hD_pt : IsPPT encBool D)
    {p_gap p_frac : ℕ → ℕ}
    (hp_gap : PolynomiallyBounded p_gap) (hp_gap_pos : ∀ κ, 0 < p_gap κ)
    (hp_frac : PolynomiallyBounded p_frac) (hp_frac_pos : ∀ κ, 0 < p_frac κ)
    (hfreq : ∃ᶠ κ in atTop,
      (p_frac κ : ℝ)⁻¹ ≤
        ((PrimeLWE.goodSecretSet (n κ) (m κ) (q κ) (roundedGaussian (q κ) √(alphaSq κ : ℝ))
            (D κ) (p_gap κ : ℝ)⁻¹).card : ℝ) / ((q κ : ℝ) ^ (n κ))) :
    ∃ A : GIVPInput → PMF IntTable, IsHybridQPTOn GIVPInput.enc IntTable.enc A ∧
      ∃ᶠ κ in atTop,
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (hB : B.det ≠ 0),
          (2 / 3 : ℝ) ≤ ((A ⟨κ, RowTable.ofMatrix B⟩).toOuterMeasure
            {T | ∃ U : Matrix (Fin (n κ)) (Fin (n κ)) ℤ, T = RowTable.ofMatrix U ∧
              SIVP.IsSolution (γ κ) (intLattice B) (intColCast B U hB)}).toReal :=
  lift_goodFraction_primeDecisionLWE hn_pt hq_pt hm_pt D hD_pt hp_gap hp_gap_pos hp_frac hp_frac_pos
    hfreq fun _ hM W hW => exists_hybridQPT_sivp_of_singleWidth_primeSearchLWE hn_pt
      (unary_to_binary.comp' hq_pt) hM (const 2) hα_pt hn_grow eventually_two_pos hα hαq
      (eventually_sivp_factor_of_omega hn_pt hM (const 2) hγ) W hW

/-- Unregistered rule-2 intermediate step toward `#23186` and `#3673` (background: [Regev2009]):
asymptotic `IsHybridQPTOn` (not `BQP`) `GapSVP_{O(n / α)}` reduction (with explicit
`16 * n ≤ √alphaSq * γ`) from a classical strict-PPT (not quantum or arbitrary oracle) good-secret
distinguisher (`PrimeLWE.goodSecretSet`) over discrete `roundedGaussian` noise (not continuous
`Ψ_α`) and unary polynomial-time prime moduli `q ≤ poly(κ)`. -/
theorem exists_hybridQPT_gapSVP_of_goodFraction_primeDecisionLWE [∀ κ, Fact (Nat.Prime (q κ))]
    {γ : ℕ → ℝ} (hγ : ∀ᶠ κ in atTop, 16 * (n κ : ℝ) ≤ √(alphaSq κ : ℝ) * γ κ)
    (D : Distinguisher) (hD_pt : IsPPT encBool D)
    {p_gap p_frac : ℕ → ℕ}
    (hp_gap : PolynomiallyBounded p_gap) (hp_gap_pos : ∀ κ, 0 < p_gap κ)
    (hp_frac : PolynomiallyBounded p_frac) (hp_frac_pos : ∀ κ, 0 < p_frac κ)
    (hfreq : ∃ᶠ κ in atTop,
      (p_frac κ : ℝ)⁻¹ ≤
        ((PrimeLWE.goodSecretSet (n κ) (m κ) (q κ) (roundedGaussian (q κ) √(alphaSq κ : ℝ))
            (D κ) (p_gap κ : ℝ)⁻¹).card : ℝ) / ((q κ : ℝ) ^ (n κ))) :
    ∃ A : GapSVPInput → PMF Bool, IsHybridQPTOn GapSVPInput.enc encBool A ∧
      ∃ᶠ κ in atTop,
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ), B.det ≠ 0 → ∀ dSq : ℚ, 0 < dSq →
          (2 / 3 : ℝ) ≤ ((A ⟨κ, RowTable.ofMatrix B, dSq⟩).toOuterMeasure
            {b | GapSVP.IsCorrect (γ κ) (intLattice B) √(dSq : ℝ) b}).toReal :=
  lift_goodFraction_primeDecisionLWE hn_pt hq_pt hm_pt D hD_pt hp_gap hp_gap_pos hp_frac hp_frac_pos
    hfreq fun _ hM W hW => exists_hybridQPT_gapSVP_of_singleWidth_primeSearchLWE hn_pt
      (unary_to_binary.comp' hq_pt) hM (const 2) hα_pt hn_grow eventually_two_pos hα hαq hγ W hW

end ConstructiveDecisionReductions

/-! ### 3. Contrapositive `PrimeSearchLWE` and `PrimeDecisionLWE` Hardness -/

section ContrapositiveHardness

variable {n m q : ℕ → ℕ} {alphaSq : ℕ → ℚ}

/-- Unregistered rule-2 intermediate step toward `#23186` and `#3673` (background: [Regev2009]):
contrapositive average-case hardness of `PrimeLWE.PrimeSearchLWE` (currently marked `novel` in
`manual/programs-crypto-and-probability/assumptions.md`) against classical strict-PPT (not quantum
or arbitrary oracle) solvers over discrete `roundedGaussian` noise (not continuous `Ψ_α`) and
binary polynomial-time prime moduli `q` (`ComputableInPolyTime q encUnary encNat`), from
`IsHybridQPTOn` (not `BQP`) `WorstCaseQuantumSIVPHard` at `SIVP_{ω((n / α) √(log κ))}` (via the
internal `2 * √n` `DGS` threshold). -/
theorem primeSearchLWE_of_worstCaseQuantumSIVPHard [∀ κ, Fact (Nat.Prime (q κ))] {γ : ℕ → ℝ}
    (hn_pt : ComputableInPolyTime n encUnary encUnary)
    (hq_pt : ComputableInPolyTime q encUnary encNat)
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (hα_pt : ComputableInPolyTime alphaSq encUnary encRat)
    (hn_grow : ∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ n κ)
    (hα : ∀ᶠ κ in atTop, alphaSq κ ≤ 1)
    (hαq : ∀ᶠ κ in atTop, 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ))
    (hγ : ∀ C : ℝ, ∀ᶠ κ in atTop,
      C * (n κ : ℝ) * √(Real.log ((κ : ℝ) + 2)) ≤ √(alphaSq κ : ℝ) * γ κ)
    (hSIVP : WorstCaseQuantumSIVPHard n γ) :
    PrimeLWE.PrimeSearchLWE n m q fun κ => roundedGaussian (q κ) √(alphaSq κ : ℝ) := by
  intro W hW
  by_contra hnonnegl
  obtain ⟨p, hp_pt, hp_pos, hfreq⟩ := exists_poly_of_not_negligible_search hnonnegl
  obtain ⟨A, hA, hev⟩ := exists_hybridQPT_sivp_of_singleWidth_primeSearchLWE hn_pt hq_pt hm_pt
    hp_pt hα_pt hn_grow hp_pos hα hαq (eventually_sivp_factor_of_omega hn_pt hm_pt hp_pt hγ) W hW
  exact hSIVP.2 A hA ((hfreq.and_eventually hev).mono fun _ ⟨hκ, hAκ⟩ => hAκ hκ)

/-- Unregistered rule-2 intermediate step toward `#23186` and `#3673` (background: [Regev2009]):
contrapositive average-case hardness of `PrimeLWE.PrimeSearchLWE` (currently marked `novel` in
`manual/programs-crypto-and-probability/assumptions.md`) against classical strict-PPT (not quantum
or arbitrary oracle) solvers over discrete `roundedGaussian` noise (not continuous `Ψ_α`) and
binary polynomial-time prime moduli `q` (`ComputableInPolyTime q encUnary encNat`), from
`IsHybridQPTOn` (not `BQP`) `GapSVP.WorstCaseQuantumHard` at explicit `16 * n ≤ √alphaSq * γ`
(`GapSVP_{O(n / α)}`, via the internal `2 * √n` `DGS` threshold). -/
theorem primeSearchLWE_of_gapSVP_worstCaseQuantumHard [∀ κ, Fact (Nat.Prime (q κ))] {γ : ℕ → ℝ}
    (hn_pt : ComputableInPolyTime n encUnary encUnary)
    (hq_pt : ComputableInPolyTime q encUnary encNat)
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (hα_pt : ComputableInPolyTime alphaSq encUnary encRat)
    (hn_grow : ∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ n κ)
    (hα : ∀ᶠ κ in atTop, alphaSq κ ≤ 1)
    (hαq : ∀ᶠ κ in atTop, 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ))
    (hγ : ∀ᶠ κ in atTop, 16 * (n κ : ℝ) ≤ √(alphaSq κ : ℝ) * γ κ)
    (hGap : GapSVP.WorstCaseQuantumHard n γ) :
    PrimeLWE.PrimeSearchLWE n m q fun κ => roundedGaussian (q κ) √(alphaSq κ : ℝ) := by
  intro W hW
  by_contra hnonnegl
  obtain ⟨p, hp_pt, hp_pos, hfreq⟩ := exists_poly_of_not_negligible_search hnonnegl
  obtain ⟨A, hA, hev⟩ := exists_hybridQPT_gapSVP_of_singleWidth_primeSearchLWE hn_pt hq_pt hm_pt
    hp_pt hα_pt hn_grow hp_pos hα hαq hγ W hW
  exact hGap.2 A hA ((hfreq.and_eventually hev).mono fun _ ⟨hκ, hAκ⟩ => hAκ hκ)

/-- Unregistered rule-2 intermediate step toward `#23186` and `#3673` (background: [Regev2009]):
contrapositive average-case hardness of `PrimeLWE.PrimeDecisionLWE` against classical strict-PPT
(not quantum or arbitrary oracle) distinguishers over discrete `roundedGaussian` noise (not
continuous `Ψ_α`) and unary polynomial-time prime moduli `q ≤ poly(κ)`, from `IsHybridQPTOn`
(not `BQP`) `WorstCaseQuantumSIVPHard` at `SIVP_{ω((n / α) √(log κ))}` (via the internal `2 * √n`
`DGS` threshold). -/
theorem primeDecisionLWE_of_worstCaseQuantumSIVPHard [∀ κ, Fact (Nat.Prime (q κ))] {γ : ℕ → ℝ}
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
    PrimeLWE.PrimeDecisionLWE n m q fun κ => roundedGaussian (q κ) √(alphaSq κ : ℝ) := by
  intro D hD
  by_contra hnonnegl
  obtain ⟨A, hA, hfreq⟩ := exists_hybridQPT_sivp_of_primeDecisionLWE_advantage
    hn_pt hq_pt hm_pt hα_pt hn_grow hα hαq hγ D hD hnonnegl
  exact hSIVP.2 A hA hfreq

/-- Unregistered rule-2 intermediate step toward `#23186` and `#3673` (background: [Regev2009]):
contrapositive average-case hardness of `PrimeLWE.PrimeDecisionLWE` against classical strict-PPT
(not quantum or arbitrary oracle) distinguishers over discrete `roundedGaussian` noise (not
continuous `Ψ_α`) and unary polynomial-time prime moduli `q ≤ poly(κ)`, from `IsHybridQPTOn`
(not `BQP`) `GapSVP.WorstCaseQuantumHard` at explicit `16 * n ≤ √alphaSq * γ`
(`GapSVP_{O(n / α)}`, via the internal `2 * √n` `DGS` threshold). -/
theorem primeDecisionLWE_of_gapSVP_worstCaseQuantumHard [∀ κ, Fact (Nat.Prime (q κ))] {γ : ℕ → ℝ}
    (hn_pt : ComputableInPolyTime n encUnary encUnary)
    (hq_pt : ComputableInPolyTime q encUnary encUnary)
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (hα_pt : ComputableInPolyTime alphaSq encUnary encRat)
    (hn_grow : ∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ n κ)
    (hα : ∀ᶠ κ in atTop, alphaSq κ ≤ 1)
    (hαq : ∀ᶠ κ in atTop, 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ))
    (hγ : ∀ᶠ κ in atTop, 16 * (n κ : ℝ) ≤ √(alphaSq κ : ℝ) * γ κ)
    (hGap : GapSVP.WorstCaseQuantumHard n γ) :
    PrimeLWE.PrimeDecisionLWE n m q fun κ => roundedGaussian (q κ) √(alphaSq κ : ℝ) := by
  intro D hD
  by_contra hnonnegl
  obtain ⟨A, hA, hfreq⟩ := exists_hybridQPT_gapSVP_of_primeDecisionLWE_advantage
    hn_pt hq_pt hm_pt hα_pt hn_grow hα hαq hγ D hD hnonnegl
  exact hGap.2 A hA hfreq

end ContrapositiveHardness

end Cslib.Crypto
