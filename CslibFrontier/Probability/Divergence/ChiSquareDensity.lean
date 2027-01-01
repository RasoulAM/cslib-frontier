/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import CslibFrontier.Probability.FDivergence.Generators

/-!
# Pearson divergence and second moments of density ratios

`Cslib.Probability.chiSquareDiv` extends the discrete definition to measures.
It is infinite for non-absolutely-continuous laws and bounds KL divergence in nats.

For probability densities `p`, `q` with respect to a measure `ρ`, with `q > 0`, the second moment
of the ratio is `∫ p² / q = 1 + ∫ (p - q)² / q`, the order-2 Rényi moment `1 + χ²(p ‖ q)`.
`Cslib.Probability.integral_sq_div_le_of_le` bounds it from an integrable pointwise bound on the
chi-square integrand, and gives the integrability of `p² / q` that the Rényi-to-`(ε, δ)`
conversion needs. The discrete counterpart is `PMF.one_add_chiSquare_eq_sum`
(`Probability/ChiSquare`).
-/

public section

namespace Cslib.Probability

open MeasureTheory

open InformationTheory
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α]

/-- Pearson χ²-divergence for measures, infinite unless the first is absolutely
continuous with respect to the second. -/
@[expose] noncomputable def chiSquareDiv (P Q : Measure α) : ℝ≥0∞ :=
  open scoped Classical in
  if P ≪ Q then ∫⁻ x, ENNReal.ofReal (((P.rnDeriv Q x).toReal - 1) ^ 2) ∂Q else ⊤

/-- The χ²-divergence dominates relative entropy in nats, with no support
or integrability restriction. -/
theorem klDiv_le_chiSquareDiv (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    klDiv P Q ≤ chiSquareDiv P Q := by
  rw [chiSquareDiv]
  split
  · next ha =>
    rw [klDiv_eq_lintegral_klFun_of_ac ha]
    exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal
      (PMF.klFun_le_chiSquareGen ENNReal.toReal_nonneg)
  · exact le_top

/-- **Second moments from a pointwise chi-square bound.** If `p`, `q` are integrable with integral
`1` (no sign is assumed on `p`), `q > 0`, and `(p - q)² / q ≤ h` pointwise for an integrable
`h`, then `p² / q` is integrable and `∫ p² / q ≤ 1 + ∫ h`. -/
theorem integral_sq_div_le_of_le {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}
    {p q h : Z → ℝ} (hp : Integrable p ρ) (hq : Integrable q ρ) (hp1 : ∫ z, p z ∂ρ = 1)
    (hq1 : ∫ z, q z ∂ρ = 1) (hq0 : ∀ z, 0 < q z) (hh : Integrable h ρ)
    (hpt : ∀ z, (p z - q z) ^ 2 / q z ≤ h z) :
    Integrable (fun z => p z ^ 2 / q z) ρ ∧ ∫ z, p z ^ 2 / q z ∂ρ ≤ 1 + ∫ z, h z ∂ρ := by
  have hB : Integrable (fun z => h z + 2 * p z - q z) ρ := (hh.add (hp.const_mul 2)).sub hq
  have hle (z : Z) : p z ^ 2 / q z ≤ h z + 2 * p z - q z := by
    have e : p z ^ 2 / q z = (p z - q z) ^ 2 / q z + 2 * p z - q z := by
      field_simp [(hq0 z).ne']; ring
    linarith [hpt z]
  have hm : AEStronglyMeasurable (fun z => p z ^ 2 / q z) ρ :=
    ((hp.1.aemeasurable.pow_const 2).div hq.1.aemeasurable).aestronglyMeasurable
  have hI : Integrable (fun z => p z ^ 2 / q z) ρ := hB.mono' hm (ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hq0 z).le)]; exact hle z)
  refine ⟨hI, (integral_mono hI hB hle).trans_eq ?_⟩
  rw [integral_sub (f := fun z => h z + 2 * p z) (hh.add (hp.const_mul 2)) hq,
    integral_add hh (hp.const_mul 2), integral_const_mul, hp1, hq1]
  ring

end Cslib.Probability
