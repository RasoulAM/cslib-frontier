/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Differential entropy of a density

The real-valued integral is intended for densities with integrable entropy integrand.
It is shared by probability calculations and Fourier uncertainty inequalities.
-/

public section

namespace Cslib.ForMathlib.Analysis

open MeasureTheory

/-- Differential (continuous Shannon) entropy `h(ρ) = -∫ ρ(x) log ρ(x) dμ(x)` in nats,
defined via Mathlib's `Real.negMulLog`. -/
@[expose] noncomputable def diffEntropy {V : Type*} [MeasurableSpace V]
    (μ : Measure V := by volume_tac) (ρ : V → ℝ) : ℝ :=
  ∫ x, Real.negMulLog (ρ x) ∂μ

/-- Almost everywhere equal densities have the same differential entropy. -/
theorem diffEntropy_congr_ae {V : Type*} [MeasurableSpace V] {μ : Measure V} {ρ₁ ρ₂ : V → ℝ}
    (h : ρ₁ =ᵐ[μ] ρ₂) : diffEntropy μ ρ₁ = diffEntropy μ ρ₂ :=
  integral_congr_ae (h.mono fun _ hx => by simp only [hx])

/-- Differential entropy is invariant under measure-preserving measurable embeddings. -/
theorem diffEntropy_comp_measurePreserving {V W : Type*} [MeasurableSpace V] [MeasurableSpace W]
    {μ : Measure V} {ν : Measure W} {φ : V → W} (hφ : MeasurePreserving φ μ ν)
    (hφ_emb : MeasurableEmbedding φ) (ρ : W → ℝ) :
    diffEntropy μ (ρ ∘ φ) = diffEntropy ν ρ :=
  hφ.integral_comp hφ_emb (fun y => Real.negMulLog (ρ y))

/-- Scaling law for differential entropy: `h(c * ρ) = c * h(ρ) + negMulLog c * ∫ ρ`. -/
theorem diffEntropy_const_mul {V : Type*} [MeasurableSpace V] {μ : Measure V} {ρ : V → ℝ}
    (hρ : Integrable ρ μ) (h_ent : Integrable (fun x => Real.negMulLog (ρ x)) μ) (c : ℝ) :
    diffEntropy μ (fun x => c * ρ x) =
      c * diffEntropy μ ρ + Real.negMulLog c * ∫ x, ρ x ∂μ := by
  have h_eq : (fun x => Real.negMulLog (c * ρ x)) =
      fun x => c * Real.negMulLog (ρ x) + Real.negMulLog c * ρ x := by
    ext x
    rw [Real.negMulLog_mul, add_comm, mul_comm (ρ x)]
  rw [diffEntropy, h_eq, integral_add (h_ent.const_mul c) (hρ.const_mul (Real.negMulLog c)),
    integral_const_mul, integral_const_mul]
  rfl

end Cslib.ForMathlib.Analysis
