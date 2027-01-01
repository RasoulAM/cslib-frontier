/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MutualInformation.Measure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import CslibFrontier.Probability.Distinguishing
import CslibFrontier.Probability.Divergence.Information

/-!
# Leakage budget of Gaussian traces as mutual information

A secret `S` has a prior `π` on a type `α`. Given `S = s`, an observer records `N` independent
traces of `d` samples each; sample `k` of trace `j` is the signal `m s j k` plus Gaussian noise of
variance `v`, independent across samples and traces. This is the trace model of
`Probability/Distinguishing` with one signal per secret instead of two. The observation kernel
`κ` therefore satisfies
`κ s = Measure.pi fun j => Measure.pi fun k => gaussianReal (m s j k) v`.

If any two secrets' signals differ by at most `a` per trace in Euclidean norm and `v ≥ σsq > 0`,
then the mutual information between the secret and the whole record, in nats, is at most
`N a² / (2 σsq)` (`Cslib.Probability.measureMutualInfo_compProd_pi_gaussianReal_le`). It is the
largest pairwise divergence (`Cslib.Probability.measureMutualInfo_compProd_le`) bounded through the
record divergence `Cslib.Probability.klDiv_pi_pi_gaussianReal_le`. The bound is a leakage budget
per secret value: it grows linearly in the number `N` of traces taken while the secret is fixed,
which is why a key-evolving design bounds the traces per key value.

With every secret of prior mass at most `c`, every measurable guess of the secret from the record
succeeds with probability at most `c + √(N a² / (4 σsq))`
(`Cslib.Probability.measureReal_compProd_pi_gaussianReal_setOf_eq_le`). For two secrets with
prior `1/2` each this is `1/2` plus the advantage bound
`Cslib.Probability.abs_measureReal_pi_gaussianReal_sub_le`.

A mutual-information budget only bounds guessing linearly in `I(S; Y)`, never exponentially
small in the key length, so it cannot carry a union bound over many key states and guesses. What
a leakage-resilience theorem needs from the same Gaussian hypotheses is pairwise
`(ε, δ)`-closeness of the trace laws of any two key values (the Gaussian mechanism with every
pair adjacent, through the Rényi divergence), which gives
`P(guess within q tries) ≤ q e^ε / |α| + δ`. The library has the Rényi-to-`(ε, δ)` conversion
only for discrete laws (`Cslib.Privacy.RenyiDifferentiallyPrivate.differentiallyPrivate`); the
measure-level Gaussian form is a separate step of #10769 milestone 4c.

## Main results

* `Cslib.Probability.measureMutualInfo_compProd_pi_gaussianReal_le`: the mutual-information budget.
* `Cslib.Probability.measureReal_compProd_pi_gaussianReal_setOf_eq_le`: the guessing bound.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

variable {α : Type*} {mα : MeasurableSpace α} {N d : ℕ} {m : α → Fin N → Fin d → ℝ}
  {a σsq : ℝ} {v : ℝ≥0} (π : Measure α) [IsProbabilityMeasure π]
  (κ : Kernel α (Fin N → Fin d → ℝ))

/-- **Leakage budget of Gaussian traces.** If, given the secret `s`, the record is `N` independent
traces of the signal `m s` plus Gaussian noise of variance `v ≥ σsq > 0`, and any two secrets'
signals differ by at most `a` per trace in Euclidean norm, then the mutual information between
the secret and the record is at most `N a² / (2 σsq)` nats, whatever the prior. -/
theorem measureMutualInfo_compProd_pi_gaussianReal_le
    (hκ : ∀ s, κ s = Measure.pi fun j => Measure.pi fun k => gaussianReal (m s j k) v)
    (hσ : 0 < σsq) (hv : σsq ≤ v) (hm : ∀ s s' j, ∑ k, (m s j k - m s' j k) ^ 2 ≤ a ^ 2) :
    measureMutualInfo (π ⊗ₘ κ) ≤ ENNReal.ofReal (N * a ^ 2 / (2 * σsq)) := by
  have : IsMarkovKernel κ := ⟨fun s => by rw [hκ s]; infer_instance⟩
  refine measureMutualInfo_compProd_le π κ fun s s' => ?_
  rw [hκ, hκ]
  exact klDiv_pi_pi_gaussianReal_le hσ hv (hm s s')

/-- **Guessing a secret from Gaussian traces.** In the setting of
`measureMutualInfo_compProd_pi_gaussianReal_le`, if every secret has prior mass at most `c`, then
every measurable guess `g` of the secret from the record succeeds with probability at most
`c + √(N a² / (4 σsq))`. -/
theorem measureReal_compProd_pi_gaussianReal_setOf_eq_le [MeasurableEq α]
    (hκ : ∀ s, κ s = Measure.pi fun j => Measure.pi fun k => gaussianReal (m s j k) v)
    (hσ : 0 < σsq) (hv : σsq ≤ v) (hm : ∀ s s' j, ∑ k, (m s j k - m s' j k) ^ 2 ≤ a ^ 2)
    {g : (Fin N → Fin d → ℝ) → α} (hg : Measurable g) {c : ℝ} (hc : ∀ s, π.real {s} ≤ c) :
    (π ⊗ₘ κ).real {p | g p.2 = p.1} ≤ c + √(N * a ^ 2 / (4 * σsq)) := by
  have : IsMarkovKernel κ := ⟨fun s => by rw [hκ s]; infer_instance⟩
  have h := measureReal_compProd_setOf_eq_le π κ hg hc
    (measureMutualInfo_compProd_pi_gaussianReal_le π κ hκ hσ hv hm)
  rwa [show N * a ^ 2 / (2 * σsq) / 2 = N * a ^ 2 / (4 * σsq) by ring] at h

end Cslib.Probability
