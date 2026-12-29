/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.LinearCircuit
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The state of a circuit, and almost every start

A decoupling `D` of the modified nodal equations of a circuit gives its state, `D.Q₁' *ᵥ z` for the
unknowns `z`: node potentials, then branch currents. The state and the capacitor charges and
inductor fluxes determine each other (`Netlist.state_eq_mulVec_stored`,
`Netlist.stored_eq_of_state_eq`).

The charges and fluxes need not be independent, for example with capacitors in a loop. Statements
about **almost every start** therefore use Lebesgue measure on all choices of node potentials and
branch currents, of which only the charges and fluxes matter. This depends neither on the decoupling
nor on a choice of independent charges. The state is a surjective linear function of these choices
(`Netlist.exists_stateMap`), so almost every choice avoids a null set of states
(`Netlist.ae_notMem_of_volume_eq_zero`).
-/

public section

open MeasureTheory Matrix

namespace Cslib.Electrical.Netlist

variable {c : Netlist} {κ ρ : Type*} [Fintype κ] [Fintype ρ] [DecidableEq κ] [DecidableEq ρ]

/-- The state is a surjective linear function of the potentials and currents. -/
theorem exists_stateMap (D : c.mna.IndexOneDecoupling κ ρ) :
    ∃ X : ((Fin c.nodes → ℝ) × (Fin c.branches.length → ℝ)) →ₗ[ℝ] κ → ℝ, Function.Surjective X ∧
      ∀ s, X s = D.Q₁' *ᵥ (Fin.append s.1 s.2 : Fin c.size → ℝ) := by
  refine ⟨D.Q₁'.mulVecLin ∘ₗ
    { toFun := fun s => (Fin.append s.1 s.2 : Fin c.size → ℝ)
      map_add' := fun s s' => funext fun k => by
        refine Fin.addCases (fun j => ?_) (fun b => ?_) k <;> simp
      map_smul' := fun a s => funext fun k => by
        refine Fin.addCases (fun j => ?_) (fun b => ?_) k <;> simp }, fun x => ?_, fun _ => rfl⟩
  refine ⟨(fun j => (D.Q₁ *ᵥ x) (Fin.castAdd _ j), fun b => (D.Q₁ *ᵥ x) (Fin.natAdd _ b)), ?_⟩
  change D.Q₁' *ᵥ (Fin.append _ _ : Fin c.size → ℝ) = x
  rw [Fin.append_castAdd_natAdd, mulVec_mulVec, D.Q₁'_Q₁, one_mulVec]

/-- The state, from the charges and fluxes. -/
theorem state_eq_mulVec_stored (D : c.mna.IndexOneDecoupling κ ρ) (φ : Fin c.nodes → ℝ)
    (i : Fin c.branches.length → ℝ) :
    D.Q₁' *ᵥ (Fin.append φ i : Fin c.size → ℝ) = D.P₁ *ᵥ Fin.append 0 (c.stored φ i) := by
  rw [← D.P₁_mul_E, ← mulVec_mulVec]
  exact congrArg _ (c.mna_E_mulVec_append φ i)

/-- Equal states have equal charges and fluxes. -/
theorem stored_eq_of_state_eq (D : c.mna.IndexOneDecoupling κ ρ) {φ φ' : Fin c.nodes → ℝ}
    {i i' : Fin c.branches.length → ℝ}
    (h : D.Q₁' *ᵥ (Fin.append φ i : Fin c.size → ℝ) = D.Q₁' *ᵥ Fin.append φ' i') :
    c.stored φ i = c.stored φ' i' := by
  refine stored_eq_iff.2 ?_
  rw [D.E_eq_mul_Q₁_mul_Q₁', ← mulVec_mulVec, h, mulVec_mulVec]

/-- The charges and fluxes are continuous in the potentials and currents. -/
theorem continuous_stored (c : Netlist) :
    Continuous fun s : (Fin c.nodes → ℝ) × (Fin c.branches.length → ℝ) => c.stored s.1 s.2 := by
  have h (s : (Fin c.nodes → ℝ) × (Fin c.branches.length → ℝ)) :
      c.stored s.1 s.2 = fun b => (c.mna.E *ᵥ Fin.append s.1 s.2) (Fin.natAdd _ b) := by
    rw [c.mna_E_mulVec_append]
    exact funext fun b => (Fin.append_right _ _ b).symm
  simp only [h]
  exact continuous_pi fun b => (continuous_apply _).comp
    (continuous_const.matrix_mulVec (by fun_prop))

/-- Almost every choice of potentials and currents avoids a null set of values of a surjective
linear function of them. -/
theorem ae_notMem_of_volume_eq_zero {p q : ℕ} {ι : Type*} [Fintype ι]
    {X : ((Fin p → ℝ) × (Fin q → ℝ)) →ₗ[ℝ] ι → ℝ} (hX : Function.Surjective X)
    {N : Set (ι → ℝ)} (hN : volume N = 0) : ∀ᵐ s : (Fin p → ℝ) × (Fin q → ℝ), X s ∉ N := by
  have : (volume : Measure ((Fin p → ℝ) × (Fin q → ℝ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  exact ((ae_comp_linearMap_mem_iff X volume volume hX (measurableSet_toMeasurable _ N).compl).2
    (measure_eq_zero_iff_ae_notMem.1 ((measure_toMeasurable N).trans hN))).mono
    fun s hs h => hs (subset_toMeasurable _ N h)

end Cslib.Electrical.Netlist
