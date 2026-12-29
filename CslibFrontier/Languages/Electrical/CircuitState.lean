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

Checkers have the unknowns as a list of rationals. `Netlist.nodeVoltage` and `Netlist.storedAt` read
its voltages, charges and fluxes.
-/

public section

open MeasureTheory Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra

namespace Cslib.Electrical.Netlist

/-! ### Voltages, charges and fluxes of listed unknowns -/

section List

variable (c : Netlist)

/-- The voltage `φ_p - φ_q` for the unknowns `z`, which lists the node potentials, then the branch
currents. -/
@[expose] def nodeVoltage (z : List ℚ) (p q : ℕ) : ℚ :=
  potential (fun j : Fin c.nodes => z.getD j 0) p - potential (fun j : Fin c.nodes => z.getD j 0) q

/-- The charge or flux of branch `b`, over the rationals. -/
@[expose] def storedAt (z : List ℚ) (b : ℕ) : ℚ :=
  match (c.branch b).elem with
  | .capacitor C => C * c.nodeVoltage z (c.branch b).pos (c.branch b).neg
  | .inductor L => L * z.getD (c.nodes + b) 0
  | _ => 0

variable {c}

private theorem potential_ratCast {n : ℕ} (φ : Fin n → ℚ) (k : ℕ) :
    potential (fun j => (φ j : ℝ)) k = (potential φ k : ℚ) := by
  unfold potential
  split_ifs <;> simp

/-- A voltage read from the list `z` is that of its real unknowns. -/
theorem nodeVoltage_cast (z : List ℚ) (a b : ℕ) :
    potential (fun j => realOfList c.size z (Fin.castAdd _ j)) a -
      potential (fun j => realOfList c.size z (Fin.castAdd _ j)) b =
        (c.nodeVoltage z a b : ℚ) := by
  rw [nodeVoltage, Rat.cast_sub, ← potential_ratCast, ← potential_ratCast]
  simp [realOfList, ofList_apply]

/-- The charges and fluxes of the real unknowns are those of `storedAt`. -/
theorem stored_realOfList (z : List ℚ) (b : Fin c.branches.length) :
    c.stored (fun j => realOfList c.size z (Fin.castAdd _ j))
      (fun b => realOfList c.size z (Fin.natAdd _ b)) b = (c.storedAt z b : ℚ) := by
  simp only [stored, storedAt, branch_eq, nodeVoltage_cast]
  split <;> simp_all [realOfList, ofList_apply]

end List

/-! ### The state -/

variable {c : Netlist} {κ ρ : Type*} [Fintype κ] [Fintype ρ] [DecidableEq κ] [DecidableEq ρ]

/-- Potentials and currents as one vector of unknowns. -/
private noncomputable def appendEquiv (p q : ℕ) :
    ((Fin p → ℝ) × (Fin q → ℝ)) ≃ₗ[ℝ] (Fin (p + q) → ℝ) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin p) (Fin q) ℝ ℝ).symm ≪≫ₗ
    LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv.symm

private theorem appendEquiv_apply {p q : ℕ} (s : (Fin p → ℝ) × (Fin q → ℝ)) :
    appendEquiv p q s = Fin.append s.1 s.2 := by
  obtain ⟨φ, i⟩ := s
  exact funext (Fin.addCases (fun j => by simp [appendEquiv]) fun b => by simp [appendEquiv])

/-- The state is a surjective linear function of the potentials and currents. -/
theorem exists_stateMap (D : c.mna.IndexOneDecoupling κ ρ) :
    ∃ X : ((Fin c.nodes → ℝ) × (Fin c.branches.length → ℝ)) →ₗ[ℝ] κ → ℝ, Function.Surjective X ∧
      ∀ s, X s = D.Q₁' *ᵥ (Fin.append s.1 s.2 : Fin c.size → ℝ) := by
  refine ⟨D.Q₁'.mulVecLin ∘ₗ (appendEquiv c.nodes c.branches.length).toLinearMap,
    fun x => ?_, fun s => congrArg (D.Q₁' *ᵥ ·) (appendEquiv_apply s)⟩
  refine ⟨(fun j => (D.Q₁ *ᵥ x) (Fin.castAdd _ j), fun b => (D.Q₁ *ᵥ x) (Fin.natAdd _ b)), ?_⟩
  refine (congrArg (D.Q₁' *ᵥ ·) (appendEquiv_apply _)).trans ?_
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

/-- The charges and fluxes are linear in the potentials and currents. -/
theorem isLinearMap_stored (c : Netlist) :
    IsLinearMap ℝ fun s : (Fin c.nodes → ℝ) × (Fin c.branches.length → ℝ) => c.stored s.1 s.2 := by
  have h (s : (Fin c.nodes → ℝ) × (Fin c.branches.length → ℝ)) :
      c.stored s.1 s.2 = fun b => (c.mna.E *ᵥ Fin.append s.1 s.2) (Fin.natAdd _ b) := by
    rw [c.mna_E_mulVec_append]
    exact funext fun b => (Fin.append_right _ _ b).symm
  simp only [h, ← appendEquiv_apply]
  exact ((LinearMap.funLeft ℝ ℝ (Fin.natAdd c.nodes)) ∘ₗ c.mna.E.mulVecLin ∘ₗ
    (appendEquiv c.nodes c.branches.length).toLinearMap).isLinear

/-- The charges and fluxes are continuous in the potentials and currents. -/
theorem continuous_stored (c : Netlist) :
    Continuous fun s : (Fin c.nodes → ℝ) × (Fin c.branches.length → ℝ) => c.stored s.1 s.2 :=
  ((isLinearMap_stored c).mk' _).continuous_of_finiteDimensional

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
