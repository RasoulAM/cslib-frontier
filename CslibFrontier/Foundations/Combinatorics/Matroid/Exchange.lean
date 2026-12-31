/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Combinatorics.Matroid.Circuit

/-!
# Symmetric basis exchange

Intersect the fundamental circuit and cocircuit of the specified element to obtain
one exchange partner that works in both directions.
-/

public section

namespace Cslib.ForMathlib.Matroid

/-- **Symmetric basis exchange**: for any two bases `B₁, B₂` of `M` and `e ∈ B₂ \ B₁`, there exists
`x ∈ B₁ \ B₂` such that both `insert e (B₁ \ {x})` and `insert x (B₂ \ {e})` are bases of `M`. -/
theorem exists_symm_exchange {E : Type*} {M : Matroid E} {B₁ B₂ : Set E}
    (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂) {e : E} (heB₂ : e ∈ B₂) (heB₁ : e ∉ B₁) :
    ∃ x ∈ B₁, x ∉ B₂ ∧ M.IsBase (insert e (B₁ \ {x})) ∧ M.IsBase (insert x (B₂ \ {e})) := by
  have heE : e ∈ M.E := hB₂.subset_ground heB₂
  have hC : M.IsCircuit (M.fundCircuit e B₁) := hB₁.fundCircuit_isCircuit heE heB₁
  have hK : M.IsCocircuit (M.fundCocircuit e B₂) := Matroid.fundCocircuit_isCocircuit heB₂ hB₂
  have heCK : e ∈ M.fundCircuit e B₁ ∩ M.fundCocircuit e B₂ :=
    ⟨M.mem_fundCircuit e B₁, M.mem_fundCocircuit e B₂⟩
  obtain ⟨x, ⟨hxC, hxK⟩, hxe⟩ := (hC.isCocircuit_inter_nontrivial hK ⟨e, heCK⟩).exists_ne e
  have hxB₁ : x ∈ B₁ := by
    have := M.fundCircuit_subset_insert e B₁ hxC
    exact (Set.mem_insert_iff.mp this).resolve_left hxe
  have hxB₂ : x ∉ B₂ := by
    have := M.fundCocircuit_subset_insert_compl e B₂ hxK
    exact ((Set.mem_insert_iff.mp this).resolve_left hxe).2
  have hind₁ : M.Indep (insert e B₁ \ {x}) :=
    (hB₁.indep.mem_fundCircuit_iff (by rwa [hB₁.closure_eq]) heB₁).mp hxC
  have hxC₂ : e ∈ M.fundCircuit x B₂ := (hB₂.mem_fundCocircuit_iff_mem_fundCircuit).mp hxK
  have hind₂ : M.Indep (insert x B₂ \ {e}) :=
    (hB₂.indep.mem_fundCircuit_iff
      (by rw [hB₂.closure_eq]; exact hB₁.subset_ground hxB₁) hxB₂).mp hxC₂
  have hb₁ : M.IsBase (insert e (B₁ \ {x})) := by
    rw [Set.insert_sdiff_singleton_comm hxe.symm]
    exact hB₁.exchange_isBase_of_indep' hxB₁ heB₁ hind₁
  have hb₂ : M.IsBase (insert x (B₂ \ {e})) := by
    rw [Set.insert_sdiff_singleton_comm hxe]
    exact hB₂.exchange_isBase_of_indep' heB₂ hxB₂ hind₂
  exact ⟨x, hxB₁, hxB₂, hb₁, hb₂⟩

end Cslib.ForMathlib.Matroid
