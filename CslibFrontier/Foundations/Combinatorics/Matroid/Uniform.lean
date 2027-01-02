/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Combinatorics.Matroid.IndepAxioms

/-!
# Uniform matroids

The same cardinality constraint describes a selection capacity and a choice of
columns for a square assignment problem.
-/

public section

namespace Cslib.ForMathlib.Matroid

/-- The `k`-uniform matroid on `E`: every finite subset of cardinality at most `k` is
independent. -/
noncomputable def uniformMatroid (E : Type*) (k : ℕ) : Matroid E :=
  letI := Classical.decEq E
  (IndepMatroid.ofFinset Set.univ (fun I : Finset E => I.card ≤ k)
    (show (∅ : Finset E).card ≤ k by simp)
    (fun _ _ hB hAB => (Finset.card_le_card hAB).trans hB)
    (fun I J _ hJ hlt => by
      have hne : (J \ I).Nonempty := Finset.sdiff_nonempty.mpr fun hJI =>
        not_le_of_gt hlt (Finset.card_le_card hJI)
      obtain ⟨e, he⟩ := hne
      obtain ⟨heJ, heI⟩ := Finset.mem_sdiff.mp he
      exact ⟨e, heJ, heI, by rw [Finset.card_insert_of_notMem heI]; omega⟩)
    (fun _ _ => Set.subset_univ _)).matroid

@[simp] theorem uniformMatroid_ground (E : Type*) (k : ℕ) :
    (uniformMatroid E k).E = Set.univ := by
  classical
  unfold uniformMatroid
  rw [IndepMatroid.matroid_E, IndepMatroid.ofFinset_E]

@[simp] theorem uniformMatroid_indep_finset_iff {E : Type*} {k : ℕ} {I : Finset E} :
    (uniformMatroid E k).Indep (I : Set E) ↔ I.card ≤ k := by
  classical
  unfold uniformMatroid
  rw [IndepMatroid.matroid_Indep, IndepMatroid.ofFinset_indep]

/-- If the capacity fits in the ground set, bases are exactly the sets of that size. -/
theorem uniformMatroid_isBase_finset_iff {E : Type*} [Fintype E] {k : ℕ}
    (hk : k ≤ Fintype.card E) (S : Finset E) :
    (uniformMatroid E k).IsBase S ↔ S.card = k := by
  classical
  have base : ∀ T : Finset E, T.card = k → (uniformMatroid E k).IsBase T := by
    intro T ht
    apply (uniformMatroid_indep_finset_iff.mpr ht.le).isBase_of_forall_insert
    intro e he
    rw [← Finset.coe_insert, uniformMatroid_indep_finset_iff,
      Finset.card_insert_of_notMem he.2, ht]
    exact Nat.not_succ_le_self _
  refine ⟨fun hs => ?_, base S⟩
  obtain ⟨T, _, ht⟩ := Finset.exists_subset_card_eq (s := Finset.univ) hk
  simpa [ht] using hs.ncard_eq_ncard_of_isBase (base T ht)

end Cslib.ForMathlib.Matroid
