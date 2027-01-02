/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ElementaryBinaryCodes
public import CslibFrontier.Foundations.Data.Code.Hadamard
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.DotProductOrthogonal

/-!
# Self-orthogonality of binary codes

Exercises 2.30–2.33 of [GuruswamiRudraSudan2025]. The binary Hadamard claim needs
at least three message bits. For two bits the two coordinate functions overlap only at
the all-ones vector.
-/

public section

namespace Cslib.Code

open BitString Finset Function Matrix

variable {ι : Type*} [Fintype ι]

/-- Positive definiteness excludes nonzero words in the hull over an ordered field. -/
theorem inf_orthogonal_eq_bot {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (C : Submodule F (ι → F)) : C ⊓ orthogonal C = ⊥ := by
  rw [Submodule.eq_bot_iff]
  exact fun _ hx => dotProduct_self_eq_zero.mp (mem_orthogonal.mp hx.2 _ hx.1)

/-- Even multiplicity makes every binary repetition code self-orthogonal. -/
theorem range_repetitionEncode_le_orthogonal (ι : Type*) [Fintype ι] {r : ℕ} (hr : Even r) :
    LinearMap.range (repetitionEncode ι r) ≤
      orthogonal (LinearMap.range (repetitionEncode ι r)) := by
  rintro _ ⟨x, rfl⟩
  rw [mem_orthogonal]
  rintro _ ⟨y, rfl⟩
  obtain ⟨k, rfl⟩ := hr
  simp [dotProduct, Fintype.sum_prod_type, repetitionEncode_apply, BooleanRing.add_self]

/-- Two copies give a self-dual code, including a nonzero common word for every
nonempty message index type. -/
theorem orthogonal_range_repetitionEncode_two :
    orthogonal (LinearMap.range (repetitionEncode ι 2)) =
      LinearMap.range (repetitionEncode ι 2) := by
  classical
  refine le_antisymm ?_ (range_repetitionEncode_le_orthogonal ι (by decide))
  intro x hx
  refine ⟨fun i => x (i, 0), ?_⟩
  funext ⟨i, j⟩
  rw [repetitionEncode_apply]
  have h : x (i, 0) + x (i, 1) = 0 := by
    simpa [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, repetitionEncode_apply,
      Pi.single_apply, ite_mul, sum_add_distrib] using
        mem_orthogonal.mp hx _ (LinearMap.mem_range_self _ (Pi.single i 1))
  fin_cases j
  · rfl
  · exact (by decide : ∀ a b : Bool, a + b = 0 → a = b) _ _ h

/-- The coordinate functions in a truth table are pairwise orthogonal, even with
themselves, when there is a third bit to toggle. -/
theorem dotProduct_hadamardCode_eq_zero [DecidableEq ι] (h : 3 ≤ Fintype.card ι)
    (x y : ι → Bool) : hadamardCode x ⬝ᵥ hadamardCode y = 0 := by
  simp only [dotProduct, hadamardCode_apply, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  have hlt : #({i, j} : Finset ι) < #(univ : Finset ι) := by
    rw [card_univ]
    exact lt_of_le_of_lt (card_insert_le _ _) (by simp only [card_singleton]; omega)
  obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_insert, mem_singleton, not_or] at hk
  refine sum_involution (fun v _ => update v k (!v k)) ?_ ?_ (fun _ _ => mem_univ _) ?_
  · intro v _
    simp [Ne.symm hk.1, Ne.symm hk.2, BooleanRing.add_self]
  · intro v _ _ he
    simpa using congrFun he k
  · intro v _
    simp

/-- The generator-weight bound is sharp at every positive dimension and distance.
Replicating the identity columns gives exactly one nonzero entry per output. -/
theorem exists_generator_weight_eq (ι : Type*) [Fintype ι] [Nonempty ι] {d : ℕ} (hd : 0 < d) :
    ∃ G : Matrix ι (ι × Fin d) Bool, Injective (fun x => x ᵥ* G) ∧
      minDist (Set.range (fun x => x ᵥ* G)) = d ∧
      #{p : ι × (ι × Fin d) | G p.1 p.2 = true} = Fintype.card ι * d := by
  classical
  let G : Matrix ι (ι × Fin d) Bool := Matrix.of fun i p => if p.1 = i then 1 else 0
  have he : (fun x => x ᵥ* G) = repetitionEncode ι d := by
    funext x p
    simp [Matrix.vecMul, dotProduct, G, mul_ite, repetitionEncode_apply]
  refine ⟨G, he.symm ▸ repetitionEncode_injective hd, ?_, ?_⟩
  · rw [he, minDist_range_repetitionEncode hd]
  · rw [card_filter, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    simp [G, show (1 : Bool) = true from rfl, Bool.zero_eq_false]

end Cslib.Code
