/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.Linear
import CslibFrontier.Foundations.LinearAlgebra.Matrix.DotProductOrthogonal
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount

/-!
# Evaluation of linear forms on the whole space

In Exercise 2.22 of [GuruswamiRudraSudan2025] the displayed matrix must be a generator
to give the stated parameters. Its columns run over the entire message space, including
zero. Exercise 2.34 characterizes codes obtained by keeping distinct columns.
-/

public section

namespace Cslib.Code

open Matrix Module Finset

variable {κ ι F : Type*} [Fintype κ] [Field F]

/-- The generalized Hadamard code evaluates each linear form on every vector. -/
def linearHadamard (F κ : Type*) [Field F] [Fintype κ] : Submodule F ((κ → F) → F) :=
  LinearMap.range (Matrix.of (id : (κ → F) → κ → F)).mulVecLin

theorem mem_linearHadamard {w : (κ → F) → F} :
    w ∈ linearHadamard F κ ↔ ∃ m, (fun v => v ⬝ᵥ m) = w := Iff.rfl

theorem finrank_linearHadamard :
    finrank F (linearHadamard F κ) = Fintype.card κ := by
  unfold linearHadamard
  rw [LinearMap.finrank_range_of_inj, finrank_pi]
  intro x y h
  exact dotProduct_eq x y fun u => by
    rw [dotProduct_comm, dotProduct_comm y]
    exact congrFun h u

/-- A code is a puncturing of the full evaluation code whenever distinct positions
are distinguished by some codeword. The embedding itself gives the length bound. -/
theorem exists_punctureLinear_linearHadamard [Finite ι] (C : Submodule F (ι → F))
    (h : ∀ i j, (∀ x ∈ C, x i = x j) → i = j) :
    ∃ e : ι ↪ (Fin (finrank F C) → F),
      punctureLinear (linearHadamard F (Fin (finrank F C))) e = C := by
  obtain ⟨G, hG⟩ := BitString.exists_range_vecMulLinear_eq C
  have hi : Function.Injective G.col := by
    intro i j hij
    apply h
    rw [← hG]
    rintro _ ⟨x, rfl⟩
    exact congrArg (x ⬝ᵥ ·) hij
  refine ⟨⟨G.col, hi⟩, ?_⟩
  ext w
  rw [mem_punctureLinear]
  conv_rhs => rw [← hG, LinearMap.mem_range]
  have he (m : Fin (finrank F C) → F) :
      (fun v => v ⬝ᵥ m) ∘ G.col = G.vecMulLinear m :=
    funext fun i => dotProduct_comm _ _
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨m, rfl⟩ := mem_linearHadamard.mp hy
    exact ⟨m, (he m).symm⟩
  · rintro ⟨m, rfl⟩
    exact ⟨_, mem_linearHadamard.mpr ⟨m, rfl⟩, he m⟩

variable [Fintype F] [DecidableEq F] [DecidableEq κ]

/-- All nonzero linear forms vanish on exactly a fraction `1/q` of the coordinates. -/
theorem hammingNorm_linearHadamard {w : (κ → F) → F} (hw : w ∈ linearHadamard F κ)
    (hne : w ≠ 0) :
    hammingNorm w = Fintype.card F ^ Fintype.card κ - Fintype.card F ^ (Fintype.card κ - 1) := by
  obtain ⟨m, rfl⟩ := mem_linearHadamard.mp hw
  have hm : m ≠ 0 := fun h => hne (by ext; simp [h])
  have h := card_filter_add_card_filter_not (s := univ) (fun v => v ⬝ᵥ m = 0)
  rw [card_filter_dotProduct_eq hm, card_univ, Fintype.card_fun] at h
  exact Nat.eq_sub_of_add_eq' h

theorem minDist_linearHadamard [Nonempty κ] :
    minDist (linearHadamard F κ : Set ((κ → F) → F)) =
      ↑(Fintype.card F ^ Fintype.card κ - Fintype.card F ^ (Fintype.card κ - 1)) := by
  refine le_antisymm ?_ ((le_minDist_iff_hammingNorm _).mpr fun w hw hn => ?_)
  · have ht : linearHadamard F κ ≠ ⊥ := by
      intro h
      have hf := finrank_linearHadamard (F := F) (κ := κ)
      rw [h, finrank_bot] at hf
      exact Fintype.card_pos.ne hf
    obtain ⟨w, hw, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ht
    rw [← hammingNorm_linearHadamard hw hn]
    exact (le_minDist_iff_hammingNorm _).mp le_rfl w hw hn
  · rw [hammingNorm_linearHadamard hw hn]

end Cslib.Code
