/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Finite.Defs
public import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Two-sided ideals of endomorphisms on a finite simple module

By Jacobson density (`Module.Finite.toModuleEnd_moduleEnd_surjective`), if a finite additive
commutative group `α` is a simple module over a subring `R ≤ AddMonoid.End α`, then any additive
subgroup `T ≤ AddMonoid.End α` closed under two-sided multiplication by `R` and containing a
nonzero element of `R` contains the identity endomorphism.

## Main results

* `Cslib.ForMathlib.one_mem_of_isSimpleModule_of_twoSided`: a nonzero two-sided `R`-bimodule
  subgroup `T ≤ AddMonoid.End α` meeting `R` nontrivially contains `1`.
-/

public section

namespace Cslib.ForMathlib

/-- By Jacobson density on a finite simple module `α` over a subring `R ≤ AddMonoid.End α`,
any additive subgroup `T ≤ AddMonoid.End α` closed under two-sided multiplication by `R` and
containing a nonzero element of `R` contains the identity endomorphism. -/
theorem one_mem_of_isSimpleModule_of_twoSided {α : Type*} [AddCommGroup α] [Finite α]
    (R : Subring (AddMonoid.End α)) [IsSimpleModule R α]
    (T : AddSubgroup (AddMonoid.End α))
    (hideal : ∀ {r : AddMonoid.End α}, r ∈ R → ∀ e ∈ T, r * e ∈ T ∧ e * r ∈ T)
    {e₀ : AddMonoid.End α} (he₀R : e₀ ∈ R) (he₀T : e₀ ∈ T) (he₀ne : e₀ ≠ 0) :
    (1 : AddMonoid.End α) ∈ T := by
  classical
  let D := Module.End R α
  have : Nontrivial α := IsSimpleModule.nontrivial R α
  have : Module.Finite D α := Module.Finite.of_finite
  let b := Module.Basis.ofVectorSpace D α
  have : Finite (Module.Basis.ofVectorSpaceIndex D α) := Finite.of_injective b b.injective
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex D α) := Fintype.ofFinite _
  obtain ⟨v, hv⟩ : ∃ v : α, e₀ v ≠ 0 :=
    not_forall.mp fun h => he₀ne (DFunLike.ext _ _ h)
  let r (i : Module.Basis.ofVectorSpaceIndex D α) : Module.End D α :=
    { toFun := fun x => b.repr x i • v
      map_add' := fun x y => by simp only [map_add, add_apply, add_smul]
      map_smul' := fun d x => by
        simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
          RingHom.id_apply] }
  choose l hl using fun i => IsSimpleModule.toSpanSingleton_surjective (Module.End D α) hv (b i)
  choose L hL using fun i =>
    Module.Finite.toModuleEnd_moduleEnd_surjective (R := R) (M := α) (l i)
  choose R' hR' using fun i =>
    Module.Finite.toModuleEnd_moduleEnd_surjective (R := R) (M := α) (r i)
  let s : R := ∑ i, L i * ⟨e₀, he₀R⟩ * R' i
  have hs_end : Module.toModuleEnd (Module.End R α) (S := R) α s = LinearMap.id := by
    refine b.ext fun j => ?_
    simp only [s, map_sum, map_mul, LinearMap.sum_apply, mul_apply_eq_comp, hL, hR',
      LinearMap.id_apply]
    refine (Finset.sum_eq_single j (fun i _ hij => ?_)
      (fun h => (h (Finset.mem_univ j)).elim)).trans ?_
    · change l i (e₀ (b.repr (b j) i • v)) = 0
      rw [b.repr_self, Finsupp.single_eq_of_ne hij, zero_smul, map_zero, map_zero]
    · change l j (e₀ (b.repr (b j) j • v)) = b j
      rw [b.repr_self, Finsupp.single_eq_same, one_smul]
      exact hl j
  have hs_eq : (s : AddMonoid.End α) = 1 :=
    DFunLike.ext _ _ fun x => DFunLike.congr_fun hs_end x
  rw [← hs_eq]
  change R.subtype s ∈ T
  simp only [s, map_sum, map_mul, Subring.subtype_apply]
  exact T.sum_mem fun i _ => (hideal (R' i).property _ (hideal (L i).property e₀ he₀T).1).2

end Cslib.ForMathlib
