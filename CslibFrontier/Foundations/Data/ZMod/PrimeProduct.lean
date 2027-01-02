/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.Foundations.Data.ZMod.PrimeSplitting
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Additive-subgroup parametrization and weighted sums in finite prime-field products

For a finite index type `κ` and moduli `q : κ → ℕ`, this module provides single-prime weighted-sum
functionals on `∀ j : κ, ZMod (q j)` and an injective additive parametrization of every additive
subgroup `H : AddSubgroup (∀ j : κ, ZMod (q j))` when every `q j` is prime:

1. **Weighted sums** (`primeWeightedSum`, `primeWeightedSum_apply`, `primeWeightedSum_eq_zero`,
   `primeWeightedSum_surjective`): additive homomorphisms summing `c j hj * (hj ▸ a j)` over the
   modulus-`p` coordinates, surjective whenever `p` is prime and some coefficient is nonzero.
2. **Prime-product additive subgroups** (`primeBlock_addEquiv_fin`,
   `primeProduct_addSubgroup_equiv`): decomposing `H` into its prime-isotypic blocks via
   `Cslib.ForMathlib.ZMod.primeBlockSubgroup` and `mem_addSubgroup_iff_forall_primeBlock`,
   choosing a `ZMod p`-basis in each block via `AddSubgroup.toZModSubmodule` and `Module.finBasis`,
   and reassembling yields an injective `AddMonoidHom` from `∀ r : Fin k', ZMod (p r)` onto `H`
   with `p r ∈ Set.range q`, `k' ≤ Fintype.card κ`, and `k' < Fintype.card κ` whenever `H ≠ ⊤`.

## Main definitions

* `Cslib.ForMathlib.ZMod.primeWeightedSum`: additive homomorphism summing `c j hj * (hj ▸ a j)`
  over all coordinates `j` satisfying `q j = p`.

## Main results

* `Cslib.ForMathlib.ZMod.primeWeightedSum_eq_zero`: vanishing when all coefficients are zero.
* `Cslib.ForMathlib.ZMod.primeWeightedSum_surjective`: surjectivity for prime `p` when at least one
  coefficient is nonzero.
* `Cslib.ForMathlib.ZMod.primeBlock_addEquiv_fin`: injective additive parametrization of an
  additive subgroup of `ι → ZMod p` (`p` prime) by `Fin d → ZMod p` with `d ≤ Fintype.card ι`
  (strict when proper).
* `Cslib.ForMathlib.ZMod.primeProduct_addSubgroup_equiv`: injective additive parametrization of an
  additive subgroup of `∀ j : κ, ZMod (q j)` (all `q j` prime) by a finite product of at most
  `Fintype.card κ` prime fields (strictly fewer when proper).
-/

public section

namespace Cslib.ForMathlib.ZMod

/-- Additive homomorphism on `∀ j : κ, ZMod (q j)` summing `c j hj * (hj ▸ a j)` over all
coordinates `j` satisfying `q j = p`. -/
def primeWeightedSum {κ : Type*} [Fintype κ] {q : κ → ℕ} {p : ℕ}
    (c : ∀ j : κ, q j = p → ZMod p) : (∀ j : κ, ZMod (q j)) →+ ZMod p where
  toFun a := ∑ j : κ, if hj : q j = p then c j hj * (hj ▸ a j) else 0
  map_zero' := Finset.sum_eq_zero fun j _ => by
    split_ifs with hj
    · cases hj
      exact mul_zero _
    · rfl
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · cases hj
      exact mul_add _ _ _
    · exact (add_zero 0).symm

/-- Evaluation of `primeWeightedSum c` on a tuple `a`. -/
@[simp] theorem primeWeightedSum_apply {κ : Type*} [Fintype κ] {q : κ → ℕ} {p : ℕ}
    (c : ∀ j : κ, q j = p → ZMod p) (a : ∀ j : κ, ZMod (q j)) :
    primeWeightedSum c a = ∑ j : κ, if hj : q j = p then c j hj * (hj ▸ a j) else 0 :=
  (rfl)

/-- `primeWeightedSum c` vanishes identically when all its coefficients are zero. -/
theorem primeWeightedSum_eq_zero {κ : Type*} [Fintype κ] {q : κ → ℕ} {p : ℕ}
    {c : ∀ j : κ, q j = p → ZMod p} (hc : ∀ j hj, c j hj = 0) (a : ∀ j : κ, ZMod (q j)) :
    primeWeightedSum c a = 0 := by
  rw [primeWeightedSum_apply]
  exact Finset.sum_eq_zero fun j _ => by
    split_ifs with hj
    · rw [hc j hj, zero_mul]
    · rfl

/-- A `ZMod p`-linear functional (`p` prime) on `∀ j : κ, ZMod (q j)` restricted to modulus-`p`
coordinates is surjective whenever at least one coefficient is nonzero. -/
theorem primeWeightedSum_surjective {κ : Type*} [Fintype κ] {q : κ → ℕ}
    {p : ℕ} (hp : p.Prime)
    (c : ∀ j : κ, q j = p → ZMod p) (hc : ∃ (j₀ : κ) (hj₀ : q j₀ = p), c j₀ hj₀ ≠ 0) :
    Function.Surjective (primeWeightedSum c) := by
  classical
  obtain ⟨j₀, rfl, hc₀⟩ := hc
  have : Fact (q j₀).Prime := ⟨hp⟩
  intro b
  refine ⟨Pi.single j₀ ((c j₀ rfl)⁻¹ * b), ?_⟩
  rw [primeWeightedSum_apply, Finset.sum_eq_single j₀]
  · simp only [↓reduceDIte, Pi.single_eq_same, ← mul_assoc, mul_inv_cancel₀ hc₀, one_mul]
  · intro j _ hj
    simp only [Pi.single_eq_of_ne hj]
    split_ifs with hj'
    · rw [(by rintro _ rfl; rfl : ∀ {n : ℕ} (h : n = q j₀),
        (h ▸ (0 : ZMod n) : ZMod (q j₀)) = 0) hj', mul_zero]
    · rfl
  · exact fun hj => absurd (Finset.mem_univ j₀) hj

/-- Every additive subgroup `W` of a finite prime-field power `ι → ZMod p` is the range of an
injective `AddMonoidHom` from `Fin d → ZMod p` with `d ≤ Fintype.card ι` (and `d < Fintype.card ι`
whenever `W ≠ ⊤`), via `AddSubgroup.toZModSubmodule` and `Module.finBasis`. -/
theorem primeBlock_addEquiv_fin {ι : Type*} [Fintype ι] {p : ℕ} (hp : p.Prime)
    (W : AddSubgroup (ι → ZMod p)) :
    ∃ (d : ℕ) (ψ : (Fin d → ZMod p) →+ (ι → ZMod p)),
      d ≤ Fintype.card ι ∧ (W ≠ ⊤ → d < Fintype.card ι) ∧
      Function.Injective ψ ∧ Set.range ψ = (W : Set (ι → ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  let V : Submodule (ZMod p) (ι → ZMod p) := AddSubgroup.toZModSubmodule p W
  let b := Module.finBasis (ZMod p) V
  refine ⟨Module.finrank (ZMod p) V,
    (V.subtype.comp b.equivFun.symm.toLinearMap).toAddMonoidHom, ?_, ?_, ?_, ?_⟩
  · simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le V
  · intro hW
    have hV : V ≠ ⊤ := fun h => hW <| by
      simpa only [V, map_top] using (AddSubgroup.toZModSubmodule p).injective h
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_lt hV
  · exact V.injective_subtype.comp b.equivFun.symm.injective
  · simp only [LinearMap.toAddMonoidHom_coe, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
      Set.range_comp, EquivLike.range_eq_univ, Set.image_univ, ← LinearMap.coe_range,
      Submodule.range_subtype]
    rfl

/-- Every additive subgroup `H` of a finite product of prime fields `∀ j : κ, ZMod (q j)` admits an
injective additive parametrization `ψ : (∀ r : Fin k', ZMod (p r)) →+ (∀ j : κ, ZMod (q j))` with
all moduli `p r` in `Set.range q`, `k' ≤ Fintype.card κ`, and `k' < Fintype.card κ` when
`H ≠ ⊤`. -/
theorem primeProduct_addSubgroup_equiv {κ : Type*} [Fintype κ]
    {q : κ → ℕ} (hq : ∀ j, (q j).Prime)
    (H : AddSubgroup (∀ j : κ, ZMod (q j))) :
    ∃ (k' : ℕ) (p : Fin k' → ℕ)
      (ψ : (∀ r : Fin k', ZMod (p r)) →+ (∀ j : κ, ZMod (q j))),
      (∀ r, p r ∈ Set.range q) ∧ k' ≤ Fintype.card κ ∧
      (H ≠ ⊤ → k' < Fintype.card κ) ∧
      Function.Injective ψ ∧ Set.range ψ = (H : Set (∀ j : κ, ZMod (q j))) := by
  classical
  have : ∀ j, Fact (q j).Prime := fun j => ⟨hq j⟩
  let P := Finset.univ.image q
  have hp_mem (p : P) : p.val ∈ Set.range q :=
    (Finset.mem_image.mp p.property).imp fun _ h => h.2
  choose d ψ_p hd_le hd_lt hψ_inj hψ_range using fun p : P =>
    primeBlock_addEquiv_fin (let ⟨j, hj⟩ := hp_mem p; hj ▸ hq j) (primeBlockSubgroup q p.val H)
  let e := (Fintype.equivFin (Σ p : P, Fin (d p))).symm
  let equivBlocks :
      ((r : Fin (Fintype.card (Σ p : P, Fin (d p)))) → ZMod (e r).fst.val) ≃+
        ((p : P) → Fin (d p) → ZMod p.val) :=
    AddEquiv.symm
      { (Equiv.piCurry fun p (_ : Fin (d p)) => ZMod p.val).symm.trans
          (Equiv.piCongrLeft' (fun x : Σ p : P, Fin (d p) => ZMod x.fst.val) e.symm) with
        map_add' := fun _ _ => rfl }
  let sumBlocks : ((p : P) → Fin (d p) → ZMod p.val) →+ (∀ j : κ, ZMod (q j)) :=
    { toFun := fun y => ∑ p : P, primeBlockEmbed q p.val (ψ_p p (y p))
      map_zero' := by simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero]
      map_add' := fun _ _ => by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib] }
  have hcard : (∑ p : P, Fintype.card {j : κ // q j = p.val}) = Fintype.card κ := by
    simp only [Fintype.card_subtype, Finset.univ_eq_attach]
    rw [Finset.sum_attach P fun p => (Finset.univ.filter fun j : κ => q j = p).card,
      Finset.sum_card_fiberwise_eq_card_filter]
    simp [P]
  have hsum_at (y : (p : P) → Fin (d p) → ZMod p.val) (p : P) (j : {j : κ // q j = p.val}) :
      sumBlocks y j.val = primeBlockEmbed q p.val (ψ_p p (y p)) j.val := by
    simp only [sumBlocks, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.sum_apply]
    refine Finset.sum_eq_single p (fun p' _ hp' => ?_) (fun hp => absurd (Finset.mem_univ p) hp)
    simp only [primeBlockEmbed_apply,
      show q j.val ≠ p'.val from fun h => hp' (Subtype.ext (j.property.symm.trans h)).symm,
      ↓reduceDIte]
  refine ⟨_, fun r => (e r).fst.val, sumBlocks.comp equivBlocks.toAddMonoidHom,
    fun r => hp_mem (e r).fst, ?_, ?_, ?_, ?_⟩
  · simpa only [Fintype.card_sigma, Fintype.card_fin, ← hcard] using
      Finset.sum_le_sum fun p _ => hd_le p
  · intro hH
    obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr hH)
    obtain ⟨p₀, ⟨j₀, rfl⟩, hzp₀⟩ := by
      simpa only [mem_addSubgroup_iff_forall_primeBlock q (Set.finite_range q) H,
        not_forall, Classical.not_imp] using hz
    simpa only [Fintype.card_sigma, Fintype.card_fin, ← hcard] using Finset.sum_lt_sum
      (fun p' _ => hd_le p') ⟨⟨q j₀, Finset.mem_image_of_mem q (Finset.mem_univ j₀)⟩,
        Finset.mem_univ _, hd_lt _ fun ht => hzp₀ (ht ▸ AddSubgroup.mem_top _)⟩
  · rw [AddMonoidHom.coe_comp]
    refine Function.Injective.comp (fun y₁ y₂ hy => funext fun ⟨p, hp⟩ =>
      hψ_inj _ (funext fun ⟨j, hj⟩ => ?_)) equivBlocks.injective
    dsimp only at hj ⊢
    subst hj
    simpa only [hsum_at _ ⟨q j, hp⟩ ⟨j, rfl⟩, primeBlockEmbed_apply, ↓reduceDIte] using
      congrFun hy j
  · rw [AddMonoidHom.coe_comp, Set.range_comp, AddEquiv.coe_toAddMonoidHom,
      EquivLike.range_eq_univ, Set.image_univ]
    refine Set.ext fun z => ⟨fun ⟨y, hy⟩ => hy ▸ H.sum_mem fun p _ =>
        mem_primeBlockSubgroup.mp ((hψ_range p).subset ⟨_, rfl⟩), fun hz => ?_⟩
    choose y hy using fun p : P => (hψ_range p).symm.subset <|
      (mem_addSubgroup_iff_forall_primeBlock q (Set.finite_range q) H z).mp hz p.val (hp_mem p)
    exact ⟨y, funext fun j => by
      rw [hsum_at y ⟨q j, Finset.mem_image_of_mem q (Finset.mem_univ j)⟩ ⟨j, rfl⟩, hy]
      simp only [primeBlockEmbed_apply, primeBlockProj_apply, ↓reduceDIte]⟩

end Cslib.ForMathlib.ZMod

end
