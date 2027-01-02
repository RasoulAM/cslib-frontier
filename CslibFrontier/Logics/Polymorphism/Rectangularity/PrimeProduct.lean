/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.ZMod.PrimeSplitting
public import CslibFrontier.Logics.Polymorphism.Critical
public import CslibFrontier.Logics.Polymorphism.PCLinear.AffineSum
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.Foundations.Algebra.Group.ShiftAddSubgroup
import CslibFrontier.Foundations.Data.ZMod.PrimeProduct
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Meet-Irreducible Hyperplanes in Prime-Field Product Algebras

This submodule isolates the `IdemAlg`-specific affine-Maltsev and meet-irreducible hyperplane
results for finite products of prime-field coordinatewise-sum `wnuSig m` algebras
`∀ j : κ, ZMod (q j)` (for prime moduli `q j` satisfying `m • a = a`, equivalently `q j ∣ m - 1`).
The underlying pure `ZMod`/`AddSubgroup` splitting, weighted-sum, and basis-parametrization
infrastructure lives in `CslibFrontier.Foundations.Data.ZMod.PrimeSplitting` and
`CslibFrontier.Foundations.Data.ZMod.PrimeProduct`.

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.maltsev_mem_of_pi_sum`: every subalgebra of a product of
  coordinatewise-sum `wnuSig m` algebras (`2 ≤ m`) is closed under `t - u + v`.
* `Cslib.Logic.Polymorphism.IdemAlg.maltsev_image_of_map_sum`: image of a subalgebra under a map
  sending `wnuOp m` (`2 ≤ m`) to coordinatewise sum is closed under `a - b + c`.
* `Cslib.Logic.Polymorphism.IdemAlg.exists_primeFunctional_of_meetIrred`: every nonempty
  meet-irreducible subalgebra of a `wnuSig m` algebra (`2 ≤ m`) embedded injectively into an
  arbitrary product of prime fields is cut out by a single-prime `ZMod q`-linear functional on the
  modulus-`q` block.
* `Cslib.Logic.Polymorphism.IdemAlg.primeProduct_isMeetIrred_iff_hyperplane`: equivalence between
  meet-irreducible subalgebras (when nonempty, `2 ≤ m`) and single-prime nonzero affine
  hyperplanes (without requiring `IsSubdirectPi`).

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
-/

namespace Cslib.Logic.Polymorphism.IdemAlg

open Cslib.ForMathlib.AddSubgroup Cslib.ForMathlib.ZMod

universe u

public section

/-- Every subalgebra of a product of coordinatewise-sum `wnuSig m` algebras (`2 ≤ m`) is closed
under the affine-Maltsev operation `t - u + v`. -/
theorem maltsev_mem_of_pi_sum {m : ℕ} [NeZero m] (hm : 2 ≤ m) {κ : Type*}
    {β : κ → Type*} [∀ j, AddCommGroup (β j)] {hsum : ∀ (j : κ) (a : β j), m • a = a}
    {S : Set (∀ j, β j)}
    (hS : (IdemAlg.pi fun j => addCommGroupWNUAlg m (β j) (hsum j)).IsSubalg S)
    (t u v : ∀ j, β j) (ht : t ∈ S) (hu : u ∈ S) (hv : v ∈ S) :
    t - u + v ∈ S :=
  let ⟨_, hw, heq⟩ := maltsev_mem_of_map_sum hm
    (A := IdemAlg.pi fun j => addCommGroupWNUAlg m (β j) (hsum j)) (f := id)
    (fun x => funext fun j => (Finset.sum_apply j Finset.univ x).symm) hS ht hu hv
  heq ▸ hw

/-- The image of a subalgebra under a map sending `wnuOp m` (`2 ≤ m`) to coordinatewise sum is
closed under `a - b + c`. -/
theorem maltsev_image_of_map_sum {m : ℕ} [NeZero m] (hm : 2 ≤ m) {γ β : Type*}
    [AddCommGroup β] {B : IdemAlg (wnuSig m) γ} {ψ : γ → β}
    (hψ : ∀ x : Fin m → γ, ψ (B.op (wnuOp m) x) = ∑ r : Fin m, ψ (x r))
    {S : Set γ} (hS : B.IsSubalg S) :
    ∀ a b c, a ∈ ψ '' S → b ∈ ψ '' S → c ∈ ψ '' S → a - b + c ∈ ψ '' S := by
  rintro _ _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
  obtain ⟨r, hr, hre⟩ := maltsev_mem_of_map_sum hm hψ hS hu hv hw
  exact ⟨r, hr, hre⟩

end

/-! ### Internal single-prime hyperplane helpers -/

/-- Pulling back a shifted additive subgroup `M` along a map sending `wnuOp m` to coordinatewise
sum yields a subalgebra. -/
private theorem isSubalg_preimage_sub_addSubgroup {m : ℕ} [NeZero m] {γ β : Type*}
    [AddCommGroup β] {B : IdemAlg (wnuSig m) γ} (ψ : γ → β)
    (hψ : ∀ x : Fin m → γ, ψ (B.op (wnuOp m) x) = ∑ r : Fin m, ψ (x r))
    (t₀ : γ) (M : AddSubgroup β) :
    B.IsSubalg {t | ψ t - ψ t₀ ∈ M} := by
  rintro n ⟨hnm⟩ x hx
  subst n
  have ht₀ : ∑ _ : Fin m, ψ t₀ = ψ t₀ :=
    (hψ fun _ => t₀).symm.trans (congrArg ψ (B.op_idem (wnuOp m) t₀))
  have heq : ψ (B.op (wnuOp m) x) - ψ t₀ = ∑ r : Fin m, (ψ (x r) - ψ t₀) := by
    rw [hψ, Finset.sum_sub_distrib, ht₀]
  exact show ψ (B.op (wnuOp m) x) - ψ t₀ ∈ M from heq ▸ M.sum_mem fun r _ => hx r

/-- Any meet-irreducible subalgebra `R` cut out by an additive subgroup `H₀` of an arbitrary
(possibly infinite) prime-field power `κ → ZMod q` is cut out by the kernel of a single
`ZMod q`-linear functional (without requiring `Finite κ`). -/
private theorem exists_linearFunctional_of_meetIrred_zmod {m : ℕ} [NeZero m] {γ κ : Type*}
    {B : IdemAlg (wnuSig m) γ} {q : ℕ} (hq : q.Prime) (ψ : γ → (κ → ZMod q))
    (hψ : ∀ x : Fin m → γ, ψ (B.op (wnuOp m) x) = ∑ r : Fin m, ψ (x r))
    {R : Set γ} (hR : B.IsMeetIrredSubalg R) {t₀ : γ} {H₀ : AddSubgroup (κ → ZMod q)}
    (hR_iff : ∀ t, t ∈ R ↔ ψ t - ψ t₀ ∈ H₀) :
    ∃ g : (κ → ZMod q) →ₗ[ZMod q] ZMod q, ∀ t, t ∈ R ↔ g (ψ t - ψ t₀) = 0 := by
  have : Fact q.Prime := ⟨hq⟩
  let S₀ : Submodule (ZMod q) (κ → ZMod q) := AddSubgroup.toZModSubmodule q H₀
  have hS (u : γ) : u ∈ R ↔ ψ u - ψ t₀ ∈ S₀ := hR_iff u
  obtain ⟨t₁, ht₁⟩ : ∃ t₁, t₁ ∉ R := by
    by_contra! h
    exact hR.2.1 (Set.eq_univ_of_forall h)
  let v₁ := ψ t₁ - ψ t₀
  obtain ⟨g, hgv₁, hker⟩ :=
    Submodule.exists_le_ker_of_notMem (p := S₀) (v := v₁) fun h => ht₁ ((hS t₁).mpr h)
  refine ⟨g, fun t => ⟨fun ht => LinearMap.mem_ker.mp (hker ((hS t).mp ht)), fun hgt => ?_⟩⟩
  obtain ⟨c, hc⟩ : ∃ c : ZMod q, ψ t - ψ t₀ - c • v₁ ∈ S₀ := by
    by_contra! hno
    let K (v : κ → ZMod q) := S₀ ⊔ Submodule.span (ZMod q) {v}
    have hEq : R = {u | ψ u - ψ t₀ ∈ K v₁} ∩ {u | ψ u - ψ t₀ ∈ K (ψ t - ψ t₀)} := Set.ext fun u =>
      ⟨fun hu => ⟨Submodule.mem_sup_left ((hS u).mp hu), Submodule.mem_sup_left ((hS u).mp hu)⟩,
       fun ⟨h1, h2⟩ => (hS u).mpr <| by
        simp only [K, Submodule.mem_sup, Submodule.mem_span_singleton] at h1 h2
        obtain ⟨a₁, ha₁, _, ⟨c₁, rfl⟩, he₁⟩ := h1
        obtain ⟨a₂, ha₂, _, ⟨c₂, rfl⟩, he₂⟩ := h2
        by_cases hc₂ : c₂ = 0
        · simpa only [← he₂, hc₂, zero_smul, add_zero] using ha₂
        have hc : c₂ • (ψ t - ψ t₀) = a₁ - a₂ + c₁ • v₁ := by
          rw [← add_sub_cancel_right (c₂ • _) a₂, add_comm (c₂ • _), he₂.trans he₁.symm,
            add_sub_right_comm]
        exact (hno (c₂⁻¹ * c₁) <| (sub_eq_of_eq_add <| by
          simpa only [inv_smul_smul₀ hc₂, smul_add, smul_smul] using congrArg (c₂⁻¹ • ·) hc :
            ψ t - ψ t₀ - (c₂⁻¹ * c₁) • v₁ = c₂⁻¹ • (a₁ - a₂)) ▸
          S₀.smul_mem c₂⁻¹ (S₀.sub_mem ha₁ ha₂)).elim⟩
    have hK {u : γ} (h : R = {w | ψ w - ψ t₀ ∈ K (ψ u - ψ t₀)}) : u ∈ R :=
      (Set.ext_iff.mp h u).mpr (Submodule.mem_sup_right (Submodule.subset_span rfl))
    exact (hR.2.2 _ _ (isSubalg_preimage_sub_addSubgroup ψ hψ t₀ (K v₁).toAddSubgroup)
      (isSubalg_preimage_sub_addSubgroup ψ hψ t₀ (K _).toAddSubgroup) hEq).elim (ht₁ <| hK ·)
      fun h => hno 0 <| by
        rw [zero_smul, sub_zero]
        exact (hS t).mp (hK h)
  have h0 := LinearMap.mem_ker.mp (hker hc)
  rw [map_sub, map_smul, smul_eq_mul, hgt, zero_sub, neg_eq_zero, mul_eq_zero] at h0
  rw [h0.resolve_right hgv₁, zero_smul, sub_zero] at hc
  exact (hS t).mpr hc

/-- Every single-prime affine hyperplane whose prime `p` occurs among `q` is a subalgebra of the
coordinatewise-sum `wnuSig m` product algebra. -/
theorem primeProduct_hyperplane_isSubalg {m : ℕ} [NeZero m] {κ : Type u} [Fintype κ]
    {q : κ → ℕ} (hq_sum : ∀ (j : κ) (a : ZMod (q j)), m • a = a)
    {p : ℕ} (hp_mem : ∃ j : κ, q j = p)
    (c : ∀ j : κ, q j = p → ZMod p) (b : ZMod p) :
    (IdemAlg.pi fun j : κ => addCommGroupWNUAlg m (ZMod (q j)) (hq_sum j)).IsSubalg
      {a | primeWeightedSum c a = b} := by
  intro n ⟨hnm⟩ x hx
  subst n
  obtain ⟨j₀, rfl⟩ := hp_mem
  have hpi : (IdemAlg.pi fun j => addCommGroupWNUAlg m (ZMod (q j)) (hq_sum j)).op (wnuOp m) x =
      ∑ k : Fin m, x k := funext fun j => (Finset.sum_apply j Finset.univ x).symm
  change primeWeightedSum c
    ((IdemAlg.pi fun j => addCommGroupWNUAlg m (ZMod (q j)) (hq_sum j)).op (wnuOp m) x) = b
  rw [hpi, map_sum]
  simp only [show ∀ k, primeWeightedSum c (x k) = b from hx, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, hq_sum j₀]

/-- For `2 ≤ m` and prime `p`, every single-prime affine hyperplane with at least one nonzero
coefficient is a maximal proper (hence meet-irreducible) subalgebra. -/
theorem primeProduct_isMeetIrred_of_hyperplane {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {κ : Type u} [Fintype κ] {q : κ → ℕ}
    (hq_sum : ∀ (j : κ) (a : ZMod (q j)), m • a = a)
    {p : ℕ} (hp : p.Prime)
    (c : ∀ j : κ, q j = p → ZMod p) (b : ZMod p)
    (hc : ∃ (j : κ) (hj : q j = p), c j hj ≠ 0) :
    (IdemAlg.pi fun j : κ => addCommGroupWNUAlg m (ZMod (q j)) (hq_sum j)).IsMeetIrredSubalg
      {a | primeWeightedSum c a = b} := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨j₀, hj₀, hc₀⟩ := hc
  let f := primeWeightedSum c
  have hsurj : Function.Surjective f := primeWeightedSum_surjective hp c ⟨j₀, hj₀, hc₀⟩
  have hneU : {a | f a = b} ≠ Set.univ := fun hU => by
    obtain ⟨a₁, ha₁⟩ := hsurj (b + 1)
    have hmem : f a₁ = b := (Set.ext_iff.mp hU a₁).mpr trivial
    exact one_ne_zero (add_left_cancel (ha₁.symm.trans (hmem.trans (add_zero b).symm)))
  have hmax (T : Set (∀ j : κ, ZMod (q j)))
      (hT : (IdemAlg.pi fun j : κ => addCommGroupWNUAlg m (ZMod (q j)) (hq_sum j)).IsSubalg T)
      (hST : {a | f a = b} ⊆ T) (hneT : {a | f a = b} ≠ T) : T = Set.univ := by
    obtain ⟨y, hyT, hyS⟩ := Set.nonempty_of_ssubset (Set.ssubset_iff_subset_ne.mpr ⟨hST, hneT⟩)
    obtain ⟨a₀, ha₀⟩ := hsurj b
    let H := shiftAddSubgroup (maltsev_mem_of_pi_sum hm hT) (hST ha₀)
    have hyH : y - a₀ ∈ H := by simpa only [H, mem_shiftAddSubgroup, add_sub_cancel] using hyT
    have hfy : f (y - a₀) ≠ 0 := fun h0 => hyS <| by
      rw [map_sub, ha₀, sub_eq_zero] at h0
      exact h0
    refine Set.eq_univ_of_forall fun x => ?_
    let n := (f (x - a₀) * (f (y - a₀))⁻¹).val
    have hfn : f (n • (y - a₀)) = f (x - a₀) := by
      rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hfy, mul_one]
    have hdiff : x - a₀ - n • (y - a₀) ∈ H := mem_shiftAddSubgroup.mpr <| hST <| by
      change f (a₀ + (x - a₀ - n • (y - a₀))) = b
      rw [map_add, map_sub, ha₀, hfn, sub_self, add_zero]
    have hxH : x - a₀ ∈ H := sub_add_cancel (x - a₀) _ ▸ H.add_mem hdiff (H.nsmul_mem hyH n)
    simpa only [add_sub_cancel] using mem_shiftAddSubgroup.mp hxH
  refine ⟨primeProduct_hyperplane_isSubalg hq_sum ⟨j₀, hj₀⟩ c b, hneU, fun T₁ T₂ hT₁ hT₂ hEq => ?_⟩
  by_contra! hne
  rw [hmax T₁ hT₁ (hEq ▸ Set.inter_subset_left) hne.1,
    hmax T₂ hT₂ (hEq ▸ Set.inter_subset_right) hne.2, Set.univ_inter] at hEq
  exact hneU hEq

public section

/-- Any meet-irreducible nonempty subalgebra `R` of a `wnuSig m` algebra (`2 ≤ m`) embedded
injectively into an arbitrary (possibly infinite) product of prime fields `∀ s : κ, ZMod (p s)`
is cut out by `g (primeBlockProj p q (Φ t - Φ t₀)) = 0` for a single prime `q` and `ZMod q`-linear
functional `g` on the modulus-`q` block (idempotency automatically forces `Φ t s = 0` at every
coordinate with `¬ p s ∣ m - 1`). -/
theorem exists_primeFunctional_of_meetIrred {m : ℕ} [NeZero m] (hm : 2 ≤ m) {γ κ : Type*}
    {B : IdemAlg (wnuSig m) γ} (p : κ → ℕ) (hp : ∀ s, (p s).Prime)
    (Φ : γ → ∀ s : κ, ZMod (p s)) (hΦ_inj : Function.Injective Φ)
    (hΦ_op : ∀ x : Fin m → γ, Φ (B.op (wnuOp m) x) = ∑ r : Fin m, Φ (x r))
    {R : Set γ} (hR : B.IsMeetIrredSubalg R) {t₀ : γ} (ht₀ : t₀ ∈ R) :
    ∃ (q : ℕ) (_ : q.Prime) (g : ({s : κ // p s = q} → ZMod q) →ₗ[ZMod q] ZMod q),
      ∀ t, t ∈ R ↔ g (primeBlockProj p q (Φ t - Φ t₀)) = 0 := by
  have : ∀ s, Fact (p s).Prime := fun s => ⟨hp s⟩
  have hzero {s : κ} (hndvd : ¬ p s ∣ m - 1) (t : γ) : Φ t s = 0 := by
    have hidem : m • Φ t s = Φ t s := by
      have h := (congrFun (hΦ_op fun _ => t) s).symm.trans
        (congrArg (Φ · s) (B.op_idem (wnuOp m) t))
      rwa [Finset.sum_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
    have hmul : ((m - 1 : ℕ) : ZMod (p s)) * Φ t s = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one, sub_mul, one_mul, ← nsmul_eq_mul, hidem, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left
      ((ZMod.natCast_eq_zero_iff (m - 1) (p s)).not.mpr hndvd)
  let κ' := {s : κ // p s ∣ m - 1}
  let p' (s : κ') : ℕ := p s.val
  let Φ' (t : γ) (s : κ') : ZMod (p' s) := Φ t s.val
  have hp'_fin : (Set.range p').Finite :=
    (Set.finite_Iic (m - 1)).subset fun _ ⟨s, hs⟩ => hs ▸ Nat.le_of_dvd (by omega) s.property
  have hΦ'_inj : Function.Injective Φ' := fun t₁ t₂ h => hΦ_inj <| funext fun s =>
    if hs : p s ∣ m - 1 then congrFun h ⟨s, hs⟩ else (hzero hs t₁).trans (hzero hs t₂).symm
  have hΦ'_op (x : Fin m → γ) : Φ' (B.op (wnuOp m) x) = ∑ r : Fin m, Φ' (x r) :=
    funext fun s => (congrFun (hΦ_op x) s.val).trans <| by
      simp only [Finset.sum_apply, Φ']
  let H := shiftAddSubgroup (maltsev_image_of_map_sum hm hΦ'_op hR.1) ⟨t₀, ht₀, rfl⟩
  obtain ⟨q₀, hq₀, hRq₀⟩ := hR.exists_mem_finset_eq hp'_fin.toFinset
    (fun q => {t | Φ' t - Φ' t₀ ∈ (primeBlockSubgroup p' q H).comap (primeBlockProj p' q)})
    (fun _ _ => isSubalg_preimage_sub_addSubgroup Φ' hΦ'_op t₀ _) fun t =>
      hΦ'_inj.mem_set_image.symm.trans <|
        ((mem_shiftAddSubgroup (z := Φ' t - Φ' t₀)).trans (by rw [add_sub_cancel])).symm.trans <|
          (mem_addSubgroup_iff_forall_primeBlock p' hp'_fin H _).trans <| by
            simp only [Set.Finite.mem_toFinset]
            rfl
  obtain ⟨s₀, rfl⟩ := hp'_fin.mem_toFinset.mp hq₀
  obtain ⟨g', hg'⟩ := exists_linearFunctional_of_meetIrred_zmod (hp s₀.val)
    (fun t => primeBlockProj p' (p' s₀) (Φ' t))
    (fun x => by rw [hΦ'_op, map_sum]) hR fun t => by
      simpa only [Set.mem_ofPred_eq, AddSubgroup.mem_comap, map_sub] using Set.ext_iff.mp hRq₀ t
  let restr : ({s : κ // p s = p' s₀} → ZMod (p' s₀)) →ₗ[ZMod (p' s₀)]
      ({s : κ' // p' s = p' s₀} → ZMod (p' s₀)) :=
    { toFun := fun v s => v ⟨s.val.val, s.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨p' s₀, hp s₀.val, g'.comp restr, fun t => (hg' t).trans ?_⟩
  have hreq : restr (primeBlockProj p (p' s₀) (Φ t - Φ t₀)) =
      primeBlockProj p' (p' s₀) (Φ' t) - primeBlockProj p' (p' s₀) (Φ' t₀) := by
    rw [map_sub, map_sub]
    refine congrArg₂ (· - ·) ?_ ?_ <;>
      exact funext fun s => by
        simp only [restr, LinearMap.coe_mk, AddHom.coe_mk, primeBlockProj_apply, Φ']
  rw [LinearMap.comp_apply, hreq]

/-- For `2 ≤ m` and a finite product of prime-field coordinatewise-sum `wnuSig m` algebras, a
nonempty subset `S` is a meet-irreducible subalgebra if and only if it is the exact solution set of
a single-prime affine hyperplane with at least one nonzero coefficient. -/
theorem primeProduct_isMeetIrred_iff_hyperplane {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {κ : Type u} [Fintype κ] {q : κ → ℕ}
    (hq : ∀ j, (q j).Prime)
    (hq_sum : ∀ (j : κ) (a : ZMod (q j)), m • a = a)
    {S : Set (∀ j : κ, ZMod (q j))} (hS_ne : S.Nonempty) :
    (IdemAlg.pi fun j : κ => addCommGroupWNUAlg m (ZMod (q j)) (hq_sum j)).IsMeetIrredSubalg S ↔
      ∃ (p : ℕ) (_ : p.Prime)
        (c : ∀ j : κ, q j = p → ZMod p) (b : ZMod p),
        (∃ (j : κ) (hj : q j = p), c j hj ≠ 0) ∧
        ∀ a : ∀ j : κ, ZMod (q j),
          a ∈ S ↔ (∑ j : κ, if hj : q j = p then c j hj * (hj ▸ a j) else 0) = b := by
  classical
  refine ⟨fun hS_mir => ?_, fun ⟨p, hp, c, b, hc, hS⟩ => ?_⟩
  swap
  · have hS_eq : S = {a | primeWeightedSum c a = b} :=
      Set.ext fun a => by simpa only [Set.mem_ofPred_eq, primeWeightedSum_apply] using hS a
    exact hS_eq ▸ primeProduct_isMeetIrred_of_hyperplane hm hq_sum hp c b hc
  obtain ⟨a₀, ha₀⟩ := hS_ne
  obtain ⟨p, hp, g, hS_iff⟩ := exists_primeFunctional_of_meetIrred hm
    (B := IdemAlg.pi fun j : κ => addCommGroupWNUAlg m (ZMod (q j)) (hq_sum j))
    q hq id Function.injective_id
    (fun x => funext fun j => (Finset.sum_apply j Finset.univ x).symm) hS_mir ha₀
  let c : ∀ j : κ, q j = p → ZMod p := fun j hj => g (Pi.single ⟨j, hj⟩ 1)
  have hg_eq (z : ∀ j : κ, ZMod (q j)) : g (primeBlockProj q p z) = primeWeightedSum c z := by
    have hdecomp : primeBlockProj q p z =
        ∑ j : {j : κ // q j = p}, (primeBlockProj q p z j) • Pi.single j (1 : ZMod p) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hdecomp, map_sum]
    simp only [map_smul, smul_eq_mul, primeWeightedSum_apply, Finset.sum_dite,
      Finset.sum_const_zero, add_zero]
    refine Fintype.sum_equiv
      { toFun := fun j => ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩⟩
        invFun := fun j => ⟨j.val, (Finset.mem_filter.mp j.property).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } _ _ fun j => by
      simp only [c, Equiv.coe_fn_mk, primeBlockProj_apply]
      exact mul_comm _ _
  have hS_eq (a : ∀ j : κ, ZMod (q j)) :
      a ∈ S ↔ primeWeightedSum c a = primeWeightedSum c a₀ := by
    rw [hS_iff a, hg_eq, map_sub, sub_eq_zero]
    rfl
  have hc_ne : ∃ (j : κ) (hj : q j = p), c j hj ≠ 0 := by
    by_contra! hc0
    exact hS_mir.2.1 <| Set.eq_univ_of_forall fun a =>
      (hS_eq a).mpr ((primeWeightedSum_eq_zero hc0 a).trans (primeWeightedSum_eq_zero hc0 a₀).symm)
  exact ⟨p, hp, c, primeWeightedSum c a₀, hc_ne, fun a => by
    simpa only [primeWeightedSum_apply] using hS_eq a⟩

end

end Cslib.Logic.Polymorphism.IdemAlg
