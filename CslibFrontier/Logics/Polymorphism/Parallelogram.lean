/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.IdemAlg
public import CslibFrontier.Logics.Polymorphism.Absorption
public import CslibFrontier.Logics.Polymorphism.Absorption.Binary
public import CslibFrontier.Logics.Polymorphism.Cyclic.Basic
public import CslibFrontier.Logics.Polymorphism.FourTypes.Basic
public import CslibFrontier.Logics.Polymorphism.Critical
public import CslibFrontier.Logics.Polymorphism.Rectangularity
public import Mathlib.Algebra.BigOperators.Fin

import CslibFrontier.Foundations.Algebra.Group.ShiftAddSubgroup
import CslibFrontier.Logics.Polymorphism.PCLinear.HomCollapse
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Parallelogram Property, Coordinate-Block Congruences, Absorption Helly, and PC-Linear Decoupling

This module establishes the bipartition parallelogram property and supporting absorption/decoupling
lemmas for idempotent algebras over `AlgSig` and `wnuSig m`:

1. **Hereditary absorption-freeness of additive-sum WNU algebras**
   (`isHereditarilyAbsFree_of_addCommGroup_sum`): every coordinatewise-sum `AddCommGroup` WNU
   algebra is hereditarily absorption-free (at `m = 1` via `isAbsFree_of_wnuSig_one`, and for
   `2 ≤ m` by translating any nonempty subalgebra to an `AddSubgroup` via `shiftAddSubgroup` and
   `maltsev_mem_of_map_sum`).
2. **Parallelogram property** (`HasParallelogram`,
   `not_hasParallelogram_exists_linkedComp_abs_or_center`,
   `hasParallelogram_of_hereditarilyAbsFree`, `hasParallelogram_of_pc_primeLinear`): an indexed
   subalgebra `R ⊆ ∀ i, α i` of a finite product of finite Taylor algebras that fails the
   parallelogram property exhibits a coordinate bipartition `(S, Sᶜ)` whose linked component `C`
   and right image `D` fail binary-absorption-freeness or central-freeness; consequently every
   subalgebra of a finite product of finite hereditarily absorption-free Taylor algebras — and
   every subdirect subalgebra of a finite product of admissible polynomially complete and prime
   linear WNU algebras — has the parallelogram property.
3. **Coordinate-block congruence** (`conOn`, `isCong_conOn_of_hasParallelogram`): whenever a
   subalgebra `R` of `IdemAlg.pi A` has the parallelogram property and projects surjectively onto
   a coordinate block `S`, `conOn R S` is a congruence of `IdemAlg.pi (fun i : S => A i.val)` with
   the common-extension characterization.
4. **Helly property for uniform-term absorption** (`helly_of_isAbsorbingInBy`): if a finite family
   of subalgebras `F i` (`i ∈ s`) is absorbed in `A` by a single `k`-ary term `t` and every
   subfamily of size at most `k - 1` has a common element, then all `F i` (`i ∈ s`) share a
   common element.
5. **Unbounded PC–additive-sum decoupling** (`subdirect_pc_addCommGroup_eq_univ`): every
   subdirect subalgebra relation between an arbitrary polynomially complete `wnuSig m` algebra and
   an arbitrary coordinatewise-sum `AddCommGroup` WNU algebra equals `Set.univ` (via constancy of
   the shifted fiber subgroup under unary polynomials and
   `eq_of_hom_sum_of_isPolynomiallyComplete`).

## Provenance

This is an independent formulation motivated by parallelogram-property, Helly-absorption, and
PC-linear decoupling prerequisites for finite-domain CSP reduction soundness. Background algebraic
notions follow [Barto and Kozik][BartoKozik2012] and
[Barto, Krokhin, and Willard][BartoKrokhinWillard2017].

## Main definitions

* `Cslib.Logic.Polymorphism.IdemAlg.HasParallelogram`: coordinate-bipartition rectangularity for
  an indexed relation `R ⊆ ∀ i, α i`.
* `Cslib.Logic.Polymorphism.IdemAlg.conOn`: coordinate-block substitutability relation on
  `∀ i : S, α i.val` induced by `R ⊆ ∀ i, α i`.

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.isHereditarilyAbsFree_of_addCommGroup_sum`: every
  coordinatewise-sum `AddCommGroup` WNU algebra is hereditarily absorption-free.
* `Cslib.Logic.Polymorphism.IdemAlg.not_hasParallelogram_exists_linkedComp_abs_or_center`: failure
  of `HasParallelogram` on a finite product of finite Taylor algebras extracts a bipartition linked
  component failing binary-absorption-freeness or central-freeness.
* `Cslib.Logic.Polymorphism.IdemAlg.hasParallelogram_of_hereditarilyAbsFree`: every subalgebra of
  a finite product of finite hereditarily absorption-free Taylor algebras has `HasParallelogram`.
* `Cslib.Logic.Polymorphism.IdemAlg.hasParallelogram_of_pc_primeLinear`: every subdirect
  subalgebra of a finite product of admissible polynomially complete and prime linear WNU algebras
  has `HasParallelogram`.
* `Cslib.Logic.Polymorphism.IdemAlg.isCong_conOn_of_hasParallelogram`: `conOn R S` is a congruence
  with common-extension characterization when `R` has `HasParallelogram` and projects surjectively
  onto `S`.
* `Cslib.Logic.Polymorphism.IdemAlg.helly_of_isAbsorbingInBy`: Helly property for finite families
  of `t`-absorbing subalgebras.
* `Cslib.Logic.Polymorphism.IdemAlg.subdirect_pc_addCommGroup_eq_univ`: every subdirect subalgebra
  between an arbitrary polynomially complete `wnuSig m` algebra and an arbitrary coordinatewise-sum
  `AddCommGroup` WNU algebra equals `Set.univ`.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
-/

namespace Cslib.Logic.Polymorphism.IdemAlg

open Cslib.ForMathlib.AddSubgroup

universe u v

public section

/-- An indexed relation `R ⊆ ∀ i, α i` has the parallelogram property if it is rectangular across
every coordinate bipartition `S : Set ι`. -/
@[expose] def HasParallelogram {ι : Type u} {α : ι → Type v} (R : Set (∀ i, α i)) : Prop :=
  ∀ (S : Set ι) (a b c d : ∀ i, α i),
    a ∈ R → b ∈ R → c ∈ R →
    (∀ i, i ∈ S → c i = a i ∧ d i = b i) →
    (∀ i, i ∉ S → c i = b i ∧ d i = a i) →
    d ∈ R

/-- Coordinate-block substitutability relation on `∀ i : S, α i` induced by `R ⊆ ∀ i, α i`. -/
@[expose] def conOn {ι : Type u} {α : ι → Type v} (R : Set (∀ i, α i)) (S : Set ι) :
    SetRel (∀ i : S, α i.val) (∀ i : S, α i.val) :=
  {p | ∀ (t₁ t₂ : ∀ i, α i),
    (∀ i (hi : i ∈ S), t₁ i = p.1 ⟨i, hi⟩ ∧ t₂ i = p.2 ⟨i, hi⟩) →
    (∀ i, i ∉ S → t₁ i = t₂ i) →
    (t₁ ∈ R ↔ t₂ ∈ R)}

end

/-! ### Internal decomposition helpers -/

/-- For `2 ≤ m`, every nonempty subalgebra of a coordinatewise-sum `AddCommGroup` WNU algebra
translates via `shiftAddSubgroup` and `maltsev_mem_of_map_sum` to an `AddSubgroup` WNU algebra and
is therefore absorption-free (via `isAbsFree_of_addCommGroup_sum` and `isAbsFree_of_surjHom`). -/
private theorem isAbsFree_subtype_of_addCommGroup_sum_two_le {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {β : Type u} [AddCommGroup β] {A : IdemAlg (wnuSig m) β}
    (hA : ∀ x : Fin m → β, A.op (wnuOp m) x = ∑ k : Fin m, x k)
    {S : Set β} (hS : A.IsSubalg S) (hne : S.Nonempty) :
    hS.subtypeAlg.IsAbsFree := by
  obtain ⟨s₀, hs₀⟩ := hne
  have hm_self (a : β) : m • a = a :=
    nsmul_eq_self_of_equiv_sum (Equiv.refl β) hA a
  have hM (t u v : β) (ht : t ∈ S) (hu : u ∈ S) (hv : v ∈ S) : t - u + v ∈ S :=
    let ⟨_, hw, heq⟩ := maltsev_mem_of_map_sum hm (f := id) hA hS ht hu hv
    heq ▸ hw
  let H : AddSubgroup β := shiftAddSubgroup hM hs₀
  let B : IdemAlg (wnuSig m) H :=
    addCommGroupWNUAlg m H fun z => Subtype.ext (hm_self z.val)
  refine isAbsFree_of_surjHom (A := B) (B := hS.subtypeAlg)
    (fun z => ⟨s₀ + z.val, mem_shiftAddSubgroup.mp z.property⟩)
    ?_ ?_ (isAbsFree_of_addCommGroup_sum (A := B) fun _ => rfl)
  · intro n g x
    rcases g with ⟨rfl⟩
    refine Subtype.ext ?_
    calc
      s₀ + (∑ k : Fin n, x k).val = s₀ + ∑ k : Fin n, (x k).val :=
        congrArg (s₀ + ·) (map_sum H.subtype x Finset.univ)
      _ = ∑ k : Fin n, (s₀ + (x k).val) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hm_self]
      _ = A.op (wnuOp n) (fun k => s₀ + (x k).val) := (hA _).symm
  · rintro ⟨s, hs⟩
    refine ⟨⟨s - s₀, mem_shiftAddSubgroup.mpr ?_⟩,
      Subtype.ext (add_sub_cancel s₀ s)⟩
    rwa [add_sub_cancel]

/-- Projecting a subalgebra `R` of `IdemAlg.pi A` across the coordinate bipartition `(S, Sᶜ)`
yields a subalgebra of the product of the two coordinate-block algebras. -/
private theorem isSubalg_bipartRel {sig : AlgSig} {ι : Type u} {α : ι → Type v}
    (A : ∀ i, IdemAlg sig (α i)) {R : Set (∀ i, α i)}
    (hR : (IdemAlg.pi A).IsSubalg R) (S : Set ι) :
    ((IdemAlg.pi fun i : S => A i.val).prod
      (IdemAlg.pi fun i : {i : ι // i ∉ S} => A i.val)).IsSubalg
      ({p | ∃ t ∈ R, (∀ i : S, t i.val = p.1 i) ∧
        ∀ i : {i : ι // i ∉ S}, t i.val = p.2 i} :
        SetRel (∀ i : S, α i.val) (∀ i : {i : ι // i ∉ S}, α i.val)) := by
  let f : (∀ i, α i) → (∀ i : S, α i.val) × (∀ i : {i : ι // i ∉ S}, α i.val) :=
    fun t => (fun i => t i.val, fun i => t i.val)
  suffices h : f '' R =
      ({p | ∃ t ∈ R, (∀ i : S, t i.val = p.1 i) ∧
        ∀ i : {i : ι // i ∉ S}, t i.val = p.2 i} :
        SetRel (∀ i : S, α i.val) (∀ i : {i : ι // i ∉ S}, α i.val)) by
    rw [← h]
    exact hR.image f (fun _ _ => rfl)
  ext p
  simp only [f, Set.mem_image, Set.mem_ofPred_eq, Prod.ext_iff, funext_iff]

/-- Failure of `HasParallelogram R` produces a coordinate bipartition `S` whose induced binary
relation `R_S` fails binary rectangularity. -/
private theorem not_bipartRel_rect_of_not_hasParallelogram {ι : Type u} {α : ι → Type v}
    {R : Set (∀ i, α i)} (hnot : ¬ HasParallelogram R) :
    ∃ S : Set ι,
      let R_S : SetRel (∀ i : S, α i.val) (∀ i : {i : ι // i ∉ S}, α i.val) :=
        {p | ∃ t ∈ R, (∀ i : S, t i.val = p.1 i) ∧ ∀ i : {i : ι // i ∉ S}, t i.val = p.2 i}
      ¬ ∀ (a₁ a₂ : ∀ i : S, α i.val) (b₁ b₂ : ∀ i : {i : ι // i ∉ S}, α i.val),
        (a₁, b₁) ∈ R_S → (a₂, b₁) ∈ R_S → (a₁, b₂) ∈ R_S → (a₂, b₂) ∈ R_S := by
  by_contra h
  refine hnot fun S a b c d ha hb hc hS hSc => ?_
  have hrect := not_not.mp (not_exists.mp h S)
  obtain ⟨t, htR, htS, htSc⟩ := hrect
    (fun i => a i.val) (fun i => b i.val) (fun i => b i.val) (fun i => a i.val)
    ⟨c, hc, fun i => (hS i.val i.property).1, fun i => (hSc i.val i.property).1⟩
    ⟨b, hb, fun _ => rfl, fun _ => rfl⟩
    ⟨a, ha, fun _ => rfl, fun _ => rfl⟩
  have htd : t = d := funext fun i =>
    (Classical.em (i ∈ S)).elim
      (fun hi => (htS ⟨i, hi⟩).trans (hS i hi).2.symm)
      (fun hi => (htSc ⟨i, hi⟩).trans (hSc i hi).2.symm)
  exact htd ▸ htR

/-- Cross-partition witness for a pair of coordinates `(i ∈ S, j ∉ S)` in a parallelogram quadruple
`(a, b, c, d)` when `(i, j)` projects either onto the full binary product or onto the graph of a
bijection `e : α i ≃ α j`. -/
private theorem exists_mem_of_pc_cross_partition {ι : Type u} {α : ι → Type v}
    {R : Set (∀ i, α i)} {S : Set ι} {a b c d : ∀ i, α i}
    (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R)
    (hS : ∀ i, i ∈ S → c i = a i ∧ d i = b i)
    (hSc : ∀ i, i ∉ S → c i = b i ∧ d i = a i)
    {i j : ι} (hi : i ∈ S) (hj : j ∉ S)
    (hpair : (∀ (x : α i) (y : α j), ∃ u ∈ R, u i = x ∧ u j = y) ∨
      ∃ e : α i ≃ α j, ∀ u ∈ R, u j = e (u i)) :
    ∃ u ∈ R, u i = d i ∧ u j = d j := by
  rcases hpair with hfull | ⟨e, he⟩
  · exact hfull (d i) (d j)
  · obtain ⟨hci, hdi⟩ := hS i hi
    obtain ⟨hcj, hdj⟩ := hSc j hj
    have habi : a i = b i := e.injective (by rw [← hci, ← he c hc, hcj, he b hb])
    exact ⟨a, ha, habi.trans hdi.symm, hdj.symm⟩

/-- Given a parallelogram quadruple `(a, b, c, d)` with `a, b, c ∈ R`, some tuple `v ∈ R` agrees
with `d` on every prime linear WNU coordinate (evaluating the `wnuOp m` Maltsev combination on
`(a, c, b)` via `sum_maltsev_eq` when `2 ≤ m`). -/
private theorem exists_mem_primeLinear_of_parallelogram {m : ℕ} [NeZero m]
    {ι : Type u} {α : ι → Type v} (A : ∀ i, IdemAlg (wnuSig m) (α i))
    {R : Set (∀ i, α i)} (hR : (IdemAlg.pi A).IsSubalg R)
    {S : Set ι} {a b c d : ∀ i, α i}
    (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R)
    (hS : ∀ i, i ∈ S → c i = a i ∧ d i = b i)
    (hSc : ∀ i, i ∉ S → c i = b i ∧ d i = a i) :
    ∃ v ∈ R, ∀ i : ι, (A i).IsPrimeLinearWNU → v i = d i := by
  by_cases hm : 2 ≤ m
  · let v := (IdemAlg.pi A).op (wnuOp m)
      fun l => if l.val = 0 then a else if l.val = 1 then b else c
    refine ⟨v, hR.op_mem (wnuOp m) _ fun l => by split_ifs <;> assumption, fun i hi => ?_⟩
    obtain ⟨_, p, _, e, he⟩ := hi
    apply e.injective
    have hv : e (v i) = e (a i) - e (c i) + e (b i) := by
      simpa only [v, IdemAlg.pi_op, he, apply_ite (fun t : ∀ j, α j => e (t i))] using
        sum_maltsev_eq hm (nsmul_eq_self_of_equiv_sum e he (e (c i))) (e (a i)) (e (b i))
    rw [hv]
    by_cases hiS : i ∈ S
    · rw [(hS i hiS).1, (hS i hiS).2, sub_self, zero_add]
    · rw [(hSc i hiS).1, (hSc i hiS).2, sub_add_cancel]
  · exact ⟨a, ha, fun i hi => (hm hi.1).elim⟩

/-- Common-extension characterization of `conOn R S` whenever `R` has the parallelogram property
and projects surjectively onto `∀ i : S, α i.val`. -/
private theorem mem_conOn_iff_of_hasParallelogram {ι : Type u} {α : ι → Type v}
    {R : Set (∀ i, α i)} (hpar : HasParallelogram R) (S : Set ι)
    (hsurj : ∀ a : ∀ i : S, α i.val, ∃ t ∈ R, ∀ i : S, t i.val = a i)
    (a b : ∀ i : S, α i.val) :
    (a, b) ∈ conOn R S ↔
      ∃ t₁ ∈ R, ∃ t₂ ∈ R,
        (∀ i : S, t₁ i.val = a i ∧ t₂ i.val = b i) ∧
        (∀ i : ι, i ∉ S → t₁ i = t₂ i) := by
  classical
  constructor
  · intro h
    obtain ⟨t₁, ht₁, ht₁S⟩ := hsurj a
    let t₂ : ∀ i, α i := fun i => if hi : i ∈ S then b ⟨i, hi⟩ else t₁ i
    have ht₂S : ∀ i (hi : i ∈ S), t₁ i = a ⟨i, hi⟩ ∧ t₂ i = b ⟨i, hi⟩ :=
      fun i hi => ⟨ht₁S ⟨i, hi⟩, dite_eq_left hi⟩
    have ht₂Sc : ∀ i, i ∉ S → t₁ i = t₂ i := fun i hi => by
      symm
      exact dite_eq_right hi
    exact ⟨t₁, ht₁, t₂, (h t₁ t₂ ht₂S ht₂Sc).mp ht₁,
      fun i => ht₂S i.val i.property, ht₂Sc⟩
  · rintro ⟨t₁, ht₁, t₂, ht₂, hS, hSc⟩ u₁ u₂ huS huSc
    constructor
    · intro hu₁
      exact hpar S u₁ t₂ t₁ u₂ hu₁ ht₂ ht₁
        (fun i hi => ⟨(hS ⟨i, hi⟩).1.trans (huS i hi).1.symm,
          (huS i hi).2.trans (hS ⟨i, hi⟩).2.symm⟩)
        (fun i hi => ⟨hSc i hi, (huSc i hi).symm⟩)
    · intro hu₂
      exact hpar S u₂ t₁ t₂ u₁ hu₂ ht₁ ht₂
        (fun i hi => ⟨(hS ⟨i, hi⟩).2.trans (huS i hi).2.symm,
          (huS i hi).1.trans (hS ⟨i, hi⟩).1.symm⟩)
        (fun i hi => ⟨(hSc i hi).symm, huSc i hi⟩)

public section

/-! ### Headline theorems -/

/-- Every coordinatewise-sum `AddCommGroup` WNU algebra is hereditarily absorption-free. -/
theorem isHereditarilyAbsFree_of_addCommGroup_sum {m : ℕ} [NeZero m]
    {β : Type u} [AddCommGroup β] {A : IdemAlg (wnuSig m) β}
    (hA : ∀ x : Fin m → β, A.op (wnuOp m) x = ∑ k : Fin m, x k) :
    A.IsHereditarilyAbsFree := by
  intro S hS
  by_cases hm : 2 ≤ m
  · rcases S.eq_empty_or_nonempty with rfl | hne
    · intro J ⟨x, _⟩
      exact x.property.elim
    · exact isAbsFree_subtype_of_addCommGroup_sum_two_le hm hA hS hne
  · obtain rfl : m = 1 := by
      have := NeZero.pos m
      omega
    exact isAbsFree_of_wnuSig_one hS.subtypeAlg

/-- If a subalgebra `R` of a finite product of finite Taylor algebras fails `HasParallelogram`,
some coordinate bipartition `(S, Sᶜ)` and incident left block `a₀` yield linked-component
subalgebra `C` and `R_S`-image subalgebra `D` such that `R_S` omits `(a₀, u)` for some `u ∈ D` and
either `C` fails binary-absorption-freeness or central-freeness, or `D` fails central-freeness. -/
theorem not_hasParallelogram_exists_linkedComp_abs_or_center {sig : AlgSig}
    {ι : Type u} [Finite ι] {α : ι → Type v} [∀ i, Finite (α i)]
    (A : ∀ i, IdemAlg sig (α i)) (ht : ∀ i, (A i).HasTaylorTerm)
    {R : Set (∀ i, α i)} (hR : (IdemAlg.pi A).IsSubalg R)
    (hnot : ¬ HasParallelogram R) :
    ∃ (S : Set ι) (a₀ : ∀ i : S, α i.val),
      let R_S : SetRel (∀ i : S, α i.val) (∀ i : {i : ι // i ∉ S}, α i.val) :=
        {p | ∃ t ∈ R, (∀ i : S, t i.val = p.1 i) ∧ ∀ i : {i : ι // i ∉ S}, t i.val = p.2 i}
      (∃ u₀, (a₀, u₀) ∈ R_S) ∧
      let C := {x | (a₀, x) ∈ linkedRel R_S}
      let D := {u | ∃ x ∈ C, (x, u) ∈ R_S}
      ∃ (hC : (IdemAlg.pi fun i : S => A i.val).IsSubalg C)
        (hD : (IdemAlg.pi fun i : {i : ι // i ∉ S} => A i.val).IsSubalg D),
        (∃ u ∈ D, (a₀, u) ∉ R_S) ∧
        (¬ hC.subtypeAlg.IsBinAbsFree ∨ ¬ hC.subtypeAlg.IsCentralFree ∨
          ¬ hD.subtypeAlg.IsCentralFree) := by
  obtain ⟨S, hnotrect⟩ := not_bipartRel_rect_of_not_hasParallelogram hnot
  refine ⟨S, exists_linkedComp_abs_or_center
    (hasTaylorTerm_pi_of_finite (fun i : S => A i.val) fun i => ht i.val)
    (hasTaylorTerm_pi_of_finite (fun i : {i : ι // i ∉ S} => A i.val) fun i => ht i.val)
    (isSubalg_bipartRel A hR S) hnotrect⟩

/-- Every subalgebra of a finite product of finite hereditarily absorption-free Taylor algebras
has the parallelogram property. -/
theorem hasParallelogram_of_hereditarilyAbsFree {sig : AlgSig}
    {ι : Type u} [Finite ι] {α : ι → Type v} [∀ i, Finite (α i)]
    (A : ∀ i, IdemAlg sig (α i)) (ht : ∀ i, (A i).HasTaylorTerm)
    (hfree : ∀ i, (A i).IsHereditarilyAbsFree)
    {R : Set (∀ i, α i)} (hR : (IdemAlg.pi A).IsSubalg R) :
    HasParallelogram R := by
  by_contra hnot
  obtain ⟨S, _, _, hC, hD, _, hfail⟩ :=
    not_hasParallelogram_exists_linkedComp_abs_or_center A ht hR hnot
  have hC_abs := isHereditarilyAbsFree_pi
    (fun i : S => A i.val) (fun i => hfree i.val) _ hC
  have hD_abs := isHereditarilyAbsFree_pi
    (fun i : {i : ι // i ∉ S} => A i.val) (fun i => hfree i.val) _ hD
  rcases hfail with hBAF | hCF | hDF
  · exact hBAF fun B h1 h2 ⟨t, ht⟩ => hC_abs B h1 h2 ⟨2, t, ht⟩
  · exact hCF fun C' h1 h2 hC' => hC_abs C' h1 h2 hC'.1
  · exact hDF fun D' h1 h2 hD' => hD_abs D' h1 h2 hD'.1

/-- Every subdirect subalgebra of a finite product of finite `wnuSig m` algebras that are each
either admissible polynomially complete or prime linear WNU has the parallelogram property. -/
theorem hasParallelogram_of_pc_primeLinear {m : ℕ} [NeZero m]
    {ι : Type u} [Finite ι] {α : ι → Type v} [∀ i, Finite (α i)]
    (A : ∀ i, IdemAlg (wnuSig m) (α i))
    (hclass : ∀ i,
      ((A i).IsPolynomiallyComplete ∧ (A i).IsBinAbsFree ∧
        (A i).IsCentralFree ∧ (A i).HasTaylorTerm) ∨
      (A i).IsPrimeLinearWNU)
    {R : Set (∀ i, α i)} (hR : (IdemAlg.pi A).IsSubalg R) (hsub : IsSubdirectPi R) :
    HasParallelogram R := by
  obtain ⟨hmem, hpair⟩ := subdirect_pc_primeLinear_decomp A hclass hR hsub
  intro S a b c d ha hb hc hS hSc
  refine (hmem d).mpr ⟨fun i j hi hj => ?_,
    exists_mem_primeLinear_of_parallelogram A hR ha hb hc hS hSc⟩
  by_cases hiS : i ∈ S
  · by_cases hjS : j ∈ S
    · exact ⟨b, hb, (hS i hiS).2.symm, (hS j hjS).2.symm⟩
    · exact exists_mem_of_pc_cross_partition ha hb hc hS hSc hiS hjS
        ((hpair i j hi hj).imp_right fun ⟨e, _, he⟩ => ⟨e, he⟩)
  · by_cases hjS : j ∈ S
    · obtain ⟨u, hu, huj, hui⟩ := exists_mem_of_pc_cross_partition ha hb hc hS hSc hjS hiS
        ((hpair j i hj hi).imp_right fun ⟨e, _, he⟩ => ⟨e, he⟩)
      exact ⟨u, hu, hui, huj⟩
    · exact ⟨a, ha, (hSc i hiS).2.symm, (hSc j hjS).2.symm⟩

/-- Whenever a subalgebra `R` of `IdemAlg.pi A` has the parallelogram property and projects
surjectively onto a coordinate block `S`, `conOn R S` is a congruence of
`IdemAlg.pi (fun i : S => A i.val)` and relates `a` and `b` iff they extend a common off-`S` tuple
into `R`. -/
theorem isCong_conOn_of_hasParallelogram {sig : AlgSig}
    {ι : Type u} {α : ι → Type v}
    (A : ∀ i, IdemAlg sig (α i)) {R : Set (∀ i, α i)}
    (hR : (IdemAlg.pi A).IsSubalg R) (hpar : HasParallelogram R) (S : Set ι)
    (hsurj : ∀ a : ∀ i : S, α i.val, ∃ t ∈ R, ∀ i : S, t i.val = a i) :
    (IdemAlg.pi fun i : S => A i.val).IsCong (conOn R S) ∧
    ∀ a b : ∀ i : S, α i.val, (a, b) ∈ conOn R S ↔
      ∃ t₁ ∈ R, ∃ t₂ ∈ R,
        (∀ i : S, t₁ i.val = a i ∧ t₂ i.val = b i) ∧
        (∀ i : ι, i ∉ S → t₁ i = t₂ i) := by
  have hiff := mem_conOn_iff_of_hasParallelogram hpar S hsurj
  refine ⟨⟨⟨fun _ t₁ t₂ hS hSc =>
        (funext fun i => (Classical.em (i ∈ S)).elim
          (fun hi => (hS i hi).1.trans (hS i hi).2.symm)
          (hSc i)) ▸ Iff.rfl,
      fun h t₁ t₂ hS hSc =>
        (h t₂ t₁ (fun i hi => (hS i hi).symm) fun i hi => (hSc i hi).symm).symm,
      fun {a b c} hab hbc t₁ t₃ hS hSc => ?_⟩,
      fun _ f x hx => ?_⟩, hiff⟩
  · classical
    let t₂ : ∀ i, α i := fun i => if hi : i ∈ S then b ⟨i, hi⟩ else t₁ i
    have ht₂Sc : ∀ i, i ∉ S → t₂ i = t₁ i := fun i hi => dite_eq_right hi
    have h₁₂ := hab t₁ t₂ (fun i hi => ⟨(hS i hi).1, dite_eq_left hi⟩)
      fun i hi => (ht₂Sc i hi).symm
    have h₂₃ := hbc t₂ t₃ (fun i hi => ⟨dite_eq_left hi, (hS i hi).2⟩)
      fun i hi => (ht₂Sc i hi).trans (hSc i hi)
    exact h₁₂.trans h₂₃
  · choose t₁ ht₁ t₂ ht₂ hS hSc using fun k => (hiff (x k).1 (x k).2).mp (hx k)
    refine (hiff _ _).mpr ⟨(IdemAlg.pi A).op f t₁, hR.op_mem f t₁ ht₁,
      (IdemAlg.pi A).op f t₂, hR.op_mem f t₂ ht₂, fun i => ⟨?_, ?_⟩, fun i hi => ?_⟩
    · simp only [IdemAlg.pi_op, Function.comp_def]
      exact congrArg ((A i.val).op f) (funext fun k => (hS k i).1)
    · simp only [IdemAlg.pi_op, Function.comp_def]
      exact congrArg ((A i.val).op f) (funext fun k => (hS k i).2)
    · simp only [IdemAlg.pi_op]
      exact congrArg ((A i).op f) (funext fun k => hSc k i hi)

/-- Helly intersection property for a finite family of subalgebras absorbed in `A` by a common
`k`-ary term `t`: if every subfamily of size at most `k - 1` has a common element, then the entire
family has a common element. -/
theorem helly_of_isAbsorbingInBy {sig : AlgSig} {α ι : Type*}
    {A : IdemAlg sig α} {k : ℕ} {t : sig.toLanguage.Term (Fin k)}
    {s : Finset ι} (F : ι → Set α)
    (hF : ∀ i ∈ s, A.IsAbsorbingInBy t (F i) Set.univ)
    (hsub : ∀ t' ⊆ s, t'.card ≤ k - 1 → ∃ x : α, ∀ i ∈ t', x ∈ F i) :
    ∃ x : α, ∀ i ∈ s, x ∈ F i := by
  classical
  have hk : 1 ≤ k := term_arity_pos t
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hcard : s.card ≤ k - 1
    · exact hsub s Finset.Subset.rfl hcard
    · have hks : k ≤ s.card := by omega
      obtain ⟨r, hrs, hrcard⟩ := Finset.exists_subset_card_eq hks
      let e : Fin k ≃ r := (r.equivFinOfCardEq hrcard).symm
      have hex : ∀ j : Fin k, ∃ x : α, ∀ i ∈ s.erase (e j).val, x ∈ F i := by
        intro j
        have hlt : (s.erase (e j).val).card < n := by
          rw [← hn]
          exact Finset.card_erase_lt_of_mem (hrs (e j).property)
        exact ih _ hlt
          (fun i hi => hF i (Finset.mem_of_mem_erase hi))
          (fun t' ht' => hsub t' (ht'.trans (Finset.erase_subset _ _)))
          rfl
      choose x hx using hex
      refine ⟨A.eval t x, fun i hi => ?_⟩
      by_cases hir : i ∈ r
      · let j₀ : Fin k := e.symm ⟨i, hir⟩
        refine (hF i hi).2.2.2 x j₀ (fun _ => trivial) fun j hj => hx j i ?_
        refine Finset.mem_erase.mpr ⟨?_, hi⟩
        intro heq
        apply hj
        have hsub_eq : e j = ⟨i, hir⟩ := Subtype.ext heq.symm
        exact e.injective (hsub_eq.trans (e.apply_symm_apply ⟨i, hir⟩).symm)
      · exact (hF i hi).1.eval_mem t fun j =>
          hx j i (Finset.mem_erase.mpr ⟨fun heq => hir (heq ▸ (e j).property), hi⟩)

/-- Every subdirect subalgebra relation between an arbitrary polynomially complete `wnuSig m`
algebra and an arbitrary coordinatewise-sum `AddCommGroup` WNU algebra equals `Set.univ`. -/
theorem subdirect_pc_addCommGroup_eq_univ {m : ℕ} [NeZero m]
    {α : Type u} {A : IdemAlg (wnuSig m) α}
    (hPC : A.IsPolynomiallyComplete)
    {β : Type v} [AddCommGroup β] {B : IdemAlg (wnuSig m) β}
    (hB : ∀ x : Fin m → β, B.op (wnuOp m) x = ∑ k : Fin m, x k)
    {R : SetRel α β} (hR : (A.prod B).IsSubalg R) (hsub : IsSubdirect R) :
    R = Set.univ := by
  classical
  rcases subsingleton_or_nontrivial α with _ | _
  · exact Set.eq_univ_of_forall fun ⟨a, b⟩ =>
      let ⟨a', ha'⟩ := hsub.2 b; Subsingleton.elim a a' ▸ ha'
  · have hm : 2 ≤ m := by
      rcases eq_or_ne m 1 with rfl | hm1
      · exact absurd hPC not_isPolynomiallyComplete_of_wnuSig_one
      · have := NeZero.pos m; omega
    choose r hr using hsub.1
    let F (a : α) : Set β := {b | (a, b) ∈ R}
    have hM (a : α) (t u v : β) (ht : t ∈ F a) (hu : u ∈ F a) (hv : v ∈ F a) : t - u + v ∈ F a :=
      let hF : B.IsSubalg (F a) := fun n f x hx => by
        simpa only [F, Set.mem_ofPred_eq, prod_op, Function.comp_def, A.op_idem] using
          hR n f (fun i => (a, x i)) hx
      let ⟨_, hw, heq⟩ := maltsev_mem_of_map_sum hm (f := id) hB hF ht hu hv; heq ▸ hw
    let H (a : α) : AddSubgroup β := shiftAddSubgroup (hM a) (hr a)
    have hsum (x : Fin m → α) : (∑ k : Fin m, r (x k)) ∈ F (A.op (wnuOp m) x) := by
      simpa only [F, Set.mem_ofPred_eq, prod_op, Function.comp_def, hB] using
        hR.op_mem (wnuOp m) (fun k => (x k, r (x k))) fun k => hr (x k)
    have hHmono (x : Fin m → α) (i₀ : Fin m) : H (x i₀) ≤ H (A.op (wnuOp m) x) := fun h hh => by
      have hsh : (∑ k : Fin m, r (x k)) + h ∈ F (A.op (wnuOp m) x) := by
        simpa only [F, Set.mem_ofPred_eq, prod_op, Function.comp_def, hB, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using
          hR.op_mem (wnuOp m) (fun k => (x k, r (x k) + if k = i₀ then h else 0)) fun k => by
            split_ifs with hk
            · exact hk ▸ mem_shiftAddSubgroup.mp hh
            · simpa only [add_zero] using hr (x k)
      exact mem_shiftAddSubgroup.mpr <| add_comm h (r _) ▸ add_sub_cancel_left (∑ k, r (x k)) h ▸
        hM (A.op (wnuOp m) x) _ _ _ hsh (hsum x) (hr (A.op (wnuOp m) x))
    have hHle (a₀ a₁ : α) : H a₀ ≤ H a₁ :=
      Set.eq_univ_iff_forall.mp (pc_oneEntry_closed_eq_univ hPC
        (S := {a | H a₀ ≤ H a}) ⟨a₀, Set.mem_ofPred_eq.mpr le_rfl⟩
        fun x i hx => hx.trans (hHmono x i)) a₁
    obtain ⟨a₀, _, _⟩ := exists_pair_ne α
    let H₀ : AddSubgroup β := H a₀
    have hHeq (a : α) : H a = H₀ := le_antisymm (hHle a a₀) (hHle a₀ a)
    let φ : α → β ⧸ H₀ := fun a => QuotientAddGroup.mk' H₀ (r a)
    have hφ (x : Fin m → α) : φ (A.op (wnuOp m) x) = ∑ k : Fin m, φ (x k) := by
      rw [← map_sum (QuotientAddGroup.mk' H₀) (fun k => r (x k)) Finset.univ]
      exact QuotientAddGroup.eq.mpr <| by
        rw [← hHeq (A.op (wnuOp m) x), mem_shiftAddSubgroup, add_neg_cancel_left]
        exact hsum x
    refine Set.eq_univ_of_forall fun ⟨a, b⟩ => ?_
    obtain ⟨a', ha'⟩ := hsub.2 b
    have hmem : (-r a + r a') + (-r a' + b) ∈ H a := (hHeq a).symm ▸ H₀.add_mem
      (QuotientAddGroup.eq.mp (eq_of_hom_sum_of_isPolynomiallyComplete hPC φ hφ a a'))
      (by rw [← hHeq a', mem_shiftAddSubgroup, add_neg_cancel_left]; exact ha')
    have hcancel : r a + ((-r a + r a') + (-r a' + b)) = b := by
      rw [← add_assoc, add_neg_cancel_left, add_neg_cancel_left]
    exact hcancel ▸ mem_shiftAddSubgroup.mp hmem

end

/-! ### Non-vacuity and boundary witnesses -/

/-- Non-vacuity and separation witness for `HasParallelogram`: on `Fin 2 → Bool`, the diagonal
`{t | t 0 = t 1}` satisfies `HasParallelogram` while the implication relation
`{t | ¬ (t 0 = false ∧ t 1 = true)}` fails `HasParallelogram` across `S = {0}`. -/
private example :
    HasParallelogram ({t : Fin 2 → Bool | t 0 = t 1}) ∧
    ¬ HasParallelogram ({t : Fin 2 → Bool | ¬ (t 0 = false ∧ t 1 = true)}) := by
  refine ⟨fun S a b c d ha hb hc hS hSc => ?_, fun hpar => ?_⟩
  · simp only [Set.mem_ofPred_eq] at ha hb hc ⊢
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · rw [(hS 0 h0).2, (hS 1 h1).2, hb]
    · have hca : c 0 = a 0 := (hS 0 h0).1
      have hcb : c 1 = b 1 := (hSc 1 h1).1
      rw [(hS 0 h0).2, (hSc 1 h1).2, ← ha, ← hca, hc, hcb, ← hb]
    · have hca : c 1 = a 1 := (hS 1 h1).1
      have hcb : c 0 = b 0 := (hSc 0 h0).1
      rw [(hSc 0 h0).2, (hS 1 h1).2, ← hb, ← hcb, hc, hca, ha]
    · rw [(hSc 0 h0).2, (hSc 1 h1).2, ha]
  · have hd := hpar {0} ![true, true] ![false, false] ![true, false] ![false, true]
      (by decide) (by decide) (by decide)
      (fun i hi => by
        obtain rfl : i = 0 := hi
        exact ⟨rfl, rfl⟩)
      (fun i hi => by
        have h1 : i = 1 := by
          have := i.isLt
          have h0 : i ≠ 0 := hi
          exact Fin.ext (by omega)
        subst h1
        exact ⟨rfl, rfl⟩)
    exact hd ⟨rfl, rfl⟩

/-- Boundary witness for `conOn`: on `R = {t : Fin 2 → Bool | t 0 = t 1}` with `S = {0}`,
`conOn R S` equals `SetRel.id` (separating distinct values on `S`), whereas on `R = Set.univ`
`conOn R S` equals `Set.univ`. -/
private example :
    let R : Set (Fin 2 → Bool) := {t | t 0 = t 1}
    let S : Set (Fin 2) := {0}
    ((fun _ : S => false), (fun _ : S => true)) ∉ conOn R S ∧
    conOn (Set.univ : Set (Fin 2 → Bool)) S = Set.univ := by
  refine ⟨fun h => ?_, Set.eq_univ_of_forall fun _ _ _ _ _ => Iff.rfl⟩
  have hiff := h ![false, false] ![true, false]
    (fun i hi => by
      obtain rfl : i = 0 := hi
      exact ⟨rfl, rfl⟩)
    (fun i hi => by
      have h1 : i = 1 := by
        have := i.isLt
        have h0 : i ≠ 0 := hi
        exact Fin.ext (by omega)
      subst h1
      rfl)
  exact Bool.noConfusion (hiff.mp rfl)

end Cslib.Logic.Polymorphism.IdemAlg
