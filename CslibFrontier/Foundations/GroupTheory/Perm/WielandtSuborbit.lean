/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.CompositionFactors
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.GroupAction.Primitive

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Suborbit Composition-Factor Constraint for Preprimitive Permutation Groups

This module is an **intermediate prerequisite step** toward Babai's quasipolynomial graph
isomorphism algorithm (`https://github.com/cslib-community/cslib-frontier/issues/23324`;
[Babai2017GraphIsomorphism]); it formalizes pure finite permutation-group suborbit
composition-factor and prime-divisor bounds without making any standalone graph-isomorphism
algorithmic or complexity claim (and without adding a registered result entry under
`CslibFrontierResults/`).

Building on `Cslib.GroupTheory.IsCompFactor` and Mathlib's
`MulAction.IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive`, we establish the suborbit
composition-factor constraint for finite preprimitive permutation groups (cf.
[DixonMortimer1996] for general permutation-group background; no theorem or section numbers from
uninspected primary texts are claimed here): every composition factor of the pointwise stabilizer
`suborbitKernel G x y` of a nontrivial suborbit `Δ(x) = G_x • y` appears as a composition factor
of the two-point stabilizer action on `Δ(x)` or on the paired suborbit `Δ'(x)`. Consequently,
every composition factor of `MulAction.stabilizer G x` is a composition factor of a subgroup of
`Equiv.Perm (suborbit G x y)`, and every prime dividing `Nat.card (MulAction.stabilizer G x)`
divides `Nat.card (suborbitActionHom G x y).range` and is bounded by `Nat.card (suborbit G x y)`.

## Conventions and boundary cases

Mathlib's `MulAction.IsPreprimitive G α` is vacuous when `|α| ≤ 1`; the main theorems take
distinct points `x, y : α` (`y ≠ x`), supplying `Nontrivial α` (`|α| ≥ 2`) and excluding the
trivial `{x}` suborbit. Regular preprimitive actions (`MulAction.stabilizer G x = ⊥`) are handled
directly without a nonregularity side condition. The definitions carry neither finiteness nor
decidability assumptions, and the finite results assume only `[Finite α]`.

## Main definitions

* `Cslib.GroupTheory.Perm.suborbit`, `pairedSuborbit`: the `G_x`-orbit `Δ(x)` of `y` and its paired
  suborbit `Δ'(x)`.
* `Cslib.GroupTheory.Perm.suborbitKernel`, `pairedSuborbitKernel`: pointwise stabilizers in `G_x` of
  `Δ(x)` and `Δ'(x)`.
* `Cslib.GroupTheory.Perm.suborbitActionHom`, `pairedSuborbitActionHom`,
  `twoPointSuborbitActionHom`, `twoPointPairedSuborbitActionHom`: induced permutation actions on
  `Δ(x)` and `Δ'(x)`.

## Main results

* `Cslib.GroupTheory.Perm.pairedSuborbit_eq_orbit`, `card_pairedSuborbit_eq_card_suborbit`: orbit
  characterization and equal cardinality of paired suborbits.
* `Cslib.GroupTheory.Perm.wielandt_suborbit_compFactors`: every composition factor of
  `suborbitKernel G x y` is a composition factor of `(twoPointSuborbitActionHom G x y).range` or
  `(twoPointPairedSuborbitActionHom G x y y').range`.
* `Cslib.GroupTheory.Perm.wielandt_suborbit_compFactors_stabilizer`,
  `wielandt_suborbit_compFactors_perm`, `wielandt_suborbit_compFactors_perm_fin`: every
  composition factor of `MulAction.stabilizer G x` arises inside a subgroup of
  `Equiv.Perm (suborbit G x y)` (and of `Equiv.Perm (Fin (Nat.card (suborbit G x y)))`).
* `Cslib.GroupTheory.Perm.wielandt_suborbit_prime_dvd_card`, `wielandt_suborbit_prime_le_card`:
  every prime `p` dividing `Nat.card (MulAction.stabilizer G x)` divides
  `Nat.card (suborbitActionHom G x y).range` and satisfies `p ≤ Nat.card (suborbit G x y)`.

## References

* [DixonMortimer1996]: general permutation-group background on suborbits and point stabilizers of
  primitive groups (bibliographic reference only; full text not inspected locally).
* [Babai2017GraphIsomorphism]: graph isomorphism context (tracking issue
  `https://github.com/cslib-community/cslib-frontier/issues/23324`).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.GroupTheory.Perm

open Cslib.GroupTheory
open Cslib.GroupTheory.JordanHolderAndSchurZassenhaus

universe u v

/-! ### 1. Paired suborbits, suborbit kernels, and induced actions -/

/-- The suborbit `Δ(x) = G_x • y` of `y` under `MulAction.stabilizer G x`. -/
@[expose] def suborbit {α : Type u} (G : Subgroup (Equiv.Perm α)) (x y : α) : Set α :=
  MulAction.orbit (MulAction.stabilizer G x) y

/-- Membership characterization for `suborbit G x y`. -/
@[simp] theorem mem_suborbit_iff {α : Type u} (G : Subgroup (Equiv.Perm α)) (x y z : α) :
    z ∈ suborbit G x y ↔ ∃ g : G, g • x = x ∧ g • y = z := by
  rw [suborbit, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨⟨g, hgx⟩, hgy⟩ => ⟨g, hgx, hgy⟩, fun ⟨g, hgx, hgy⟩ => ⟨⟨g, hgx⟩, hgy⟩⟩

/-- The paired suborbit `Δ'(x)` corresponding to `Δ(x) = suborbit G x y`. -/
def pairedSuborbit {α : Type u} (G : Subgroup (Equiv.Perm α)) (x y : α) : Set α :=
  {z : α | ∃ g : G, g • z = x ∧ g • x = y}

/-- Membership characterization for `pairedSuborbit G x y`. -/
@[simp] theorem mem_pairedSuborbit_iff {α : Type u} (G : Subgroup (Equiv.Perm α)) (x y z : α) :
    z ∈ pairedSuborbit G x y ↔ ∃ g : G, g • z = x ∧ g • x = y := by
  simp only [pairedSuborbit, Set.mem_ofPred_eq]

/-- For any `g₀ : G` sending `x ↦ y`, `pairedSuborbit G x y` equals the `G_x`-orbit of
`g₀⁻¹ • x`. -/
theorem pairedSuborbit_eq_orbit {α : Type u} (G : Subgroup (Equiv.Perm α)) {x y : α}
    {g₀ : G} (hg₀ : g₀ • x = y) :
    pairedSuborbit G x y = MulAction.orbit (MulAction.stabilizer G x) (g₀⁻¹ • x) := by
  ext z
  rw [mem_pairedSuborbit_iff, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hgz, hgx⟩
    refine ⟨⟨g⁻¹ * g₀, ?_⟩, ?_⟩
    · change (g⁻¹ * g₀) • x = x; rw [mul_smul, hg₀, ← hgx, inv_smul_smul]
    · change (g⁻¹ * g₀) • (g₀⁻¹ • x) = z; rw [mul_smul, smul_inv_smul, ← hgz, inv_smul_smul]
  · rintro ⟨⟨h, hhx⟩, hhz⟩
    have hhz' : h • (g₀⁻¹ • x) = z := hhz
    refine ⟨g₀ * h⁻¹, by rw [mul_smul, ← hhz', inv_smul_smul, smul_inv_smul],
      by rw [mul_smul, inv_smul_eq_iff.mpr hhx.symm, hg₀]⟩

/-- Pointwise stabilizer in `G_x` of `suborbit G x y`, viewed as a subgroup of `G`. -/
@[expose] def suborbitKernel {α : Type u} (G : Subgroup (Equiv.Perm α)) (x y : α) : Subgroup G :=
  MulAction.stabilizer G x ⊓ fixingSubgroup G (suborbit G x y)

/-- Membership characterization for `suborbitKernel G x y`. -/
@[simp] theorem mem_suborbitKernel_iff {α : Type u} (G : Subgroup (Equiv.Perm α))
    (x y : α) (g : G) :
    g ∈ suborbitKernel G x y ↔ g • x = x ∧ ∀ z ∈ suborbit G x y, g • z = z := by
  simp only [suborbitKernel, Subgroup.mem_inf, MulAction.mem_stabilizer_iff, mem_fixingSubgroup_iff]

/-- `suborbitKernel G x y` is contained in `MulAction.stabilizer G x`. -/
theorem suborbitKernel_le_stabilizer {α : Type u} (G : Subgroup (Equiv.Perm α)) (x y : α) :
    suborbitKernel G x y ≤ MulAction.stabilizer G x :=
  inf_le_left

/-- Pointwise stabilizer in `G_x` of `pairedSuborbit G x y`, viewed as a subgroup of `G`. -/
@[expose] def pairedSuborbitKernel {α : Type u} (G : Subgroup (Equiv.Perm α)) (x y : α) :
    Subgroup G :=
  MulAction.stabilizer G x ⊓ fixingSubgroup G (pairedSuborbit G x y)

/-- Membership characterization for `pairedSuborbitKernel G x y`. -/
@[simp] theorem mem_pairedSuborbitKernel_iff {α : Type u} (G : Subgroup (Equiv.Perm α))
    (x y : α) (g : G) :
    g ∈ pairedSuborbitKernel G x y ↔ g • x = x ∧ ∀ z ∈ pairedSuborbit G x y, g • z = z := by
  simp only [pairedSuborbitKernel, Subgroup.mem_inf, MulAction.mem_stabilizer_iff,
    mem_fixingSubgroup_iff]

/-- `pairedSuborbitKernel G x y` is contained in `MulAction.stabilizer G x`. -/
theorem pairedSuborbitKernel_le_stabilizer {α : Type u} (G : Subgroup (Equiv.Perm α)) (x y : α) :
    pairedSuborbitKernel G x y ≤ MulAction.stabilizer G x :=
  inf_le_left

/-- `MulAction.stabilizer G x` preserves `suborbit G x y`. -/
theorem smul_mem_suborbit {α : Type u} {G : Subgroup (Equiv.Perm α)} {x y : α}
    (h : MulAction.stabilizer G x) {z : α} (hz : z ∈ suborbit G x y) :
    h.val • z ∈ suborbit G x y := by
  obtain ⟨g, hgx, hgy⟩ := (mem_suborbit_iff G x y z).mp hz
  exact (mem_suborbit_iff G x y _).mpr
    ⟨h.val * g, by rw [mul_smul, hgx]; exact h.property, by rw [mul_smul, hgy]⟩

/-- `MulAction.stabilizer G x` preserves `pairedSuborbit G x y`. -/
theorem smul_mem_pairedSuborbit {α : Type u} {G : Subgroup (Equiv.Perm α)} {x y : α}
    (h : MulAction.stabilizer G x) {z : α} (hz : z ∈ pairedSuborbit G x y) :
    h.val • z ∈ pairedSuborbit G x y := by
  obtain ⟨g, hgz, hgx⟩ := (mem_pairedSuborbit_iff G x y z).mp hz
  exact (mem_pairedSuborbit_iff G x y _).mpr ⟨g * h.val⁻¹,
    by rw [mul_smul, inv_smul_smul, hgz],
    by rw [mul_smul, inv_smul_eq_iff.mpr h.property.symm, hgx]⟩

/-- Induced permutation action of `MulAction.stabilizer G x` on `suborbit G x y`. -/
def suborbitActionHom {α : Type u} (G : Subgroup (Equiv.Perm α)) (x y : α) :
    MulAction.stabilizer G x →* Equiv.Perm (suborbit G x y) where
  toFun h :=
    { toFun := fun z => ⟨h.val • z.val, smul_mem_suborbit h z.property⟩
      invFun := fun z => ⟨h⁻¹.val • z.val, smul_mem_suborbit h⁻¹ z.property⟩
      left_inv := fun z => Subtype.ext (inv_smul_smul h.val z.val)
      right_inv := fun z => Subtype.ext (smul_inv_smul h.val z.val) }
  map_one' := by ext z; exact one_smul G z.val
  map_mul' g h := by ext z; exact mul_smul g.val h.val z.val

/-- Evaluation formula for `suborbitActionHom`. -/
@[simp] theorem suborbitActionHom_apply {α : Type u} (G : Subgroup (Equiv.Perm α)) (x y : α)
    (h : MulAction.stabilizer G x) (z : suborbit G x y) :
    (suborbitActionHom G x y h z).val = h.val • z.val := by
  simp only [suborbitActionHom]
  rfl

/-- The kernel of `suborbitActionHom G x y` is `suborbitKernel G x y` inside `G_x`. -/
theorem ker_suborbitActionHom {α : Type u} (G : Subgroup (Equiv.Perm α)) (x y : α) :
    (suborbitActionHom G x y).ker =
      (suborbitKernel G x y).subgroupOf (MulAction.stabilizer G x) := by
  ext ⟨g, hg⟩
  simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_suborbitKernel_iff,
    Equiv.ext_iff, Subtype.ext_iff, suborbitActionHom_apply, Equiv.Perm.coe_one, id_eq,
    Subtype.forall]
  exact ⟨fun h => ⟨hg, h⟩, fun h => h.2⟩

/-- `suborbitKernel G x y` is normal in `MulAction.stabilizer G x`. -/
instance instNormalSuborbitKernel {α : Type u} (G : Subgroup (Equiv.Perm α)) (x y : α) :
    ((suborbitKernel G x y).subgroupOf (MulAction.stabilizer G x)).Normal :=
  ker_suborbitActionHom G x y ▸ MonoidHom.normal_ker (suborbitActionHom G x y)

/-- Induced permutation action of `MulAction.stabilizer G x` on `pairedSuborbit G x y`. -/
def pairedSuborbitActionHom {α : Type u} (G : Subgroup (Equiv.Perm α)) (x y : α) :
    MulAction.stabilizer G x →* Equiv.Perm (pairedSuborbit G x y) where
  toFun h :=
    { toFun := fun z => ⟨h.val • z.val, smul_mem_pairedSuborbit h z.property⟩
      invFun := fun z => ⟨h⁻¹.val • z.val, smul_mem_pairedSuborbit h⁻¹ z.property⟩
      left_inv := fun z => Subtype.ext (inv_smul_smul h.val z.val)
      right_inv := fun z => Subtype.ext (smul_inv_smul h.val z.val) }
  map_one' := by ext z; exact one_smul G z.val
  map_mul' g h := by ext z; exact mul_smul g.val h.val z.val

/-- Evaluation formula for `pairedSuborbitActionHom`. -/
@[simp] theorem pairedSuborbitActionHom_apply {α : Type u} (G : Subgroup (Equiv.Perm α))
    (x y : α) (h : MulAction.stabilizer G x) (z : pairedSuborbit G x y) :
    (pairedSuborbitActionHom G x y h z).val = h.val • z.val := by
  simp only [pairedSuborbitActionHom]
  rfl

/-- The kernel of `pairedSuborbitActionHom G x y` is `pairedSuborbitKernel G x y` inside `G_x`. -/
theorem ker_pairedSuborbitActionHom {α : Type u} (G : Subgroup (Equiv.Perm α)) (x y : α) :
    (pairedSuborbitActionHom G x y).ker =
      (pairedSuborbitKernel G x y).subgroupOf (MulAction.stabilizer G x) := by
  ext ⟨g, hg⟩
  simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_pairedSuborbitKernel_iff,
    Equiv.ext_iff, Subtype.ext_iff, pairedSuborbitActionHom_apply, Equiv.Perm.coe_one, id_eq,
    Subtype.forall]
  exact ⟨fun h => ⟨hg, h⟩, fun h => h.2⟩

/-- `pairedSuborbitKernel G x y` is normal in `MulAction.stabilizer G x`. -/
instance instNormalPairedSuborbitKernel {α : Type u} (G : Subgroup (Equiv.Perm α)) (x y : α) :
    ((pairedSuborbitKernel G x y).subgroupOf (MulAction.stabilizer G x)).Normal :=
  ker_pairedSuborbitActionHom G x y ▸ MonoidHom.normal_ker (pairedSuborbitActionHom G x y)

/-- Induced permutation action of `G_x ⊓ G_y` on `suborbit G x y`. -/
def twoPointSuborbitActionHom {α : Type u} (G : Subgroup (Equiv.Perm α)) (x y : α) :
    ↥(MulAction.stabilizer G x ⊓ MulAction.stabilizer G y) →* Equiv.Perm (suborbit G x y) :=
  (suborbitActionHom G x y).comp (Subgroup.inclusion inf_le_left)

/-- Evaluation formula for `twoPointSuborbitActionHom`. -/
@[simp] theorem twoPointSuborbitActionHom_apply {α : Type u} (G : Subgroup (Equiv.Perm α))
    (x y : α) (h : ↥(MulAction.stabilizer G x ⊓ MulAction.stabilizer G y)) (z : suborbit G x y) :
    (twoPointSuborbitActionHom G x y h z).val = h.val • z.val := by
  simp only [twoPointSuborbitActionHom, MonoidHom.comp_apply, suborbitActionHom_apply,
    Subgroup.coe_inclusion]

/-- The kernel of `twoPointSuborbitActionHom G x y` is `suborbitKernel G x y` inside
`G_x ⊓ G_y`. -/
theorem ker_twoPointSuborbitActionHom {α : Type u} (G : Subgroup (Equiv.Perm α)) (x y : α) :
    (twoPointSuborbitActionHom G x y).ker =
      (suborbitKernel G x y).subgroupOf (MulAction.stabilizer G x ⊓ MulAction.stabilizer G y) := by
  ext ⟨g, hg⟩
  change suborbitActionHom G x y ⟨g, hg.1⟩ = 1 ↔ g ∈ suborbitKernel G x y
  rw [← MonoidHom.mem_ker, ker_suborbitActionHom, Subgroup.mem_subgroupOf]

/-- Induced permutation action of `G_x ⊓ G_{y'}` on `pairedSuborbit G x y`. -/
def twoPointPairedSuborbitActionHom {α : Type u} (G : Subgroup (Equiv.Perm α)) (x y y' : α) :
    ↥(MulAction.stabilizer G x ⊓ MulAction.stabilizer G y') →*
      Equiv.Perm (pairedSuborbit G x y) :=
  (pairedSuborbitActionHom G x y).comp (Subgroup.inclusion inf_le_left)

/-- Evaluation formula for `twoPointPairedSuborbitActionHom`. -/
@[simp] theorem twoPointPairedSuborbitActionHom_apply {α : Type u} (G : Subgroup (Equiv.Perm α))
    (x y y' : α) (h : ↥(MulAction.stabilizer G x ⊓ MulAction.stabilizer G y'))
    (z : pairedSuborbit G x y) :
    (twoPointPairedSuborbitActionHom G x y y' h z).val = h.val • z.val := by
  simp only [twoPointPairedSuborbitActionHom, MonoidHom.comp_apply, pairedSuborbitActionHom_apply,
    Subgroup.coe_inclusion]

/-- The kernel of `twoPointPairedSuborbitActionHom G x y y'` is `pairedSuborbitKernel G x y`
inside `G_x ⊓ G_{y'}`. -/
theorem ker_twoPointPairedSuborbitActionHom {α : Type u} (G : Subgroup (Equiv.Perm α))
    (x y y' : α) :
    (twoPointPairedSuborbitActionHom G x y y').ker =
      (pairedSuborbitKernel G x y).subgroupOf
        (MulAction.stabilizer G x ⊓ MulAction.stabilizer G y') := by
  ext ⟨g, hg⟩
  change pairedSuborbitActionHom G x y ⟨g, hg.1⟩ = 1 ↔ g ∈ pairedSuborbitKernel G x y
  rw [← MonoidHom.mem_ker, ker_pairedSuborbitActionHom, Subgroup.mem_subgroupOf]

private theorem conj_inf_stabilizer {α : Type u} (G : Subgroup (Equiv.Perm α))
    {g₀ : G} {x y y' : α} (hg₀y' : g₀ • y' = x) (hg₀x : g₀ • x = y) :
    (MulAction.stabilizer G x ⊓ MulAction.stabilizer G y).map (MulAut.conj g₀⁻¹).toMonoidHom =
      MulAction.stabilizer G x ⊓ MulAction.stabilizer G y' := by
  rw [Subgroup.map_inf _ _ _ (MulAut.conj g₀⁻¹).injective,
    ← MulAction.stabilizer_smul_eq_stabilizer_map_conj,
    ← MulAction.stabilizer_smul_eq_stabilizer_map_conj,
    inv_smul_eq_iff.mpr hg₀y'.symm, inv_smul_eq_iff.mpr hg₀x.symm, inf_comm]

/-- Paired suborbits of a finite transitive permutation group have equal cardinality. -/
theorem card_pairedSuborbit_eq_card_suborbit {α : Type u} [Finite α]
    (G : Subgroup (Equiv.Perm α)) [MulAction.IsPretransitive G α] (x y : α) :
    Nat.card (pairedSuborbit G x y) = Nat.card (suborbit G x y) := by
  obtain ⟨g₀, hg₀⟩ := MulAction.exists_smul_eq G x y
  let y' : α := g₀⁻¹ • x
  have horb : ∀ z : α, Nat.card (MulAction.orbit (MulAction.stabilizer G x) z) *
      Nat.card ↥(MulAction.stabilizer G x ⊓ MulAction.stabilizer G z) =
      Nat.card (MulAction.stabilizer G x) := fun z => by
    have hEq : MulAction.stabilizer (MulAction.stabilizer G x) z =
        (MulAction.stabilizer G x ⊓ MulAction.stabilizer G z).subgroupOf
          (MulAction.stabilizer G x) := by
      ext ⟨g, hg⟩
      simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf, Subgroup.mem_inf]
      exact ⟨fun h => ⟨hg, h⟩, fun h => h.2⟩
    rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (MulAction.stabilizer G x) z),
      ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv, ← hEq]
    exact (Subgroup.card_eq_card_quotient_mul_card_subgroup _).symm
  have hcard : Nat.card ↥(MulAction.stabilizer G x ⊓ MulAction.stabilizer G y) =
      Nat.card ↥(MulAction.stabilizer G x ⊓ MulAction.stabilizer G y') := by
    rw [← conj_inf_stabilizer G (smul_inv_smul g₀ x) hg₀]
    exact Nat.card_congr (Subgroup.equivMapOfInjective _ (MulAut.conj g₀⁻¹).toMonoidHom
      (MulAut.conj g₀⁻¹).injective).toEquiv
  have hpos : 0 < Nat.card ↥(MulAction.stabilizer G x ⊓ MulAction.stabilizer G y) := Nat.card_pos
  rw [pairedSuborbit_eq_orbit G hg₀, suborbit]
  exact Nat.eq_of_mul_eq_mul_right hpos (by rw [hcard, horb y', ← horb y, hcard])

/-! ### 2. Composition-factor residual and suborbit theorem -/

private def compResidual (𝒞 : ∀ (K : Type u) [Group K], Prop) (H : Type u) [Group H] :
    Subgroup H :=
  ⨅ (N : Subgroup H) (_ : N.Normal)
    (_ : ∀ (K : Type u) [Group K], IsCompFactor K (H ⧸ N) → 𝒞 K), N

private theorem compResidual_le {𝒞 : ∀ (K : Type u) [Group K], Prop} {H : Type u} [Group H]
    (N : Subgroup H) [hN : N.Normal]
    (hC : ∀ (K : Type u) [Group K], IsCompFactor K (H ⧸ N) → 𝒞 K) :
    compResidual 𝒞 H ≤ N :=
  iInf₂_le_of_le N hN (iInf_le _ hC)

private theorem compResidual_map_mulEquiv {𝒞 : ∀ (K : Type u) [Group K], Prop}
    {H₁ H₂ : Type u} [Group H₁] [Group H₂] (e : H₁ ≃* H₂) :
    (compResidual 𝒞 H₁).map e.toMonoidHom = compResidual 𝒞 H₂ := by
  have hle : ∀ {A B : Type u} [Group A] [Group B] (f : A ≃* B),
      (compResidual 𝒞 A).map f.toMonoidHom ≤ compResidual 𝒞 B := fun f => by
    refine le_iInf fun N => le_iInf fun hN => le_iInf fun hC => ?_
    let M : Subgroup _ := N.comap f.toMonoidHom
    have : M.Normal := hN.comap f.toMonoidHom
    have hmap : M.map f.toMonoidHom = N := Subgroup.map_comap_eq_self_of_surjective f.surjective N
    exact (Subgroup.map_mono (compResidual_le M fun K _ hK =>
      hC K ((isCompFactor_of_mulEquiv (QuotientGroup.congr M N f hmap)).mp hK))).trans
      (le_of_eq hmap)
  refine le_antisymm (hle e) ?_
  have hback := Subgroup.map_mono (f := e.toMonoidHom) (hle e.symm)
  have hid : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id H₂ := by
    ext x; exact e.apply_symm_apply x
  rwa [Subgroup.map_map, hid, Subgroup.map_id] at hback

private instance instCharacteristicCompResidual (𝒞 : ∀ (K : Type u) [Group K], Prop)
    (H : Type u) [Group H] : (compResidual 𝒞 H).Characteristic :=
  Subgroup.characteristic_iff_map_eq.mpr fun φ => compResidual_map_mulEquiv φ

private theorem isCompFactor_quotient_compResidual {𝒞 : ∀ (K : Type u) [Group K], Prop}
    (H : Type u) [Group H] [Finite H] :
    ∀ (K : Type u) [Group K], IsCompFactor K (H ⧸ compResidual 𝒞 H) → 𝒞 K := by
  classical
  let : Fintype (Subgroup H) := Fintype.ofFinite (Subgroup H)
  let P : Subgroup H → Prop := fun N =>
    ∃ (_ : N.Normal), ∀ (K : Type u) [Group K], IsCompFactor K (H ⧸ N) → 𝒞 K
  let 𝒮 : Finset (Subgroup H) := Finset.univ.filter P
  have hinf_eq : compResidual 𝒞 H = 𝒮.inf id := le_antisymm
    (Finset.le_inf fun N hN => by
      obtain ⟨_, hC⟩ := (Finset.mem_filter.mp hN).2; exact compResidual_le N hC)
    (le_iInf fun N => le_iInf fun hN => le_iInf fun hC =>
      Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ N, hN, hC⟩))
  have hfin : ∀ T : Finset (Subgroup H), (∀ N ∈ T, P N) → P (T.inf id) := fun T => by
    induction T using Finset.induction_on with
    | empty =>
      intro _; rw [Finset.inf_empty]
      refine ⟨Subgroup.normal_top, fun K _ hK => False.elim ?_⟩
      have : Subsingleton (H ⧸ (⊤ : Subgroup H)) := QuotientGroup.subsingleton_quotient_top
      exact hK.not_subsingleton
    | insert N T _ ih =>
      intro hmem
      obtain ⟨hN, hCN⟩ := hmem N (Finset.mem_insert_self N T)
      obtain ⟨hT, hCT⟩ := ih fun M hM => hmem M (Finset.mem_insert_of_mem hM)
      rw [Finset.inf_insert]; dsimp only [id_eq]
      refine ⟨Subgroup.normal_inf_normal N (T.inf id), fun K _ hK => ?_⟩
      rcases (isCompFactor_quotient_le_iff (M := N ⊓ T.inf id) (R := N) inf_le_left).mp hK
        with hsub | hQN
      · have hEq : (N ⊓ T.inf id).subgroupOf N = (T.inf id).subgroupOf N := by
          ext ⟨x, hx⟩; simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf, hx, true_and]
        have : (N.map (QuotientGroup.mk' (T.inf id))).Normal :=
          hN.map _ (QuotientGroup.mk'_surjective _)
        exact hCT K ((isCompFactor_of_normal_or_quotient _).mpr (Or.inl
          ((isCompFactor_map_quotient_equiv N (T.inf id)).mp
            ((isCompFactor_of_mulEquiv (QuotientGroup.quotientMulEquivOfEq hEq)).mp hsub))))
      · exact hCN K hQN
  obtain ⟨_, hC'⟩ := hfin 𝒮 fun N hN => (Finset.mem_filter.mp hN).2
  exact fun K _ hK =>
    hC' K ((isCompFactor_of_mulEquiv (QuotientGroup.quotientMulEquivOfEq hinf_eq)).mp hK)

private theorem compResidual_idempotent {𝒞 : ∀ (K : Type u) [Group K], Prop}
    (H : Type u) [Group H] [Finite H] :
    compResidual 𝒞 (compResidual 𝒞 H) = ⊤ := by
  let R := compResidual 𝒞 H
  let MR := compResidual 𝒞 R
  let M : Subgroup H := MR.map R.subtype
  have hCM : ∀ (K : Type u) [Group K], IsCompFactor K (H ⧸ M) → 𝒞 K := fun K _ hK => by
    rcases (isCompFactor_quotient_le_iff (Subgroup.map_subtype_le MR)).mp hK with hsub | hQR
    · have hEq : M.subgroupOf R = MR :=
        Subgroup.comap_map_eq_self_of_injective (f := R.subtype) Subtype.coe_injective MR
      exact isCompFactor_quotient_compResidual R K
        ((isCompFactor_of_mulEquiv (QuotientGroup.quotientMulEquivOfEq hEq)).mp hsub)
    · exact isCompFactor_quotient_compResidual H K hQR
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨y, hyMR, hxy⟩ := compResidual_le M hCM x.property
  exact (Subtype.ext hxy) ▸ hyMR

private theorem compResidual_map_idem {𝒞 : ∀ (K : Type u) [Group K], Prop}
    {H : Type u} [Group H] [Finite H] (A : Subgroup H) :
    compResidual 𝒞 ↥((compResidual 𝒞 A).map A.subtype) = ⊤ := by
  let e : compResidual 𝒞 A ≃* (compResidual 𝒞 A).map A.subtype :=
    Subgroup.equivMapOfInjective (compResidual 𝒞 A) A.subtype Subtype.coe_injective
  rw [← compResidual_map_mulEquiv e, compResidual_idempotent A,
    Subgroup.map_top_of_surjective _ e.surjective]

private theorem compResidual_map_conj {𝒞 : ∀ (K : Type u) [Group K], Prop}
    {H : Type u} [Group H] (g₀ : H) {A B : Subgroup H}
    (hAB : A.map (MulAut.conj g₀).toMonoidHom = B) :
    (compResidual 𝒞 B).map B.subtype =
      ((compResidual 𝒞 A).map A.subtype).map (MulAut.conj g₀).toMonoidHom := by
  let e : A ≃* B :=
    (Subgroup.equivMapOfInjective A (MulAut.conj g₀).toMonoidHom
      (MulAut.conj g₀).injective).trans (MulEquiv.subgroupCongr hAB)
  have hcomm : B.subtype.comp e.toMonoidHom = (MulAut.conj g₀).toMonoidHom.comp A.subtype := rfl
  rw [← compResidual_map_mulEquiv e, Subgroup.map_map, hcomm, ← Subgroup.map_map]

private theorem compResidual_le_of_normal_quotient {𝒞 : ∀ (K : Type u) [Group K], Prop}
    {K : Type u} [Group K] [Finite K] {A B : Subgroup K} [hA : A.Normal] [B.Normal]
    (hCB : ∀ (L : Type u) [Group L], IsCompFactor L (K ⧸ B) → 𝒞 L) :
    (compResidual 𝒞 A).map A.subtype ≤ (compResidual 𝒞 B).map B.subtype := by
  let RA : Subgroup K := (compResidual 𝒞 A).map A.subtype
  have hRA_le_B : RA ≤ B := by
    have hcomp_le : compResidual 𝒞 A ≤ B.subgroupOf A :=
      compResidual_le (B.subgroupOf A) fun L _ hL => by
        have : (A.map (QuotientGroup.mk' B)).Normal := hA.map _ (QuotientGroup.mk'_surjective B)
        exact hCB L ((isCompFactor_of_normal_or_quotient _).mpr
          (Or.inl ((isCompFactor_map_quotient_equiv A B).mp hL)))
    exact fun x ⟨a, ha, hEq⟩ => hEq ▸ hcomp_le ha
  let ψ : RA →* B ⧸ compResidual 𝒞 B :=
    (QuotientGroup.mk' (compResidual 𝒞 B)).comp (Subgroup.inclusion hRA_le_B)
  have hCψ : ∀ (L : Type u) [Group L], IsCompFactor L (RA ⧸ ψ.ker) → 𝒞 L := fun L _ hL => by
    have hrange : ψ.range = (RA.subgroupOf B).map (QuotientGroup.mk' (compResidual 𝒞 B)) := by
      ext q
      simp only [MonoidHom.mem_range, MonoidHom.comp_apply, Subgroup.mem_map,
        Subgroup.mem_subgroupOf, Subtype.exists, ψ]
      exact ⟨fun ⟨a, ha, hq⟩ => ⟨a, hRA_le_B ha, ha, hq⟩, fun ⟨a, _, ha, hq⟩ => ⟨a, ha, hq⟩⟩
    have : (RA.subgroupOf B).Normal := Subgroup.normal_subgroupOf
    have : ψ.range.Normal := hrange ▸
      Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective _)
    exact isCompFactor_quotient_compResidual B L ((isCompFactor_of_normal_or_quotient ψ.range).mpr
      (Or.inl ((isCompFactor_of_mulEquiv (QuotientGroup.quotientKerEquivRange ψ)).mp hL)))
  have hker_top : ψ.ker = ⊤ :=
    eq_top_iff.mpr (compResidual_map_idem A ▸ compResidual_le ψ.ker hCψ)
  intro x hxRA
  have hxker : (⟨x, hxRA⟩ : RA) ∈ ψ.ker := hker_top ▸ Subgroup.mem_top _
  exact ⟨⟨x, hRA_le_B hxRA⟩, (QuotientGroup.eq_one_iff _).mp hxker, rfl⟩

private theorem le_normalizer_map_of_normal {H : Type u} [Group H] (A : Subgroup H)
    (N : Subgroup A) [N.Normal] :
    A ≤ Subgroup.normalizer ((N.map A.subtype) : Set H) :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer (Subgroup.map_subtype_le N)).mp (by
    rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective Subtype.coe_injective]
    infer_instance)

private theorem eq_bot_of_stabilizer_le_normalizer {α : Type u}
    (G : Subgroup (Equiv.Perm α)) [MulAction.IsPreprimitive G α]
    {x y : α} (hyx : y ≠ x) {R : Subgroup G}
    (hRx : R ≤ MulAction.stabilizer G x)
    (hNx : MulAction.stabilizer G x ≤ Subgroup.normalizer (R : Set G))
    (hNy : MulAction.stabilizer G y ≤ Subgroup.normalizer (R : Set G)) :
    R = ⊥ := by
  have : Nontrivial α := ⟨⟨x, y, hyx.symm⟩⟩
  have hcx : IsCoatom (MulAction.stabilizer G x) :=
    MulAction.IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive (G := G) (X := α) x
  have hcy : IsCoatom (MulAction.stabilizer G y) :=
    MulAction.IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive (G := G) (X := α) y
  have hnorm_bot : ∀ {M : Subgroup G}, M ≤ MulAction.stabilizer G x → M.Normal → M = ⊥ := by
    intro M hMx hM
    refine eq_bot_iff.mpr fun m hm => Subgroup.mem_bot.mpr (Subtype.ext (Equiv.ext fun a => ?_))
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x a
    have hfix : (g⁻¹ * m * g) • x = x := hMx (by simpa only [inv_inv] using hM.conj_mem m hm g⁻¹)
    change m • (g • x) = g • x
    calc m • (g • x) = g • ((g⁻¹ * m * g) • x) := by rw [mul_smul, mul_smul, smul_inv_smul]
      _ = g • x := by rw [hfix]
  by_cases htop : Subgroup.normalizer (R : Set G) = ⊤
  · exact hnorm_bot hRx (Subgroup.normalizer_eq_top_iff.mp htop)
  · have hNeq : Subgroup.normalizer (R : Set G) = MulAction.stabilizer G x :=
      (eq_of_le_of_not_lt hNx fun hlt => htop (hcx.2 _ hlt)).symm
    have hyx_eq : MulAction.stabilizer G y = MulAction.stabilizer G x :=
      eq_of_le_of_not_lt (hNeq ▸ hNy) fun hlt => hcx.1 (hcy.2 _ hlt)
    obtain ⟨g₀, hg₀⟩ := MulAction.exists_smul_eq G x y
    have hg₀_norm : g₀ ∈ Subgroup.normalizer (MulAction.stabilizer G x : Set G) := by
      rw [Subgroup.mem_normalizer_iff]
      intro h
      change h ∈ MulAction.stabilizer G x ↔ g₀ * h * g₀⁻¹ ∈ MulAction.stabilizer G x
      conv_rhs =>
        rw [← hyx_eq, ← hg₀, MulAction.stabilizer_smul_eq_stabilizer_map_conj, Subgroup.mem_map]
      exact ⟨fun hh => ⟨h, hh, rfl⟩,
        fun ⟨a, ha, hEq⟩ => ((MulAut.conj g₀).injective hEq) ▸ ha⟩
    have hg₀_not : g₀ ∉ MulAction.stabilizer G x := fun h => hyx (hg₀.symm.trans h)
    have hGx_top : Subgroup.normalizer (MulAction.stabilizer G x : Set G) = ⊤ :=
      hcx.2 _ (lt_of_le_of_ne Subgroup.le_normalizer fun hEq => hg₀_not (hEq ▸ hg₀_norm))
    have hGx_bot : MulAction.stabilizer G x = ⊥ :=
      hnorm_bot le_rfl (Subgroup.normalizer_eq_top_iff.mp hGx_top)
    exact eq_bot_iff.mpr (hRx.trans (le_of_eq hGx_bot))

private theorem map_compResidual_sub {H : Type u} [Group H] {𝒞 : ∀ (K : Type u) [Group K], Prop}
    {A K : Subgroup H} (hAK : A ≤ K) :
    ((compResidual 𝒞 (A.subgroupOf K)).map (A.subgroupOf K).subtype).map K.subtype =
      (compResidual 𝒞 A).map A.subtype := by
  let e : A.subgroupOf K ≃* A := Subgroup.subgroupOfEquivOfLe hAK
  have hcomp : K.subtype.comp (A.subgroupOf K).subtype = A.subtype.comp e.toMonoidHom := rfl
  rw [Subgroup.map_map, hcomp, ← Subgroup.map_map, compResidual_map_mulEquiv e]

private theorem wielandt_residual_eq_conj {α : Type u} [Finite α]
    (G : Subgroup (Equiv.Perm α)) {x y y' : α} {g₀ : G} (hg₀y' : g₀ • y' = x) (hg₀x : g₀ • x = y)
    (hy' : y' ∈ pairedSuborbit G x y) (𝒞 : ∀ (K : Type u) [Group K], Prop)
    (hQ1 : ∀ (L : Type u) [Group L],
      IsCompFactor L (twoPointSuborbitActionHom G x y).range → 𝒞 L)
    (hQ2 : ∀ (L : Type u) [Group L],
      IsCompFactor L (twoPointPairedSuborbitActionHom G x y y').range → 𝒞 L) :
    (compResidual 𝒞 (suborbitKernel G x y)).map (suborbitKernel G x y).subtype =
      ((compResidual 𝒞 (pairedSuborbitKernel G x y)).map
        (pairedSuborbitKernel G x y).subtype).map (MulAut.conj g₀).toMonoidHom := by
  let K := MulAction.stabilizer G x ⊓ MulAction.stabilizer G y
  let T'y := (pairedSuborbitKernel G x y).map (MulAut.conj g₀).toMonoidHom
  have hTK : suborbitKernel G x y ≤ K := fun g hg =>
    ⟨suborbitKernel_le_stabilizer G x y hg,
      ((mem_suborbitKernel_iff G x y g).mp hg).2 y (MulAction.mem_orbit_self y)⟩
  have hT'K : T'y ≤ K := by
    rintro _ ⟨t, ht, rfl⟩
    have ht' := (mem_pairedSuborbitKernel_iff G x y t).mp ht
    exact ⟨by simpa [MulAut.conj_apply, ← hg₀y', mul_smul] using congrArg (g₀ • ·) (ht'.2 y' hy'),
      by simpa [MulAut.conj_apply, ← hg₀x, mul_smul] using congrArg (g₀ • ·) ht'.1⟩
  have : ((suborbitKernel G x y).subgroupOf K).Normal :=
    ker_twoPointSuborbitActionHom G x y ▸ MonoidHom.normal_ker _
  let eK : K ≃* ↥(MulAction.stabilizer G x ⊓ MulAction.stabilizer G y') :=
    (Subgroup.equivMapOfInjective K (MulAut.conj g₀⁻¹).toMonoidHom
      (MulAut.conj g₀⁻¹).injective).trans
      (MulEquiv.subgroupCongr (conj_inf_stabilizer G hg₀y' hg₀x))
  have hmap_T' : (T'y.subgroupOf K).map eK.toMonoidHom =
      (pairedSuborbitKernel G x y).subgroupOf _ := by
    ext ⟨h, hh⟩
    rw [Subgroup.mem_map_equiv, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
    have hval : (eK.symm ⟨h, hh⟩).val = (MulAut.conj g₀) h :=
      (MulAut.conj g₀⁻¹).injective <| (congrArg Subtype.val (eK.apply_symm_apply ⟨h, hh⟩)).trans
        (by simp only [MulAut.conj_apply]; group)
    rw [hval, Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]
  have hnorm' : ((pairedSuborbitKernel G x y).subgroupOf _).Normal :=
    ker_twoPointPairedSuborbitActionHom G x y y' ▸ MonoidHom.normal_ker _
  have : (T'y.subgroupOf K).Normal :=
    (hmap_T' ▸ Subgroup.comap_map_eq_self_of_injective eK.injective _) ▸ hnorm'.comap eK.toMonoidHom
  have hres_eq := le_antisymm
    (compResidual_le_of_normal_quotient (A := (suborbitKernel G x y).subgroupOf K)
      (B := T'y.subgroupOf K) fun L _ hL => hQ2 L (isCompFactor_range_of_ker_eq
        (ker_twoPointPairedSuborbitActionHom G x y y')
        ((isCompFactor_of_mulEquiv (QuotientGroup.congr _ _ eK hmap_T')).mp hL)))
    (compResidual_le_of_normal_quotient (A := T'y.subgroupOf K)
      (B := (suborbitKernel G x y).subgroupOf K) fun L _ hL => hQ1 L (isCompFactor_range_of_ker_eq
        (ker_twoPointSuborbitActionHom G x y) hL))
  rw [← map_compResidual_sub hTK, hres_eq, map_compResidual_sub hT'K, compResidual_map_conj g₀ rfl]

private theorem normalizer_compResidual_of_normal {H : Type u} [Group H]
    (𝒞 : ∀ (K : Type u) [Group K], Prop) {U A : Subgroup H} (hUA : U ≤ A)
    [(U.subgroupOf A).Normal] :
    A ≤ Subgroup.normalizer (((compResidual 𝒞 U).map U.subtype) : Set H) := by
  rw [← map_compResidual_sub hUA]
  have : ((compResidual 𝒞 (U.subgroupOf A)).map (U.subgroupOf A).subtype).Normal :=
    ConjAct.normal_of_characteristic_of_normal
  exact le_normalizer_map_of_normal A _

/-- Suborbit composition-factor bound for finite preprimitive permutation groups (cf.
[DixonMortimer1996]): for `G ≤ Equiv.Perm α`, distinct `x, y : α`, and
`y' ∈ pairedSuborbit G x y`, every composition factor of `suborbitKernel G x y` is a composition
factor of `(twoPointSuborbitActionHom G x y).range` or
`(twoPointPairedSuborbitActionHom G x y y').range`. -/
theorem wielandt_suborbit_compFactors {α : Type u} [Finite α]
    (G : Subgroup (Equiv.Perm α)) [MulAction.IsPreprimitive G α]
    {x y y' : α} (hyx : y ≠ x) (hy' : y' ∈ pairedSuborbit G x y)
    {S : Type v} [Group S] (hS : IsCompFactor S (suborbitKernel G x y)) :
    IsCompFactor S (twoPointSuborbitActionHom G x y).range ∨
      IsCompFactor S (twoPointPairedSuborbitActionHom G x y y').range := by
  let 𝒞 : ∀ (K : Type u) [Group K], Prop := fun K _ =>
    IsCompFactor K (twoPointSuborbitActionHom G x y).range ∨
      IsCompFactor K (twoPointPairedSuborbitActionHom G x y y').range
  obtain ⟨g₀, hg₀y', hg₀x⟩ := (mem_pairedSuborbit_iff G x y y').mp hy'
  have hNy : MulAction.stabilizer G y ≤ Subgroup.normalizer
      (((compResidual 𝒞 (suborbitKernel G x y)).map (suborbitKernel G x y).subtype) : Set G) := by
    rw [wielandt_residual_eq_conj G hg₀y' hg₀x hy' 𝒞 (fun _ _ => Or.inl) (fun _ _ => Or.inr)]
    conv_lhs => rw [← hg₀x, MulAction.stabilizer_smul_eq_stabilizer_map_conj]
    exact (Subgroup.map_mono (normalizer_compResidual_of_normal 𝒞
      (pairedSuborbitKernel_le_stabilizer G x y))).trans (Subgroup.le_normalizer_map _)
  have hcomp_bot : compResidual 𝒞 (suborbitKernel G x y) = ⊥ :=
    (Subgroup.map_eq_bot_iff_of_injective _ Subtype.coe_injective).mp
      (eq_bot_of_stabilizer_le_normalizer G hyx
        ((Subgroup.map_subtype_le _).trans (suborbitKernel_le_stabilizer G x y))
        (normalizer_compResidual_of_normal 𝒞 (suborbitKernel_le_stabilizer G x y)) hNy)
  obtain ⟨s, i, hs, ⟨eS⟩⟩ := hS
  exact (isCompFactor_quotient_compResidual (suborbitKernel G x y) (s.factor i)
    ((isCompFactor_of_mulEquiv (QuotientGroup.quotientMulEquivOfEq hcomp_bot.symm)).mp
      ((isCompFactor_of_mulEquiv QuotientGroup.quotientBot).mpr
        ⟨s, i, hs, ⟨MulEquiv.refl _⟩⟩))).imp
    (isCompFactor_congr_left eS).mpr (isCompFactor_congr_left eS).mpr

/-! ### 3. Corollaries for point stabilizers and prime divisors -/

/-- Every composition factor of `MulAction.stabilizer G x` is a composition factor of
`(suborbitActionHom G x y).range`, `(twoPointSuborbitActionHom G x y).range`, or
`(twoPointPairedSuborbitActionHom G x y y').range`. -/
theorem wielandt_suborbit_compFactors_stabilizer {α : Type u} [Finite α]
    (G : Subgroup (Equiv.Perm α)) [MulAction.IsPreprimitive G α]
    {x y y' : α} (hyx : y ≠ x) (hy' : y' ∈ pairedSuborbit G x y)
    {S : Type v} [Group S] (hS : IsCompFactor S (MulAction.stabilizer G x)) :
    IsCompFactor S (suborbitActionHom G x y).range ∨
      IsCompFactor S (twoPointSuborbitActionHom G x y).range ∨
      IsCompFactor S (twoPointPairedSuborbitActionHom G x y y').range := by
  let f := (suborbitActionHom G x y).rangeRestrict
  rcases (isCompFactor_of_surjective_iff (f := f) (MonoidHom.rangeRestrict_surjective _)).mp hS
    with hker | hrange
  · have hker_eq : f.ker = (suborbitKernel G x y).subgroupOf (MulAction.stabilizer G x) := by
      rw [MonoidHom.ker_rangeRestrict, ker_suborbitActionHom]
    have hT : IsCompFactor S (suborbitKernel G x y) :=
      (isCompFactor_of_mulEquiv
        (Subgroup.subgroupOfEquivOfLe (suborbitKernel_le_stabilizer G x y))).mp
        ((isCompFactor_of_mulEquiv (MulEquiv.subgroupCongr hker_eq)).mp hker)
    exact Or.inr (wielandt_suborbit_compFactors G hyx hy' hT)
  · exact Or.inl hrange

/-- Every composition factor of `MulAction.stabilizer G x` is a composition factor of a subgroup
of `Equiv.Perm (suborbit G x y)`. -/
theorem wielandt_suborbit_compFactors_perm {α : Type u} [Finite α]
    (G : Subgroup (Equiv.Perm α)) [MulAction.IsPreprimitive G α]
    {x y : α} (hyx : y ≠ x)
    {S : Type v} [Group S] (hS : IsCompFactor S (MulAction.stabilizer G x)) :
    ∃ H : Subgroup (Equiv.Perm (suborbit G x y)), IsCompFactor S H := by
  obtain ⟨g₀, hg₀⟩ := MulAction.exists_smul_eq G x y
  let y' : α := g₀⁻¹ • x
  have hy' : y' ∈ pairedSuborbit G x y := (mem_pairedSuborbit_iff G x y y').mpr
    ⟨g₀, smul_inv_smul g₀ x, hg₀⟩
  rcases wielandt_suborbit_compFactors_stabilizer G hyx hy' hS with h1 | h2 | h3
  · exact ⟨(suborbitActionHom G x y).range, h1⟩
  · exact ⟨(twoPointSuborbitActionHom G x y).range, h2⟩
  · let : Fintype (pairedSuborbit G x y) := Fintype.ofFinite _
    let : Fintype (suborbit G x y) := Fintype.ofFinite _
    have hcard : Fintype.card (pairedSuborbit G x y) = Fintype.card (suborbit G x y) := by
      simpa only [Nat.card_eq_fintype_card] using card_pairedSuborbit_eq_card_suborbit G x y
    let φ := Equiv.permCongrHom (Fintype.equivOfCardEq hcard)
    let Q₂ := (twoPointPairedSuborbitActionHom G x y y').range
    exact ⟨Q₂.map φ.toMonoidHom,
      (isCompFactor_of_mulEquiv (Subgroup.equivMapOfInjective Q₂ φ.toMonoidHom φ.injective)).mp h3⟩

/-- Every composition factor of `MulAction.stabilizer G x` is a composition factor of a subgroup
of `Equiv.Perm (Fin (Nat.card (suborbit G x y)))`. -/
theorem wielandt_suborbit_compFactors_perm_fin {α : Type u} [Finite α]
    (G : Subgroup (Equiv.Perm α)) [MulAction.IsPreprimitive G α]
    {x y : α} (hyx : y ≠ x)
    {S : Type v} [Group S] (hS : IsCompFactor S (MulAction.stabilizer G x)) :
    ∃ H : Subgroup (Equiv.Perm (Fin (Nat.card (suborbit G x y)))), IsCompFactor S H := by
  obtain ⟨H, hH⟩ := wielandt_suborbit_compFactors_perm G hyx hS
  let : Fintype (suborbit G x y) := Fintype.ofFinite _
  have hcard : Fintype.card (suborbit G x y) = Fintype.card (Fin (Nat.card (suborbit G x y))) := by
    rw [Fintype.card_fin, Nat.card_eq_fintype_card]
  let φ := Equiv.permCongrHom (Fintype.equivOfCardEq hcard)
  exact ⟨H.map φ.toMonoidHom,
    (isCompFactor_of_mulEquiv (Subgroup.equivMapOfInjective H φ.toMonoidHom φ.injective)).mp hH⟩

private theorem not_dvd_card_iff_compFactors {H : Type u} [Group H] [Finite H]
    {p : ℕ} (hp : p.Prime) :
    (¬ p ∣ Nat.card H) ↔ ∀ (K : Type u) [Group K], IsCompFactor K H → ¬ p ∣ Nat.card K := by
  refine ⟨fun hH K _ hK hKdvd => hH (hKdvd.trans hK.card_dvd), fun hall hHdvd => ?_⟩
  obtain ⟨s, hs⟩ := exists_composition_subnormalChain H
  rw [← subnormalChain_card_prod s] at hHdvd
  obtain ⟨i, -, hi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hHdvd
  exact hall (s.factor i) ⟨s, i, hs, ⟨MulEquiv.refl _⟩⟩ hi

/-- Prime-divisor bound for point stabilizers (cf. [DixonMortimer1996]): every prime `p`
dividing `Nat.card (MulAction.stabilizer G x)` divides
`Nat.card (suborbitActionHom G x y).range`. -/
theorem wielandt_suborbit_prime_dvd_card {α : Type u} [Finite α]
    (G : Subgroup (Equiv.Perm α)) [MulAction.IsPreprimitive G α]
    {x y : α} (hyx : y ≠ x) {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ Nat.card (MulAction.stabilizer G x)) :
    p ∣ Nat.card (suborbitActionHom G x y).range := by
  by_contra hndvd
  let 𝒞 : ∀ (K : Type u) [Group K], Prop := fun K _ => ¬ p ∣ Nat.card K
  have hPx_le_T := compResidual_le ((suborbitKernel G x y).subgroupOf (MulAction.stabilizer G x))
    fun K _ hK => (not_dvd_card_iff_compFactors hp).mp hndvd K
      (isCompFactor_range_of_ker_eq (ker_suborbitActionHom G x y) hK)
  let Px := (compResidual 𝒞 (MulAction.stabilizer G x)).map (MulAction.stabilizer G x).subtype
  let Py := (compResidual 𝒞 (MulAction.stabilizer G y)).map (MulAction.stabilizer G y).subtype
  have hPx_le_Gy : Px ≤ MulAction.stabilizer G y := by
    rintro _ ⟨⟨g, _⟩, hgP, rfl⟩
    exact ((mem_suborbitKernel_iff G x y g).mp (hPx_le_T hgP)).2 y (MulAction.mem_orbit_self y)
  obtain ⟨g₀, hg₀⟩ := MulAction.exists_smul_eq G x y
  have hPy_eq : Py = Px.map (MulAut.conj g₀).toMonoidHom :=
    compResidual_map_conj g₀ (hg₀ ▸ (MulAction.stabilizer_smul_eq_stabilizer_map_conj g₀ x).symm)
  let ψ : Px →* MulAction.stabilizer G y ⧸ compResidual 𝒞 (MulAction.stabilizer G y) :=
    (QuotientGroup.mk' _).comp (Subgroup.inclusion hPx_le_Gy)
  have hndvd_ψ : ¬ p ∣ Nat.card (Px ⧸ ψ.ker) := fun h =>
    ((not_dvd_card_iff_compFactors hp).mpr (isCompFactor_quotient_compResidual _))
      (((Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv) ▸ h).trans
        (Subgroup.card_subgroup_dvd_card ψ.range))
  have hker_top : ψ.ker = ⊤ := eq_top_iff.mpr
    (compResidual_map_idem (MulAction.stabilizer G x) ▸
      compResidual_le ψ.ker ((not_dvd_card_iff_compFactors hp).mp hndvd_ψ))
  have hPx_le_Py : Px ≤ Py := fun a ha => by
    have hmem : (⟨a, ha⟩ : Px) ∈ ψ.ker := hker_top ▸ Subgroup.mem_top _
    exact ⟨⟨a, hPx_le_Gy ha⟩, (QuotientGroup.eq_one_iff _).mp hmem, rfl⟩
  have hPx_eq_Py : Px = Py := Subgroup.eq_of_le_of_card_ge hPx_le_Py (le_of_eq (by
    rw [hPy_eq]
    exact (Nat.card_congr (Subgroup.equivMapOfInjective Px (MulAut.conj g₀).toMonoidHom
      (MulAut.conj g₀).injective).toEquiv).symm))
  have hcomp_bot : compResidual 𝒞 (MulAction.stabilizer G x) = ⊥ :=
    (Subgroup.map_eq_bot_iff_of_injective _ Subtype.coe_injective).mp
      (eq_bot_of_stabilizer_le_normalizer G hyx (R := Px) (Subgroup.map_subtype_le _)
        (le_normalizer_map_of_normal (MulAction.stabilizer G x) _)
        (hPx_eq_Py ▸ le_normalizer_map_of_normal (MulAction.stabilizer G y) _))
  have hcard_eq : Nat.card (MulAction.stabilizer G x) =
      Nat.card (MulAction.stabilizer G x ⧸ compResidual 𝒞 (MulAction.stabilizer G x)) :=
    Nat.card_congr (QuotientGroup.quotientBot.symm.trans
      (QuotientGroup.quotientMulEquivOfEq hcomp_bot.symm)).toEquiv
  exact ((not_dvd_card_iff_compFactors hp).mpr (isCompFactor_quotient_compResidual _))
    (hcard_eq ▸ hdvd)

/-- Every prime `p` dividing `Nat.card (MulAction.stabilizer G x)` satisfies
`p ≤ Nat.card (suborbit G x y)`. -/
theorem wielandt_suborbit_prime_le_card {α : Type u} [Finite α]
    (G : Subgroup (Equiv.Perm α)) [MulAction.IsPreprimitive G α]
    {x y : α} (hyx : y ≠ x) {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ Nat.card (MulAction.stabilizer G x)) :
    p ≤ Nat.card (suborbit G x y) := by
  classical
  have h1 : p ∣ Nat.card (suborbitActionHom G x y).range :=
    wielandt_suborbit_prime_dvd_card G hyx hp hdvd
  have h2 : Nat.card (suborbitActionHom G x y).range ∣ Nat.card (Equiv.Perm (suborbit G x y)) :=
    Subgroup.card_subgroup_dvd_card _
  have h3 : Nat.card (Equiv.Perm (suborbit G x y)) = (Nat.card (suborbit G x y)).factorial := by
    let : Fintype (suborbit G x y) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.card_eq_fintype_card]
  exact hp.dvd_factorial.mp (h3 ▸ h1.trans h2)

end Cslib.GroupTheory.Perm
