/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.JordanHolderSchreierSchurZassenhausAndFitting
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.GroupTheory.GroupAction.Primitive

import CslibFrontier.Foundations.GroupTheory.CompositionFactors
import Mathlib.Data.Finite.Perm

/-!
# Block Systems, Wreath Order Bounds, Orbital Graphs, and Luks's Class `Γ_d`

Foundational permutation-group and finite-group primitives serving both small-index subgroup bounds
(such as `CslibFrontier.Computability.Circuit.Boolean.SymmetricCircuit.SupportTheorem`) and as an
intermediate algebraic step toward Babai's quasipolynomial graph isomorphism algorithm tracked in
[issue #11385](https://github.com/cslib-community/cslib-frontier/issues/11385)
([Babai2017GraphIsomorphism]; [DixonMortimer1996]). This module establishes the algebraic
group-action and composition-factor primitives only; the algorithmic graph-isomorphism reduction
remains open under issue #11385.

## Main contents

1. **Block systems and primitivity** ([DixonMortimer1996]):
   characterization of preprimitivity on `MulAction.orbit G B` via block maximality
   (`isPreprimitive_blockOrbit_iff_maximal`), equivariant transport of preprimitivity to the range
   of a permutation representation (`isPreprimitive_of_equivariant`), and existence of a maximal
   proper block giving a nontrivial preprimitive quotient action (`exists_primitive_block`), using
   Mathlib's `MulAction.toPermHom G (MulAction.orbit G B)` directly.
2. **Imprimitive wreath cardinality bounds** ([DixonMortimer1996]):
   injective embedding `blockKernelEmbed` of `(MulAction.toPermHom G (MulAction.orbit G B)).ker`
   into the product of block-wise symmetric groups `(C : MulAction.orbit G B) → Equiv.Perm C`,
   together with the resulting cardinality divisibility (`card_ker_toPermHom_orbit_dvd`,
   `card_dvd_wreath_of_nonempty`) and upper bound (`card_le_wreath_of_nonempty`). These theorems
   prove the cardinality divisibility and inequality consequences without defining a wreath-product
   type or embedding `G` into one.
3. **Orbital graphs and primitivity** ([DixonMortimer1996]):
   undirected orbital graphs (`orbitalGraph`, `orbitalGraph_adj`, `orbitalGraph_adj_smul`), the
   block property of invariant equivalence classes and graph reachability classes
   (`isBlock_setOf_equiv_of_smul_invariant`, `isBlock_reachable_of_adj_invariant`), and the
   orbital-graph characterization of preprimitivity (Higman's criterion,
   `isPreprimitive_iff_forall_orbitalGraph_connected`).
4. **Luks's class `Γ_d`** ([Babai2017GraphIsomorphism]):
   `InLuksGamma`, Jordan–Hölder equivalence (`InLuksGamma.forall_factor`,
   `inLuksGamma_iff_forall_composition`), finiteness (`InLuksGamma.finite`), trivial-group
   membership (`inLuksGamma_of_subsingleton`), degree monotonicity (`InLuksGamma.mono`),
   isomorphism transfer (`InLuksGamma.of_mulEquiv`), and closure under extensions
   (`inLuksGamma_of_normal_quotient`), quotients (`inLuksGamma_quotient`,
   `InLuksGamma.of_surjective`), faithful permutation actions on at most `d` points
   (`inLuksGamma_of_subgroup_perm`, `inLuksGamma_of_embedding_perm`, `inLuksGamma_perm`,
   `inLuksGamma_of_card_le`), and subgroups (`inLuksGamma_subgroup`, `InLuksGamma.of_injective`).

## Conventions and boundary behavior

- Mathlib's `MulAction.IsPretransitive` and `MulAction.IsPreprimitive` hold vacuously on empty
  and subsingleton domains (`n = 0, 1`), whereas [DixonMortimer1996] assumes nonempty domains.
  Accordingly, `isPreprimitive_iff_forall_orbitalGraph_connected` holds for all `α` (both sides
  vacuously true when `Subsingleton α`), `isPreprimitive_blockOrbit_iff_maximal` holds including
  `B = Set.univ` (where `MulAction.orbit G Set.univ` is subsingleton), and
  `exists_primitive_block` assumes `[Nontrivial α]` and yields `Nontrivial (MulAction.orbit G B)`.
- `InLuksGamma d G` is defined existentially over `SubnormalChain` without a `[Finite G]`
  guard so it is non-vacuous on infinite groups (`InLuksGamma.finite` derives `Finite G`). For
  `d ≤ 1`, `Equiv.Perm (Fin d)` is subsingleton, so `InLuksGamma d G` holds iff `Subsingleton G`.
-/

public section

open scoped Pointwise

namespace Cslib.GroupTheory.Perm

open Cslib.GroupTheory
open Cslib.GroupTheory.JordanHolderAndSchurZassenhaus

/-! ### 1. Block Systems and Primitivity -/

section BlockAction

variable (G : Type*) [Group G] {α : Type*} [MulAction G α]

private theorem stabilizer_ne_top_of_ne_univ {G : Type*} [Group G] {α : Type*} [MulAction G α]
    [MulAction.IsPretransitive G α] {B : Set α} (hB_ne : B.Nonempty) (hB_top : B ≠ Set.univ) :
    MulAction.stabilizer G B ≠ ⊤ := fun htop => hB_top <| Set.eq_univ_iff_forall.mpr fun x => by
  obtain ⟨a, ha⟩ := hB_ne
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G a x
  exact (MulAction.mem_stabilizer_iff.mp (htop ▸ Subgroup.mem_top g)) ▸ Set.smul_mem_smul_set ha

private theorem nontrivial_orbit_of_ne_univ {G : Type*} [Group G] {α : Type*} [MulAction G α]
    [MulAction.IsPretransitive G α] {B : Set α} (hB_ne : B.Nonempty) (hB_top : B ≠ Set.univ) :
    Nontrivial (MulAction.orbit G B) := by
  obtain ⟨a, ha⟩ := hB_ne
  have ⟨x, hx⟩ : ∃ x : α, x ∉ B := by
    by_contra h
    push Not at h
    exact hB_top (Set.eq_univ_iff_forall.mpr h)
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G a x
  refine ⟨⟨B, MulAction.mem_orbit_self B⟩, ⟨g • B, MulAction.mem_orbit B g⟩, fun hEq => ?_⟩
  exact hx ((show B = g • B from congrArg Subtype.val hEq).symm ▸ ⟨a, ha, hg⟩)

/-- For a pretransitive action and nonempty block `B`, the induced action on `MulAction.orbit G B`
is preprimitive iff no proper block strictly contains `B`. -/
theorem isPreprimitive_blockOrbit_iff_maximal {G : Type*} [Group G] {α : Type*} [MulAction G α]
    [MulAction.IsPretransitive G α] {B : Set α} (hB : MulAction.IsBlock G B)
    (hB_ne : B.Nonempty) :
    MulAction.IsPreprimitive G (MulAction.orbit G B) ↔
      ∀ B' : Set α, MulAction.IsBlock G B' → B ⊂ B' → B' = Set.univ := by
  by_cases hB_top : B = Set.univ
  · subst hB_top
    have : Subsingleton (MulAction.orbit G (Set.univ : Set α)) :=
      ⟨fun ⟨_, _, hg₁⟩ ⟨_, _, hg₂⟩ => Subtype.ext <|
        hg₁.symm.trans (Set.smul_set_univ.trans (Set.smul_set_univ.symm.trans hg₂))⟩
    exact ⟨fun _ _ _ hssub => (not_ssubset_of_subset (Set.subset_univ _) hssub).elim,
      fun _ => MulAction.IsPreprimitive.of_subsingleton⟩
  · obtain ⟨a, ha⟩ := hB_ne
    have : Nontrivial (MulAction.orbit G B) := nontrivial_orbit_of_ne_univ ⟨a, ha⟩ hB_top
    let e := MulAction.block_stabilizerOrderIso G a
    let b₀ : MulAction.orbit G B := ⟨B, MulAction.mem_orbit_self B⟩
    have hstab : MulAction.stabilizer G b₀ = MulAction.stabilizer G B := by
      ext g
      simp [b₀, MulAction.mem_stabilizer_iff, Subtype.ext_iff]
    rw [← MulAction.isCoatom_stabilizer_iff_preprimitive G b₀, hstab]
    refine ⟨fun hco B' hB' hssub => by_contra fun hne => ?_, fun hmax =>
      ⟨stabilizer_ne_top_of_ne_univ ⟨a, ha⟩ hB_top, fun H hlt => ?_⟩⟩
    · have ha' : a ∈ B' := hssub.subset ha
      exact stabilizer_ne_top_of_ne_univ ⟨a, ha'⟩ hne <| hco.2 _ (e.strictMono
        (show (⟨B, ha, hB⟩ : MulAction.BlockMem G a) < ⟨B', ha', hB'⟩ from hssub))
    · have hle : MulAction.stabilizer G a ≤ H := (hB.stabilizer_le ha).trans hlt.le
      let bH : MulAction.BlockMem G a := e.symm ⟨H, hle⟩
      have hssub : B ⊂ bH.val :=
        (e.symm.strictMono (show e ⟨B, ha, hB⟩ < ⟨H, hle⟩ from hlt)).trans_eq'
          (e.symm_apply_apply _)
      have hbH_top : bH = ⊤ := Subtype.ext (hmax bH.val bH.property.2 hssub)
      simpa [bH] using congrArg e hbH_top

/-- Equivariant transport of preprimitivity to the range of a permutation representation: if `G`
acts preprimitively on `α` and `e : β ≃ α` intertwines `φ : G →* Equiv.Perm β` with the `G`-action
on `α`, then `φ.range` acts preprimitively on `β`. -/
theorem isPreprimitive_of_equivariant {G α β : Type*} [Group G] [MulAction G α]
    [MulAction.IsPreprimitive G α] (φ : G →* Equiv.Perm β) (e : β ≃ α)
    (heq : ∀ (g : G) (x : β), e (φ g x) = g • e x) :
    MulAction.IsPreprimitive φ.range β :=
  MulAction.IsPreprimitive.of_surjective
    (f := ({
      toFun := e.symm
      map_smul' := fun g a => e.symm_apply_eq.mpr
        ((heq g (e.symm a)).trans (congrArg (g • ·) (e.apply_symm_apply a))).symm
    } : α →ₑ[φ.rangeRestrict] β))
    e.symm.surjective

/-- Every pretransitive action on a nontrivial finite type admits a proper nonempty block `B`
whose orbit is nontrivial and carries a preprimitive `G`-action. -/
theorem exists_primitive_block [MulAction.IsPretransitive G α] [Finite α] [Nontrivial α] :
    ∃ B : Set α, MulAction.IsBlock G B ∧ B.Nonempty ∧ B ≠ Set.univ ∧
      Nontrivial (MulAction.orbit G B) ∧ MulAction.IsPreprimitive G (MulAction.orbit G B) := by
  classical
  let _ : Fintype (Set α) := Fintype.ofFinite (Set α)
  let S : Finset (Set α) :=
    Finset.univ.filter fun B : Set α => MulAction.IsBlock G B ∧ B.Nonempty ∧ B ≠ Set.univ
  have hS_ne : S.Nonempty := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne α
    exact ⟨{a}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, MulAction.IsBlock.singleton,
      Set.singleton_nonempty a, fun h => hab (Set.mem_singleton_iff.mp (h ▸ Set.mem_univ b)).symm⟩⟩
  obtain ⟨B, hB_mem, hB_max⟩ := Finset.exists_max_image S Set.ncard hS_ne
  obtain ⟨hB, hB_ne, hB_top⟩ := (Finset.mem_filter.mp hB_mem).2
  refine ⟨B, hB, hB_ne, hB_top, nontrivial_orbit_of_ne_univ hB_ne hB_top,
    (isPreprimitive_blockOrbit_iff_maximal hB hB_ne).mpr fun B' hB' hssub =>
      by_contra fun hne => ?_⟩
  have hle := hB_max B' (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hB', hB_ne.mono hssub.subset, hne⟩)
  exact (Set.ncard_lt_ncard hssub (Set.toFinite B')).not_ge hle

end BlockAction

/-! ### 2. Imprimitive Wreath Order Bounds -/

section WreathBound

variable (G : Type*) [Group G] {α : Type*} [MulAction G α]

/-- Embedding of `(MulAction.toPermHom G (MulAction.orbit G B)).ker` into the direct product
`∏ C : MulAction.orbit G B, Equiv.Perm C` of block-wise symmetric groups. -/
@[expose] def blockKernelEmbed (B : Set α) :
    (MulAction.toPermHom G (MulAction.orbit G B)).ker →*
      ((C : MulAction.orbit G B) → Equiv.Perm C) :=
  MonoidHom.pi fun C =>
    MulAction.toPermHom _ ({
      carrier := C.val
      smul_mem' := fun g _ hx =>
        (congrArg Subtype.val (Equiv.Perm.congr_fun g.property C)) ▸ Set.smul_mem_smul_set hx
    } : SubMulAction (MulAction.toPermHom G (MulAction.orbit G B)).ker α)

@[simp]
theorem blockKernelEmbed_apply_coe (B : Set α)
    (g : (MulAction.toPermHom G (MulAction.orbit G B)).ker)
    (C : MulAction.orbit G B) (x : C.val) :
    (blockKernelEmbed G B g C x : α) = (g : G) • (x : α) :=
  rfl

/-- For a faithful pretransitive action and nonempty `B`, `blockKernelEmbed G B` is injective. -/
theorem blockKernelEmbed_injective [FaithfulSMul G α] [MulAction.IsPretransitive G α]
    {B : Set α} (hB_ne : B.Nonempty) :
    Function.Injective (blockKernelEmbed G B) := fun _ _ hEq => Subtype.ext <|
  eq_of_smul_eq_smul (α := α) fun x => by
    obtain ⟨b, hb⟩ := hB_ne
    obtain ⟨h, hh⟩ := MulAction.exists_smul_eq G b x
    let C : MulAction.orbit G B := ⟨h • B, MulAction.mem_orbit B h⟩
    have hx : x ∈ C.val := ⟨b, hb, hh⟩
    simpa using congrArg (fun f => (f C ⟨x, hx⟩ : α)) hEq

/-- Divisibility bound for the kernel of the induced action on `MulAction.orbit G B`:
`Nat.card (toPermHom G (orbit G B)).ker ∣ (Nat.card B)! ^ Nat.card (orbit G B)`. -/
theorem card_ker_toPermHom_orbit_dvd [FaithfulSMul G α] [MulAction.IsPretransitive G α] [Finite α]
    {B : Set α} (hB_ne : B.Nonempty) :
    Nat.card (MulAction.toPermHom G (MulAction.orbit G B)).ker ∣
      (Nat.card B).factorial ^ Nat.card (MulAction.orbit G B) := by
  classical
  let _ : Fintype (MulAction.orbit G B) := Fintype.ofFinite (MulAction.orbit G B)
  let φ := blockKernelEmbed G B
  have htr : ∀ C : MulAction.orbit G B, Nat.card C = Nat.card B := fun C => by
    obtain ⟨g, hg⟩ := C.property
    dsimp only at hg
    exact (Nat.card_congr (α := B) (β := C)
      ⟨fun x => ⟨g • x.val, (Set.ext_iff.mp hg _).mp (Set.smul_mem_smul_set x.property)⟩,
        fun x => ⟨g⁻¹ • x.val,
          Set.mem_smul_set_iff_inv_smul_mem.mp ((Set.ext_iff.mp hg _).mpr x.property)⟩,
        fun x => Subtype.ext (inv_smul_smul g x.val),
        fun x => Subtype.ext (smul_inv_smul g x.val)⟩).symm
  rw [Nat.card_congr (MonoidHom.ofInjective (blockKernelEmbed_injective G hB_ne)).toEquiv]
  convert Subgroup.card_subgroup_dvd_card φ.range using 1
  rw [Nat.card_pi]
  simp only [Nat.card_perm, htr, Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]

/-- Wreath-product cardinality divisibility bound for a faithful pretransitive group action:
`Nat.card G ∣ (Nat.card B)! ^ Nat.card (MulAction.orbit G B) * (Nat.card (MulAction.orbit G B))!`.
-/
theorem card_dvd_wreath_of_nonempty [FaithfulSMul G α] [MulAction.IsPretransitive G α] [Finite α]
    {B : Set α} (hB_ne : B.Nonempty) :
    Nat.card G ∣
      (Nat.card B).factorial ^ Nat.card (MulAction.orbit G B) *
        (Nat.card (MulAction.orbit G B)).factorial := by
  let ψ := MulAction.toPermHom G (MulAction.orbit G B)
  have hsplit : Nat.card G = Nat.card ψ.range * Nat.card ψ.ker := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv]
  have hdvd_range : Nat.card ψ.range ∣ (Nat.card (MulAction.orbit G B)).factorial := by
    rw [← Nat.card_perm]
    exact Subgroup.card_subgroup_dvd_card ψ.range
  rw [hsplit, mul_comm]
  exact Nat.mul_dvd_mul (card_ker_toPermHom_orbit_dvd G hB_ne) hdvd_range

/-- Imprimitive wreath-product cardinality upper bound:
`Nat.card G ≤ (Nat.card B)! ^ Nat.card (MulAction.orbit G B) * (Nat.card (MulAction.orbit G B))!`.
-/
theorem card_le_wreath_of_nonempty [FaithfulSMul G α] [MulAction.IsPretransitive G α] [Finite α]
    {B : Set α} (hB_ne : B.Nonempty) :
    Nat.card G ≤
      (Nat.card B).factorial ^ Nat.card (MulAction.orbit G B) *
        (Nat.card (MulAction.orbit G B)).factorial :=
  Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos (Nat.factorial_pos _)) (Nat.factorial_pos _))
    (card_dvd_wreath_of_nonempty G hB_ne)

end WreathBound

/-! ### 3. Orbital Graphs and Primitivity -/

section OrbitalGraph

/-- The undirected orbital graph generated by `(a, b)` under the action of `G`. -/
@[expose] def orbitalGraph (G : Type*) {α : Type*} [SMul G α] (a b : α) : SimpleGraph α where
  Adj x y := x ≠ y ∧ ((∃ g : G, g • a = x ∧ g • b = y) ∨ (∃ g : G, g • a = y ∧ g • b = x))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp]
theorem orbitalGraph_adj (G : Type*) {α : Type*} [SMul G α] (a b x y : α) :
    (orbitalGraph G a b).Adj x y ↔
      x ≠ y ∧ ((∃ g : G, g • a = x ∧ g • b = y) ∨ (∃ g : G, g • a = y ∧ g • b = x)) :=
  Iff.rfl

/-- Every orbital graph of a group action is `G`-invariant. -/
theorem orbitalGraph_adj_smul (G : Type*) [Group G] {α : Type*} [MulAction G α]
    (a b : α) (g : G) {x y : α} :
    (orbitalGraph G a b).Adj (g • x) (g • y) ↔ (orbitalGraph G a b).Adj x y := by
  have horb : ∀ u v : α, (∃ k : G, k • a = g • u ∧ k • b = g • v) ↔
      ∃ k : G, k • a = u ∧ k • b = v := fun u v =>
    ⟨fun ⟨k, hku, hkv⟩ =>
      ⟨g⁻¹ * k, by rw [mul_smul, hku, inv_smul_smul], by rw [mul_smul, hkv, inv_smul_smul]⟩,
     fun ⟨k, hku, hkv⟩ => ⟨g * k, by rw [mul_smul, hku], by rw [mul_smul, hkv]⟩⟩
  simp only [orbitalGraph_adj, (MulAction.injective g).ne_iff, horb]

/-- Every equivalence class of a `G`-invariant equivalence relation on `α` is a `G`-block. -/
theorem isBlock_setOf_equiv_of_smul_invariant {G : Type*} [Group G] {α : Type*} [MulAction G α]
    {r : α → α → Prop} (hr : Equivalence r)
    (hinv : ∀ (g : G) (x y : α), r x y → r (g • x) (g • y)) (a : α) :
    MulAction.IsBlock G {x : α | r a x} := by
  rw [MulAction.isBlock_iff_smul_eq_of_mem]
  intro g x hax hagx
  have hga : r a (g • a) := hr.trans hagx (hinv g x a (hr.symm hax))
  ext z
  simp only [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_ofPred_eq]
  exact ⟨fun hz => hr.trans hga (by simpa [smul_inv_smul] using hinv g a (g⁻¹ • z) hz),
    fun hz => by simpa [inv_smul_smul] using hinv g⁻¹ (g • a) z (hr.trans (hr.symm hga) hz)⟩

/-- Every reachability class of a `G`-invariant simple graph is a `G`-block. -/
theorem isBlock_reachable_of_adj_invariant {G : Type*} [Group G] {α : Type*} [MulAction G α]
    (Γ : SimpleGraph α) (hinv : ∀ (g : G) (x y : α), Γ.Adj x y → Γ.Adj (g • x) (g • y))
    (a : α) :
    MulAction.IsBlock G {x : α | Γ.Reachable a x} :=
  isBlock_setOf_equiv_of_smul_invariant (Equivalence.of_isEquiv Γ.Reachable)
    (fun g _ _ hxy => hxy.map ⟨fun v => g • v, fun hadj => hinv g _ _ hadj⟩) a

/-- Orbital-graph characterization of preprimitivity (Higman's criterion; [DixonMortimer1996]):
a pretransitive action of `G` on `α` is preprimitive iff every orbital graph `orbitalGraph G a b`
with `a ≠ b` is connected. -/
theorem isPreprimitive_iff_forall_orbitalGraph_connected (G : Type*) [Group G] {α : Type*}
    [MulAction G α] [MulAction.IsPretransitive G α] :
    MulAction.IsPreprimitive G α ↔ ∀ a b : α, a ≠ b → (orbitalGraph G a b).Connected := by
  refine ⟨fun hprim a b hab => ?_, fun hconn => ⟨fun {B} hB => ?_⟩⟩
  · have hblock := isBlock_reachable_of_adj_invariant (orbitalGraph G a b)
      (fun g _ _ h => (orbitalGraph_adj_smul G a b g).mpr h) a
    have hadj : (orbitalGraph G a b).Adj a b := ⟨hab, Or.inl ⟨1, one_smul G a, one_smul G b⟩⟩
    have huniv : {x : α | (orbitalGraph G a b).Reachable a x} = Set.univ :=
      hblock.subsingleton_or_eq_univ.resolve_left fun hsub =>
        hab (hsub SimpleGraph.Reachable.rfl hadj.reachable)
    have hreach : ∀ x : α, (orbitalGraph G a b).Reachable a x := fun x =>
      show x ∈ {y : α | (orbitalGraph G a b).Reachable a y} by rw [huniv]; trivial
    have : Nonempty α := ⟨a⟩
    exact ⟨fun x y => (hreach x).symm.trans (hreach y)⟩
  · rcases B.subsingleton_or_nontrivial with hsub | ⟨a, ha, b, hb, hab⟩
    · exact Or.inl hsub
    · refine Or.inr <| Set.eq_univ_iff_forall.mpr fun z => ?_
      have hr := (SimpleGraph.reachable_iff_reflTransGen a z).mp ((hconn a b hab).preconnected a z)
      induction hr with
      | refl => exact ha
      | tail _ hadj ih =>
        rcases hadj with ⟨_, ⟨g, rfl, rfl⟩ | ⟨g, rfl, rfl⟩⟩
        · exact (hB.smul_eq_of_mem ha ih) ▸ Set.smul_mem_smul_set hb
        · exact (hB.smul_eq_of_mem hb ih) ▸ Set.smul_mem_smul_set ha

end OrbitalGraph

/-! ### 4. Luks's Class `Γ_d` (Bounded Composition Factors) -/

section LuksGamma

/-- A group `G` belongs to Luks's class `Γ_d` ([Babai2017GraphIsomorphism]) if it admits a
composition series whose composition factors all embed into `Equiv.Perm (Fin d)`. -/
@[expose] def InLuksGamma (d : ℕ) (G : Type*) [Group G] : Prop :=
  ∃ S : SubnormalChain G, S.IsComposition ∧
    ∀ i : Fin S.series.length, ∃ φ : S.factor i →* Equiv.Perm (Fin d), Function.Injective φ

/-- By Jordan–Hölder uniqueness, every composition factor of any composition series of a group in
`InLuksGamma d G` embeds into `Equiv.Perm (Fin d)`. -/
theorem InLuksGamma.forall_factor {d : ℕ} {G : Type*} [Group G] (hG : InLuksGamma d G)
    (S : SubnormalChain G) (hS : S.IsComposition) (i : Fin S.series.length) :
    ∃ φ : S.factor i →* Equiv.Perm (Fin d), Function.Injective φ := by
  obtain ⟨T, hT, hTemb⟩ := hG
  obtain ⟨σ, hσ⟩ := jordan_holder_uniqueness S T hS hT
  obtain ⟨e⟩ := hσ i
  obtain ⟨φ, hφ⟩ := hTemb (σ i)
  exact ⟨φ.comp e.toMonoidHom, hφ.comp e.injective⟩

/-- For finite groups, `InLuksGamma d G` holds iff every composition factor of every composition
series embeds into `Equiv.Perm (Fin d)`. -/
theorem inLuksGamma_iff_forall_composition (d : ℕ) (G : Type*) [Group G] [Finite G] :
    InLuksGamma d G ↔
      ∀ S : SubnormalChain G, S.IsComposition →
        ∀ i : Fin S.series.length,
          ∃ φ : S.factor i →* Equiv.Perm (Fin d), Function.Injective φ :=
  ⟨fun hG S hS i => hG.forall_factor S hS i, fun hall =>
    let ⟨S, hS⟩ := exists_composition_subnormalChain G
    ⟨S, hS, hall S hS⟩⟩

/-- Every group in `InLuksGamma d G` is finite. -/
theorem InLuksGamma.finite {d : ℕ} {G : Type*} [Group G] (hG : InLuksGamma d G) : Finite G := by
  obtain ⟨S, _, hSemb⟩ := hG
  refine (Nat.card_pos_iff.mp ?_).2
  rw [← subnormalChain_card_prod S]
  exact Finset.prod_pos fun i _ =>
    let ⟨φ, hφ⟩ := hSemb i
    have : Finite (S.factor i) := Finite.of_injective φ hφ
    Nat.card_pos

/-- Every subsingleton (trivial) group belongs to `InLuksGamma d G` for every `d : ℕ`
(including `d = 0`). -/
theorem inLuksGamma_of_subsingleton (d : ℕ) {G : Type*} [Group G] [Subsingleton G] :
    InLuksGamma d G :=
  ⟨⟨RelSeries.singleton (subnormalRel G) ⊥, rfl, Subsingleton.elim ⊥ ⊤⟩,
    fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

/-- Monotonicity of `InLuksGamma` in the degree parameter `d`. -/
theorem InLuksGamma.mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {G : Type*} [Group G]
    (hG : InLuksGamma d₁ G) : InLuksGamma d₂ G := by
  let e : Fin d₁ ≃ {i : Fin d₂ // i.val < d₁} :=
    ⟨fun i => ⟨Fin.castLE hd i, i.isLt⟩, fun i => ⟨i.val.val, i.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  let emb : Equiv.Perm (Fin d₁) →* Equiv.Perm (Fin d₂) :=
    Equiv.Perm.ofSubtype.comp e.permCongrHom.toMonoidHom
  obtain ⟨S, hS, hSemb⟩ := hG
  exact ⟨S, hS, fun i => let ⟨φ, hφ⟩ := hSemb i
    ⟨emb.comp φ, (Equiv.Perm.ofSubtype_injective.comp e.permCongrHom.injective).comp hφ⟩⟩

private theorem InLuksGamma.embed_of_isCompFactor {d : ℕ} {S G : Type*} [Group S] [Group G]
    (hG : InLuksGamma d G) (hS : IsCompFactor S G) :
    ∃ φ : S →* Equiv.Perm (Fin d), Function.Injective φ :=
  let ⟨T, j, hT, ⟨e⟩⟩ := hS
  let ⟨φ, hφ⟩ := hG.forall_factor T hT j
  ⟨φ.comp e.toMonoidHom, hφ.comp e.injective⟩

/-- Transfer of `InLuksGamma` along a group isomorphism `G ≃* H`. -/
theorem InLuksGamma.of_mulEquiv {d : ℕ} {G H : Type*} [Group G] [Group H]
    (hG : InLuksGamma d G) (e : G ≃* H) : InLuksGamma d H := by
  have : Finite G := hG.finite
  have : Finite H := Finite.of_equiv G e.toEquiv
  obtain ⟨S, hS⟩ := exists_composition_subnormalChain H
  exact ⟨S, hS, fun i =>
    hG.embed_of_isCompFactor ((isCompFactor_of_mulEquiv e).mpr ⟨S, i, hS, ⟨MulEquiv.refl _⟩⟩)⟩

/-- Extension closure of Luks's class `Γ_d`: if `N ⊴ G`, `N ∈ Γ_d`, and `G ⧸ N ∈ Γ_d`, then
`G ∈ Γ_d`. -/
theorem inLuksGamma_of_normal_quotient {d : ℕ} {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (hN : InLuksGamma d N) (hQ : InLuksGamma d (G ⧸ N)) : InLuksGamma d G := by
  have : Finite N := hN.finite
  have : Finite (G ⧸ N) := hQ.finite
  have : Finite G := (Nat.card_pos_iff.mp <|
    (Subgroup.card_eq_card_quotient_mul_card_subgroup N).symm ▸
      Nat.mul_pos Nat.card_pos Nat.card_pos).2
  obtain ⟨S, hS⟩ := exists_composition_subnormalChain G
  exact ⟨S, hS, fun i =>
    ((isCompFactor_of_normal_or_quotient N).mp ⟨S, i, hS, ⟨MulEquiv.refl _⟩⟩).elim
      hN.embed_of_isCompFactor hQ.embed_of_isCompFactor⟩

/-- Quotient closure of Luks's class `Γ_d`: if `G ∈ Γ_d` and `N ⊴ G`, then `G ⧸ N ∈ Γ_d`. -/
theorem inLuksGamma_quotient {d : ℕ} {G : Type*} [Group G] (hG : InLuksGamma d G)
    (N : Subgroup G) [N.Normal] : InLuksGamma d (G ⧸ N) := by
  have : Finite G := hG.finite
  obtain ⟨SQ, hSQ⟩ := exists_composition_subnormalChain (G ⧸ N)
  exact ⟨SQ, hSQ, fun j => hG.embed_of_isCompFactor
    ((isCompFactor_of_normal_or_quotient N).mpr (Or.inr ⟨SQ, j, hSQ, ⟨MulEquiv.refl _⟩⟩))⟩

/-- Surjective homomorphic images of groups in `Γ_d` remain in `Γ_d`. -/
theorem InLuksGamma.of_surjective {d : ℕ} {G H : Type*} [Group G] [Group H]
    (hG : InLuksGamma d G) {f : G →* H} (hf : Function.Surjective f) : InLuksGamma d H :=
  (inLuksGamma_quotient hG f.ker).of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective f hf)

private theorem card_coe_set_lt_of_ne_univ {α : Type*} [Finite α] {B : Set α}
    (hB_top : B ≠ Set.univ) : Nat.card B < Nat.card α := by
  rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
  exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hB_top) Set.finite_univ

private def restrictPermHom {G : Type*} [Group G] {α : Type*} [MulAction G α]
    {S : Set α} (hS : ∀ g : G, g • S = S) : G →* Equiv.Perm S :=
  MulAction.toPermHom G ({
    carrier := S
    smul_mem' := fun g _ hx => hS g ▸ Set.smul_mem_smul_set hx
  } : SubMulAction G α)

private theorem inLuksGamma_of_invariant_set.{u, v} {d : ℕ} {α : Type v} [Finite α]
    {G : Type u} [Group G] [MulAction G α] [FaithfulSMul G α]
    {B : Set α} (hinv : ∀ g : G, g • B = B) (hB_ne : B.Nonempty) (hB_top : B ≠ Set.univ)
    (ih : ∀ (β : Type v) [Finite β], Nat.card β < Nat.card α →
      ∀ (H : Subgroup (Equiv.Perm β)), InLuksGamma d H) :
    InLuksGamma d G := by
  let φ : G →* Equiv.Perm B := restrictPermHom hinv
  have hQ : InLuksGamma d (G ⧸ φ.ker) :=
    (ih B (card_coe_set_lt_of_ne_univ hB_top) φ.range).of_mulEquiv
      (QuotientGroup.quotientKerEquivRange φ).symm
  let ψ : φ.ker →* Equiv.Perm (Bᶜ : Set α) := restrictPermHom (G := φ.ker) fun g => by
    change (g : G) • Bᶜ = Bᶜ
    rw [Set.smul_set_compl, hinv g.val]
  have hψ_inj : Function.Injective ψ := fun g₁ g₂ hEq => Subtype.ext <| eq_of_smul_eq_smul
    (α := α) fun x => by
      by_cases hx : x ∈ B
      · exact (congrArg Subtype.val (Equiv.Perm.congr_fun g₁.property ⟨x, hx⟩)).trans
          (congrArg Subtype.val (Equiv.Perm.congr_fun g₂.property ⟨x, hx⟩)).symm
      · exact congrArg (fun f => (f ⟨x, hx⟩ : α)) hEq
  have hBc_top : (Bᶜ : Set α) ≠ Set.univ := fun h =>
    let ⟨b, hb⟩ := hB_ne; (h ▸ Set.mem_univ b) hb
  have hK : InLuksGamma d φ.ker :=
    (ih (Bᶜ : Set α) (card_coe_set_lt_of_ne_univ hBc_top) ψ.range).of_mulEquiv
      (MonoidHom.ofInjective hψ_inj).symm
  exact inLuksGamma_of_normal_quotient φ.ker hK hQ

private theorem inLuksGamma_of_isSimple_embedding {d : ℕ} {G α : Type*} [Group G]
    [IsSimpleGroup G] [Finite α] (hcard : Nat.card α ≤ d) (φ : G →* Equiv.Perm α)
    (hφ : Function.Injective φ) : InLuksGamma d G := by
  obtain ⟨S, hS_comp, _, hS_fac⟩ := exists_composition_subnormalChain_of_isSimpleGroup G
  let eα : α ≃ Fin (Nat.card α) := Finite.equivFinOfCardEq rfl
  let ψ : G →* Equiv.Perm (Fin (Nat.card α)) := eα.permCongrHom.toMonoidHom.comp φ
  have hG : InLuksGamma (Nat.card α) G := ⟨S, hS_comp, fun i => let ⟨e⟩ := hS_fac i
    ⟨ψ.comp e.toMonoidHom, (eα.permCongrHom.injective.comp hφ).comp e.injective⟩⟩
  exact hG.mono hcard

private theorem surjective_mk'_comp_stabilizer_of_isPretransitive {G : Type*} [Group G]
    {α : Type*} [MulAction G α] (N : Subgroup G) [hN_norm : N.Normal]
    [MulAction.IsPretransitive N α] (a : α) :
    Function.Surjective ((QuotientGroup.mk' N).comp (MulAction.stabilizer G a).subtype) := by
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
  obtain ⟨⟨k, hkN⟩, hk⟩ := MulAction.exists_smul_eq N a (g • a)
  have hmem : k⁻¹ * g ∈ MulAction.stabilizer G a := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, ← hk]
    exact inv_smul_smul k a
  refine ⟨⟨k⁻¹ * g, hmem⟩, ?_⟩
  change QuotientGroup.mk (k⁻¹ * g) = QuotientGroup.mk g
  rw [QuotientGroup.eq]
  simpa [mul_assoc] using hN_norm.conj_mem' k hkN g

private theorem surjective_mk'_comp_stabilizer_of_isQuasiPreprimitive {G : Type*} [Group G]
    {α : Type*} [MulAction G α] [MulAction.IsQuasiPreprimitive G α] [FaithfulSMul G α]
    (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) (a : α) :
    Function.Surjective ((QuotientGroup.mk' N).comp (MulAction.stabilizer G a).subtype) := by
  have hfix : MulAction.fixedPoints N α ≠ Set.univ := fun huniv => hN <| eq_bot_iff.mpr fun n hn =>
    Subgroup.mem_bot.mpr <| eq_of_smul_eq_smul (α := α) fun x => by
      simpa [one_smul] using (huniv ▸ Set.mem_univ x : x ∈ MulAction.fixedPoints N α) ⟨n, hn⟩
  have : MulAction.IsPretransitive N α :=
    MulAction.IsQuasiPreprimitive.isPretransitive_of_normal hfix
  exact surjective_mk'_comp_stabilizer_of_isPretransitive N a

private theorem inLuksGamma_of_isQuasiPreprimitive_perm.{v} {n : ℕ} {α : Type v} [Finite α]
    (hα : Nat.card α = n) (Q : Subgroup (Equiv.Perm α)) [MulAction.IsQuasiPreprimitive Q α]
    [Nontrivial Q]
    (ih_lt : ∀ (β : Type v) [Finite β], Nat.card β < Nat.card α →
      ∀ (H : Subgroup (Equiv.Perm β)), InLuksGamma n H)
    (ih_sub : ∀ (K : Subgroup (Equiv.Perm α)), Nat.card K < Nat.card Q → InLuksGamma n K) :
    InLuksGamma n Q := by
  by_cases hsimp : IsSimpleGroup Q
  · exact inLuksGamma_of_isSimple_embedding hα.le Q.subtype Subtype.coe_injective
  · have ⟨N, _, hN_bot, hN_top⟩ : ∃ N : Subgroup Q, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ :=
      by_contra fun hnone => hsimp ⟨fun N hN =>
        by_cases Or.inl fun h => Or.inr (by_contra fun ht => hnone ⟨N, hN, h, ht⟩)⟩
    have : Nontrivial (Q ⧸ N) := QuotientGroup.nontrivial_iff.mpr hN_top
    have eN := Subgroup.equivMapOfInjective N Q.subtype Subtype.coe_injective
    have hN_gamma := (ih_sub (N.map Q.subtype) <| (Nat.card_congr eN.toEquiv).symm ▸ by
      nlinarith [Subgroup.card_eq_card_quotient_mul_card_subgroup N,
        Finite.one_lt_card (α := Q ⧸ N), Nat.card_pos (α := N)]).of_mulEquiv eN.symm
    have : Nontrivial α := not_subsingleton_iff_nontrivial.mp fun _ =>
      not_subsingleton Q ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩
    obtain ⟨a, b, hab⟩ := exists_pair_ne α
    have hH_gamma := inLuksGamma_of_invariant_set (G := MulAction.stabilizer Q a) (B := {a})
      (fun h => (Set.smul_set_singleton (a := (h : Q)) (b := a)).trans (congrArg ({·}) h.property))
      (Set.singleton_nonempty a) (fun h => hab (Set.mem_singleton_iff.mp (h ▸ Set.mem_univ b)).symm)
      ih_lt
    exact inLuksGamma_of_normal_quotient N hN_gamma
      (hH_gamma.of_surjective (surjective_mk'_comp_stabilizer_of_isQuasiPreprimitive N hN_bot a))

/-- Every subgroup `Q ≤ Equiv.Perm α` on a finite type `α` belongs to Luks's class
`Γ_{Nat.card α}`. -/
theorem inLuksGamma_of_subgroup_perm.{v} {α : Type v} [Finite α] (Q : Subgroup (Equiv.Perm α)) :
    InLuksGamma (Nat.card α) Q := by
  refine Nat.strongRecOn (motive := fun n => ∀ (β : Type v) [Finite β], Nat.card β = n →
      ∀ m : ℕ, ∀ (P : Subgroup (Equiv.Perm β)), Nat.card P = m → InLuksGamma n P)
    (Nat.card α) (fun n ihn α _ hα m => Nat.strongRecOn
      (motive := fun m => ∀ P : Subgroup (Equiv.Perm α), Nat.card P = m → InLuksGamma n P)
      m fun m ihm Q hQ => ?_) α rfl (Nat.card Q) Q rfl
  have ih_lt : ∀ (β : Type v) [Finite β], Nat.card β < Nat.card α →
      ∀ (H : Subgroup (Equiv.Perm β)), InLuksGamma n H := fun β _ hβ H =>
    (ihn (Nat.card β) (hα ▸ hβ) β rfl (Nat.card H) H rfl).mono (by omega)
  by_cases hsub : Subsingleton Q
  · exact inLuksGamma_of_subsingleton n
  · have : Nontrivial Q := not_subsingleton_iff_nontrivial.mp hsub
    by_cases htrans : MulAction.IsPretransitive Q α
    · by_cases hprim : MulAction.IsPreprimitive Q α
      · have := hprim.isQuasiPreprimitive
        exact inLuksGamma_of_isQuasiPreprimitive_perm hα Q ih_lt fun K hK => ihm _ (hQ ▸ hK) K rfl
      · have ⟨B, hB, hB_nt, hB_top⟩ :
            ∃ B : Set α, MulAction.IsBlock Q B ∧ B.Nontrivial ∧ B ≠ Set.univ := by
          by_contra hnone
          push Not at hnone
          exact hprim ⟨fun {B} hB => B.subsingleton_or_nontrivial.imp id (hnone B hB)⟩
        have horb_lt : Nat.card (MulAction.orbit Q B) < Nat.card α := by
          rw [Nat.card_coe_set_eq]
          nlinarith [hB.ncard_block_mul_ncard_orbit_eq hB_nt.nonempty,
            (Set.one_lt_ncard (Set.toFinite B)).mpr hB_nt,
            (Set.ncard_pos (Set.toFinite _)).mpr ⟨B, MulAction.mem_orbit_self (M := Q) B⟩]
        let ψ := MulAction.toPermHom Q (MulAction.orbit Q B)
        exact inLuksGamma_of_normal_quotient ψ.ker
          (inLuksGamma_of_invariant_set (B := B)
            (fun g => congrArg Subtype.val
              (Equiv.Perm.congr_fun g.property ⟨B, MulAction.mem_orbit_self B⟩))
            hB_nt.nonempty hB_top ih_lt)
          ((ih_lt (MulAction.orbit Q B) horb_lt ψ.range).of_mulEquiv
            (QuotientGroup.quotientKerEquivRange ψ).symm)
    · have ⟨a⟩ : Nonempty α := not_isEmpty_iff.mp fun _ =>
        not_subsingleton Q ⟨fun _ _ => Subtype.ext (Equiv.ext fun x => isEmptyElim x)⟩
      refine inLuksGamma_of_invariant_set (B := MulAction.orbit Q a)
        (fun g => MulAction.smul_orbit g a) (MulAction.nonempty_orbit a)
        (fun huniv => htrans ⟨fun x y => ?_⟩) ih_lt
      obtain ⟨g₁, hg₁⟩ := MulAction.mem_orbit_iff.mp (huniv ▸ Set.mem_univ x)
      obtain ⟨g₂, hg₂⟩ := MulAction.mem_orbit_iff.mp (huniv ▸ Set.mem_univ y)
      exact ⟨g₂ * g₁⁻¹, by rw [mul_smul, ← hg₁, inv_smul_smul, hg₂]⟩

/-- Every group admitting an injective homomorphism into `Equiv.Perm α` with `Nat.card α ≤ d`
belongs to Luks's class `Γ_d`. -/
theorem inLuksGamma_of_embedding_perm {d : ℕ} {G α : Type*} [Group G] [Finite α]
    (hcard : Nat.card α ≤ d) (φ : G →* Equiv.Perm α) (hφ : Function.Injective φ) :
    InLuksGamma d G :=
  ((inLuksGamma_of_subgroup_perm φ.range).mono hcard).of_mulEquiv (MonoidHom.ofInjective hφ).symm

/-- The symmetric group `Equiv.Perm (Fin d)` belongs to Luks's class `Γ_d`. -/
theorem inLuksGamma_perm (d : ℕ) : InLuksGamma d (Equiv.Perm (Fin d)) :=
  inLuksGamma_of_embedding_perm (by simp) (MonoidHom.id _) Function.injective_id

/-- Every finite group of order at most `d` belongs to Luks's class `Γ_d`. -/
theorem inLuksGamma_of_card_le {d : ℕ} {G : Type*} [Group G] [Finite G] (hcard : Nat.card G ≤ d) :
    InLuksGamma d G :=
  inLuksGamma_of_embedding_perm hcard (MulAction.toPermHom G G) MulAction.toPerm_injective

/-- Subgroup closure of Luks's class `Γ_d`: if `G ∈ Γ_d` and `H ≤ G`, then `H ∈ Γ_d`. -/
theorem inLuksGamma_subgroup {d : ℕ} {G : Type*} [Group G] (hG : InLuksGamma d G)
    (H : Subgroup G) : InLuksGamma d H := by
  obtain ⟨S, _, hSemb⟩ := hG
  have hprefix : ∀ k : ℕ, (hk : k ≤ S.series.length) →
      InLuksGamma d (S.series ⟨k, by omega⟩ ⊓ H : Subgroup G) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [show S.series ⟨0, by omega⟩ = ⊥ from S.head_eq_bot, bot_inf_eq]
      exact inLuksGamma_of_subsingleton d
    | succ k ih =>
      intro hk
      let i : Fin S.series.length := ⟨k, by omega⟩
      let A := S.series i.castSucc ⊓ H
      let B := S.series i.succ ⊓ H
      have : (A.subgroupOf B).Normal := Subgroup.inf_subgroupOf_inf_normal_of_left H
      let θ : B →* S.factor i :=
        (QuotientGroup.mk' ((S.series i.castSucc).subgroupOf (S.series i.succ))).comp
          (Subgroup.inclusion inf_le_left)
      have hker : θ.ker = A.subgroupOf B := by
        ext ⟨x, hxS, hxH⟩
        change QuotientGroup.mk ⟨x, hxS⟩ = (1 : S.factor i) ↔ x ∈ S.series i.castSucc ∧ x ∈ H
        rw [QuotientGroup.eq_one_iff]
        exact ⟨fun h => ⟨h, hxH⟩, fun h => h.1⟩
      obtain ⟨φ, hφ⟩ := hSemb i
      let eqv := QuotientGroup.quotientMulEquivOfEq hker.symm
      have hQ : InLuksGamma d (B ⧸ A.subgroupOf B) :=
        inLuksGamma_of_embedding_perm (by simp)
          (φ.comp ((QuotientGroup.kerLift θ).comp eqv.toMonoidHom))
          (hφ.comp ((QuotientGroup.kerLift_injective θ).comp eqv.injective))
      exact inLuksGamma_of_normal_quotient (A.subgroupOf B)
        ((ih (by omega)).of_mulEquiv
          (Subgroup.subgroupOfEquivOfLe (inf_le_inf_right H (S.series.step i).1)).symm) hQ
  have htop : S.series ⟨S.series.length, Nat.lt_succ_self _⟩ ⊓ H = H := by
    rw [show S.series ⟨S.series.length, Nat.lt_succ_self _⟩ = ⊤ from S.last_eq_top, top_inf_eq]
  exact htop ▸ hprefix S.series.length le_rfl

/-- Domains of injective homomorphisms into groups in `Γ_d` remain in `Γ_d`. -/
theorem InLuksGamma.of_injective {d : ℕ} {G H : Type*} [Group G] [Group H]
    (hG : InLuksGamma d G) {f : H →* G} (hf : Function.Injective f) : InLuksGamma d H :=
  (inLuksGamma_subgroup hG f.range).of_mulEquiv (MonoidHom.ofInjective hf).symm

end LuksGamma

/-! ### 5. Boundary Witnesses -/

section BoundaryWitnesses

private example : InLuksGamma 0 (Equiv.Perm PUnit) := inLuksGamma_of_subsingleton 0

private example : ¬ InLuksGamma 1 (Equiv.Perm (Fin 2)) := by
  rintro ⟨S, hS, hSemb⟩
  cases hlen : S.series.length with
  | zero =>
    have hsub : Subsingleton (Equiv.Perm (Fin 2)) := (S.length_eq_zero_iff_subsingleton hS).mp hlen
    exact absurd (hsub.elim (Equiv.swap (0 : Fin 2) 1) 1) (by decide)
  | succ k =>
    let i : Fin S.series.length := ⟨0, by omega⟩
    obtain ⟨φ, hφ⟩ := hSemb i
    have : Nontrivial (S.factor i) := (hS i).toNontrivial
    obtain ⟨x, y, hxy⟩ := exists_pair_ne (S.factor i)
    exact hxy (hφ (Subsingleton.elim (φ x) (φ y)))

private example :
    MulAction.IsPreprimitive (Equiv.Perm Empty) Empty ∧
      MulAction.IsPreprimitive (Equiv.Perm PUnit) PUnit :=
  ⟨(isPreprimitive_iff_forall_orbitalGraph_connected (Equiv.Perm Empty)).mpr fun a => a.elim,
   (isPreprimitive_iff_forall_orbitalGraph_connected (Equiv.Perm PUnit)).mpr
     fun _ _ hab => (hab rfl).elim⟩

end BoundaryWitnesses

end Cslib.GroupTheory.Perm
