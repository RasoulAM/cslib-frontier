/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.IdemAlg
public import CslibFrontier.Logics.Polymorphism.Absorption.Binary
public import CslibFrontier.Logics.Polymorphism.Cyclic.Basic
public import CslibFrontier.Logics.Polymorphism.FourTypes.Basic
public import CslibFrontier.Logics.Polymorphism.Critical
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Foundations.Data.ZMod.SubgroupEquations
import CslibFrontier.Foundations.Order.Irreducible
import CslibFrontier.Logics.Polymorphism.FourTypes
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Congruence Bridges, Critical-Relation Covers, and Prime-Linear Rigidity

This module develops meet-irreducible coordinate congruences, unique congruence covers,
congruence bridges, bridge composition across simple binary-absorption-free and central-free
Taylor quotients, prime-linear bridge and critical-relation hyperplane rigidity, and
incompatibility between polynomially complete and prime-linear quotients for idempotent algebras
`IdemAlg`.

Background universal-algebraic foundations (subalgebras, products, congruences, and subdirect
products) and linked-relation absorption follow [Barto and Kozik][BartoKozik2012] and
[Burris and Sankappanavar][BurrisSankappanavar1981]. This module is an independent formulation
motivated by congruence bridges, critical-relation covers, and prime-linear critical-relation
hyperplanes in Zhuk's finite-domain CSP dichotomy proof (which is not cited as a verified
bibliography entry here).

Scope: covers meet-irreducible coordinate congruences, unique congruence covers on finite
algebras, congruence bridges and critical-relation bridges, monolith-pair extraction, bridge
composition across finite simple binary-absorption-free central-free Taylor quotients, slope and
modulus rigidity of prime-linear congruence bridges, affine hyperplane representation of critical
relations with prime-linear coordinate quotients, and impossibility of bridges between
polynomially complete and prime-linear quotients. At the empty-index boundary (`IsEmpty ι`), a
critical relation is `R = ∅` and admits the inconsistent hyperplane representation with `b = 1`
(`∑ i : ι, c i * _ = 0 ≠ 1`). Polynomially-complete/prime-linear subdirect decomposition and full
CSP reduction soundness or tractability algorithms are outside the scope of this module.

## Main definitions

* `Cslib.Logic.Polymorphism.IdemAlg.IsMeetIrredCong`: meet-irreducibility of a proper congruence
  `σ` of `A` in the congruence lattice.
* `Cslib.Logic.Polymorphism.IdemAlg.IsCongBridge`: saturated, swap-invariant, diagonally total,
  nontrivial 4-ary subalgebra bridge relating a pair of congruences `(σ₁, σ₂)`.
* `Cslib.Logic.Polymorphism.IdemAlg.criticalBridge`: 4-ary bridge induced on two coordinates
  `i, j` of an indexed relation `R ⊆ ∀ k, α k` by tuples sharing all remaining coordinates.

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.IsCongBridge.symm`: reversing a congruence bridge via
  `SetRel.inv` yields a congruence bridge in the opposite direction.
* `Cslib.Logic.Polymorphism.IdemAlg.isCongBridge_of_surjHom`: graph congruence bridge induced by a
  surjective homomorphism `f : A → B` and a proper congruence `τ ≠ Set.univ` on `B`.
* `Cslib.Logic.Polymorphism.IdemAlg.sInter_strictCovers_subset_coordClose`: the intersection of
  all strict subalgebra extensions of a subalgebra `R` lies inside its coordinate closure under any
  congruence not contained in `conAt R i₀`.
* `Cslib.Logic.Polymorphism.IdemAlg.isMeetIrredCong_conAt_of_isCriticalRel_isRectangularAt`:
  every rectangular coordinate congruence `conAt R i` of a critical relation `R` is
  meet-irreducible.
* `Cslib.Logic.Polymorphism.IdemAlg.exists_unique_cover_of_isMeetIrredCong`: every
  meet-irreducible congruence on a finite idempotent algebra has a unique least strictly larger
  congruence.
* `Cslib.Logic.Polymorphism.IdemAlg.isCongBridge_criticalBridge`: for a critical relation `R`
  rectangular at distinct coordinates `i ≠ j`, `criticalBridge R i j` is a congruence bridge
  between `conAt R i` and `conAt R j`.
* `Cslib.Logic.Polymorphism.IdemAlg.exists_monolith_pair_criticalBridge`: for a critical relation
  `R` and distinct coordinates `i ≠ j`, `criticalBridge R i j` contains a pair strictly inside any
  given strict congruence extensions `σ₁star ⊃ conAt R i` and `σ₂star ⊃ conAt R j`.
* `Cslib.Logic.Polymorphism.IdemAlg.IsCongBridge.comp_of_simple_binAbs_centralFree`: relational
  composition of congruence bridges across a finite simple, binary-absorption-free, central-free,
  Taylor quotient is again a congruence bridge.
* `Cslib.Logic.Polymorphism.IdemAlg.primeLinear_eq_prime_and_slope_of_isCongBridge`: a congruence
  bridge between two prime-linear WNU quotients forces equal primes `p = q` and a constant
  nonzero slope `k : ZMod p` relating coordinate differences.
* `Cslib.Logic.Polymorphism.IdemAlg.isCriticalRel_primeLinear_quot_hyperplane`: a critical
  relation whose coordinate congruences all yield prime-linear `ZMod q` quotients is the exact
  solution set of a single affine equation `∑ i, c i * e i [t i] = b` with all `c i ≠ 0`.
* `Cslib.Logic.Polymorphism.IdemAlg.not_isCongBridge_pc_primeLinear`: no congruence bridge
  connects a polynomially complete quotient to a prime-linear WNU quotient.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*][BurrisSankappanavar1981]
-/

namespace Cslib.Logic.Polymorphism.IdemAlg

universe u v w

public section

/-! ### Meet-irreducible congruences and congruence bridges -/

/-- A congruence `σ` of `A` is meet-irreducible if `σ ≠ Set.univ` and every decomposition
`σ = θ₁ ∩ θ₂` into congruences of `A` satisfies `σ = θ₁` or `σ = θ₂`. -/
@[expose] def IsMeetIrredCong {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α)
    (σ : SetRel α α) : Prop :=
  A.IsCong σ ∧ σ ≠ Set.univ ∧
    ∀ θ₁ θ₂ : SetRel α α, A.IsCong θ₁ → A.IsCong θ₂ → σ = θ₁ ∩ θ₂ → σ = θ₁ ∨ σ = θ₂

/-- A congruence bridge from `(A, σ₁)` to `(B, σ₂)` is a subalgebra `δ ⊆ (α × α) × (β × β)`
that is saturated by `σ₁` and `σ₂`, preserves and reflects congruence membership, covers all
diagonal pairs on both sides, is invariant under simultaneously swapping both pairs, and contains
at least one pair whose left component lies outside `σ₁`. -/
structure IsCongBridge {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    (A : IdemAlg sig α) (B : IdemAlg sig β) (σ₁ : SetRel α α) (σ₂ : SetRel β β)
    (δ : SetRel (α × α) (β × β)) : Prop where
  /-- `δ` is a subalgebra of `(A × A) × (B × B)`. -/
  isSubalg : ((A.prod A).prod (B.prod B)).IsSubalg δ
  /-- `δ` is closed under replacing each component by a `σ₁`- or `σ₂`-equivalent element. -/
  saturated : ∀ a₁ a₂ a₁' a₂' b₁ b₂ b₁' b₂',
    ((a₁, a₂), (b₁, b₂)) ∈ δ →
    (a₁, a₁') ∈ σ₁ → (a₂, a₂') ∈ σ₁ → (b₁, b₁') ∈ σ₂ → (b₂, b₂') ∈ σ₂ →
    ((a₁', a₂'), (b₁', b₂')) ∈ δ
  /-- For every entry `((a₁, a₂), (b₁, b₂)) ∈ δ`, `(a₁, a₂) ∈ σ₁` iff `(b₁, b₂) ∈ σ₂`. -/
  mem_iff : ∀ a₁ a₂ b₁ b₂, ((a₁, a₂), (b₁, b₂)) ∈ δ → ((a₁, a₂) ∈ σ₁ ↔ (b₁, b₂) ∈ σ₂)
  /-- Every diagonal pair `(a, a)` is paired with some diagonal pair `(b, b)` in `δ`. -/
  diag_left : ∀ a : α, ∃ b : β, ((a, a), (b, b)) ∈ δ
  /-- Every diagonal pair `(b, b)` is paired with some diagonal pair `(a, a)` in `δ`. -/
  diag_right : ∀ b : β, ∃ a : α, ((a, a), (b, b)) ∈ δ
  /-- `δ` is symmetric under simultaneously swapping `(a₁, a₂)` and `(b₁, b₂)`. -/
  swap : ∀ a₁ a₂ b₁ b₂, ((a₁, a₂), (b₁, b₂)) ∈ δ → ((a₂, a₁), (b₂, b₁)) ∈ δ
  /-- `δ` contains at least one entry with `(a₁, a₂) ∉ σ₁`. -/
  nontrivial : ∃ a₁ a₂ b₁ b₂, ((a₁, a₂), (b₁, b₂)) ∈ δ ∧ (a₁, a₂) ∉ σ₁

/-- Reversing a congruence bridge `δ` via `SetRel.inv` yields a congruence bridge between
`(B, τ)` and `(A, σ)`. -/
theorem IsCongBridge.symm {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    {A : IdemAlg sig α} {B : IdemAlg sig β} {σ : SetRel α α} {τ : SetRel β β}
    {δ : SetRel (α × α) (β × β)} (hδ : IsCongBridge A B σ τ δ) : IsCongBridge B A τ σ δ.inv :=
  let ⟨a, a', b, b', hm, hn⟩ := hδ.nontrivial
  ⟨isSubalg_inv hδ.isSubalg,
    fun _ _ _ _ _ _ _ _ r i j k l => hδ.saturated _ _ _ _ _ _ _ _ r k l i j,
    fun _ _ _ _ r => (hδ.mem_iff _ _ _ _ r).symm, hδ.diag_right, hδ.diag_left,
    fun _ _ _ _ r => hδ.swap _ _ _ _ r,
    ⟨b, b', a, a', hm, fun hb => hn ((hδ.mem_iff _ _ _ _ hm).mpr hb)⟩⟩

/-- Graph congruence bridge induced by a surjective homomorphism `f : A → B` and a proper
congruence `τ ≠ Set.univ` on `B`. -/
theorem isCongBridge_of_surjHom {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    {A : IdemAlg sig α} {B : IdemAlg sig β} (f : α → β)
    (hf : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → α),
      f (A.op g x) = B.op g (f ∘ x))
    (hsurj : Function.Surjective f) {τ : SetRel β β} (hτ : B.IsCong τ) (hne : τ ≠ Set.univ) :
    IsCongBridge A B {p : α × α | (f p.1, f p.2) ∈ τ} τ
      {q : (α × α) × (β × β) |
        match q with | ((a₁, a₂), (b₁, b₂)) => (f a₁, b₁) ∈ τ ∧ (f a₂, b₂) ∈ τ} := by
  obtain ⟨⟨b₁, b₂⟩, hb⟩ := Set.nonempty_compl.mpr hne
  obtain ⟨a₁, rfl⟩ := hsurj b₁
  obtain ⟨a₂, rfl⟩ := hsurj b₂
  refine ⟨fun _ g x hx => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, fun _ _ _ _ h => ⟨h.2, h.1⟩,
    ⟨a₁, a₂, f a₁, f a₂, ⟨hτ.1.refl _, hτ.1.refl _⟩, hb⟩⟩
  · change (f (A.op g (fun i => (x i).1.1)), B.op g (fun i => (x i).2.1)) ∈ τ
    rw [hf]; exact hτ.2.op_mem g (fun i => (f (x i).1.1, (x i).2.1)) fun i => (hx i).1
  · change (f (A.op g (fun i => (x i).1.2)), B.op g (fun i => (x i).2.2)) ∈ τ
    rw [hf]; exact hτ.2.op_mem g (fun i => (f (x i).1.2, (x i).2.2)) fun i => (hx i).2
  · intro _ _ _ _ _ _ _ _ h ha₁ ha₂ hb₁ hb₂
    exact ⟨hτ.1.trans (hτ.1.symm ha₁) (hτ.1.trans h.1 hb₁),
      hτ.1.trans (hτ.1.symm ha₂) (hτ.1.trans h.2 hb₂)⟩
  · intro _ _ _ _ h
    exact ⟨fun ha => hτ.1.trans (hτ.1.symm h.1) (hτ.1.trans ha h.2),
      fun hb' => hτ.1.trans h.1 (hτ.1.trans hb' (hτ.1.symm h.2))⟩
  · intro a; exact ⟨f a, hτ.1.refl _, hτ.1.refl _⟩
  · intro b; obtain ⟨a, rfl⟩ := hsurj b; exact ⟨a, hτ.1.refl _, hτ.1.refl _⟩

/-- Along surjective homomorphisms `f₁ : A → C₁` and `f₂ : B → C₂` with kernels `σ₁` and `σ₂`,
a relation `δ` pulling back `δ'` is a `(σ₁, σ₂)`-congruence bridge iff `δ'` is an
equality-congruence bridge between `C₁` and `C₂`. -/
theorem IsCongBridge.iff_of_ker {sig : AlgSig.{w}} {α β γ₁ γ₂ : Type*}
    {A : IdemAlg sig α} {B : IdemAlg sig β}
    {C₁ : IdemAlg sig γ₁} {C₂ : IdemAlg sig γ₂}
    {σ₁ : SetRel α α} {σ₂ : SetRel β β}
    (f₁ : α → γ₁) (f₂ : β → γ₂)
    (hf₁_hom : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → α),
      f₁ (A.op g x) = C₁.op g (f₁ ∘ x))
    (hf₂_hom : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → β),
      f₂ (B.op g x) = C₂.op g (f₂ ∘ x))
    (hf₁_surj : Function.Surjective f₁) (hf₂_surj : Function.Surjective f₂)
    (hf₁_ker : ∀ a₁ a₂ : α, f₁ a₁ = f₁ a₂ ↔ (a₁, a₂) ∈ σ₁)
    (hf₂_ker : ∀ b₁ b₂ : β, f₂ b₁ = f₂ b₂ ↔ (b₁, b₂) ∈ σ₂)
    {δ : SetRel (α × α) (β × β)} {δ' : SetRel (γ₁ × γ₁) (γ₂ × γ₂)}
    (hiff : ∀ a₁ a₂ b₁ b₂, ((a₁, a₂), (b₁, b₂)) ∈ δ ↔ ((f₁ a₁, f₁ a₂), (f₂ b₁, f₂ b₂)) ∈ δ') :
    IsCongBridge A B σ₁ σ₂ δ ↔ IsCongBridge C₁ C₂ SetRel.id SetRel.id δ' := by
  let F := Prod.map (Prod.map f₁ f₁) (Prod.map f₂ f₂)
  have hF_surj := (hf₁_surj.prodMap hf₁_surj).prodMap (hf₂_surj.prodMap hf₂_surj)
  have hrep {P : γ₁ → γ₁ → γ₂ → γ₂ → Prop}
      (h : ∀ a₁ a₂ b₁ b₂, P (f₁ a₁) (f₁ a₂) (f₂ b₁) (f₂ b₂)) (c₁ c₂ d₁ d₂) : P c₁ c₂ d₁ d₂ := by
    obtain ⟨⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩, heq⟩ := hF_surj ((c₁, c₂), (d₁, d₂))
    cases heq
    exact h a₁ a₂ b₁ b₂
  have hF_hom : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → (α × α) × (β × β)),
      F (((A.prod A).prod (B.prod B)).op g x) =
        ((C₁.prod C₁).prod (C₂.prod C₂)).op g (F ∘ x) := fun _ _ =>
    Prod.ext (Prod.ext (hf₁_hom _ _) (hf₁_hom _ _)) (Prod.ext (hf₂_hom _ _) (hf₂_hom _ _))
  have hδ_eq : δ = F ⁻¹' δ' := Set.ext fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => hiff _ _ _ _
  have hδ'_eq : δ' = F '' δ := (hδ_eq ▸ hF_surj.image_preimage δ').symm
  refine ⟨fun hδ =>
      { isSubalg := hδ'_eq ▸ hδ.isSubalg.image F hF_hom
        saturated := fun _ _ _ _ _ _ _ _ h h1 h2 h3 h4 =>
          SetRel.mem_id.mp h1 ▸ SetRel.mem_id.mp h2 ▸
            SetRel.mem_id.mp h3 ▸ SetRel.mem_id.mp h4 ▸ h
        mem_iff := hrep fun a₁ a₂ b₁ b₂ h => SetRel.mem_id.trans <| (hf₁_ker a₁ a₂).trans <|
          (hδ.mem_iff a₁ a₂ b₁ b₂ ((hiff a₁ a₂ b₁ b₂).mpr h)).trans <|
            (hf₂_ker b₁ b₂).symm.trans SetRel.mem_id.symm
        diag_left := fun c => let ⟨a, ha⟩ := hf₁_surj c
          let ⟨b, hb⟩ := hδ.diag_left a
          ⟨f₂ b, ha ▸ (hiff a a b b).mp hb⟩
        diag_right := fun d => let ⟨b, hb⟩ := hf₂_surj d
          let ⟨a, ha⟩ := hδ.diag_right b
          ⟨f₁ a, hb ▸ (hiff a a b b).mp ha⟩
        swap := hrep fun a₁ a₂ b₁ b₂ h =>
          (hiff a₂ a₁ b₂ b₁).mp (hδ.swap a₁ a₂ b₁ b₂ ((hiff a₁ a₂ b₁ b₂).mpr h))
        nontrivial := let ⟨a₁, a₂, b₁, b₂, hmem, hnot⟩ := hδ.nontrivial
          ⟨f₁ a₁, f₁ a₂, f₂ b₁, f₂ b₂, (hiff _ _ _ _).mp hmem,
            fun heq => hnot ((hf₁_ker a₁ a₂).mp (SetRel.mem_id.mp heq))⟩ },
    fun hδ' =>
      { isSubalg := hδ_eq ▸ hδ'.isSubalg.preimage F hF_hom
        saturated := fun _ _ _ _ _ _ _ _ h h1 h2 h3 h4 => (hiff _ _ _ _).mpr <|
          (hf₁_ker _ _).mpr h1 ▸ (hf₁_ker _ _).mpr h2 ▸
            (hf₂_ker _ _).mpr h3 ▸ (hf₂_ker _ _).mpr h4 ▸ (hiff _ _ _ _).mp h
        mem_iff := fun a₁ a₂ b₁ b₂ h => (hf₁_ker a₁ a₂).symm.trans <| SetRel.mem_id.symm.trans <|
          (hδ'.mem_iff _ _ _ _ ((hiff a₁ a₂ b₁ b₂).mp h)).trans <|
            SetRel.mem_id.trans (hf₂_ker b₁ b₂)
        diag_left := fun a => let ⟨d, hd⟩ := hδ'.diag_left (f₁ a)
          let ⟨b, hb⟩ := hf₂_surj d
          ⟨b, (hiff a a b b).mpr (hb.symm ▸ hd)⟩
        diag_right := fun b => let ⟨c, hc⟩ := hδ'.diag_right (f₂ b)
          let ⟨a, ha⟩ := hf₁_surj c
          ⟨a, (hiff a a b b).mpr (ha.symm ▸ hc)⟩
        swap := fun a₁ a₂ b₁ b₂ h =>
          (hiff a₂ a₁ b₂ b₁).mpr (hδ'.swap _ _ _ _ ((hiff a₁ a₂ b₁ b₂).mp h))
        nontrivial := by
          obtain ⟨c₁, c₂, d₁, d₂, hmem, hnot⟩ := hδ'.nontrivial
          obtain ⟨⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩, heq⟩ := hF_surj ((c₁, c₂), (d₁, d₂))
          cases heq
          exact ⟨a₁, a₂, b₁, b₂, (hiff _ _ _ _).mpr hmem, fun h => hnot ((hf₁_ker _ _).mpr h)⟩ }⟩

/-- Pulling back `δ'` along the canonical quotient maps of two congruences `σ₁` and `σ₂` preserves
and reflects `IsCongBridge` relative to `SetRel.id`. -/
theorem IsCongBridge.iff_quot {sig : AlgSig.{w}} {α β : Type*}
    {A : IdemAlg sig α} {B : IdemAlg sig β}
    {σ₁ : SetRel α α} {σ₂ : SetRel β β}
    (hσ₁ : A.IsCong σ₁) (hσ₂ : B.IsCong σ₂)
    {δ : SetRel (α × α) (β × β)}
    {δ' : SetRel (Quotient hσ₁.setoid × Quotient hσ₁.setoid)
      (Quotient hσ₂.setoid × Quotient hσ₂.setoid)}
    (hiff : ∀ a₁ a₂ b₁ b₂, ((a₁, a₂), (b₁, b₂)) ∈ δ ↔
      ((Quotient.mk hσ₁.setoid a₁, Quotient.mk hσ₁.setoid a₂),
       (Quotient.mk hσ₂.setoid b₁, Quotient.mk hσ₂.setoid b₂)) ∈ δ') :
    IsCongBridge A B σ₁ σ₂ δ ↔ IsCongBridge hσ₁.quotAlg hσ₂.quotAlg SetRel.id SetRel.id δ' :=
  IsCongBridge.iff_of_ker (C₁ := hσ₁.quotAlg) (C₂ := hσ₂.quotAlg)
    (Quotient.mk hσ₁.setoid) (Quotient.mk hσ₂.setoid)
    (fun g x => (hσ₁.quotAlg_op_mk g x).symm) (fun g x => (hσ₂.quotAlg_op_mk g x).symm)
    Quotient.mk_surjective Quotient.mk_surjective
    (fun _ _ => Quotient.eq) (fun _ _ => Quotient.eq) hiff

/-- The 4-ary bridge induced on coordinates `i` and `j` of an indexed relation `R ⊆ ∀ k, α k`:
`((a₁, a₂), (b₁, b₂))` belongs to `criticalBridge R i j` when some tuple `t` extends to `R` with
`(i ↦ a₁, j ↦ b₁)` and with `(i ↦ a₂, j ↦ b₂)`. -/
@[expose] def criticalBridge {ι : Type u} [DecidableEq ι] {α : ι → Type v}
    (R : Set (∀ i, α i)) (i j : ι) : SetRel (α i × α i) (α j × α j) :=
  {p | match p with
    | ((a₁, a₂), (b₁, b₂)) => ∃ t : ∀ k, α k,
      Function.update (Function.update t i a₁) j b₁ ∈ R ∧
      Function.update (Function.update t i a₂) j b₂ ∈ R}

end

/-! ### Coordinate closure and finite meet-irreducible covers -/

/-- Coordinate-`i` closure of `R ⊆ ∀ k, α k` under a binary relation `θ` on `α i`, obtained by
specializing `relClose` to `θ` at `i` and `SetRel.id` elsewhere. -/
private def coordClose {ι : Type u} [DecidableEq ι] {α : ι → Type v}
    (R : Set (∀ i, α i)) (i : ι) (θ : SetRel (α i) (α i)) : Set (∀ i, α i) :=
  relClose R fun j => if h : j = i then h ▸ θ else SetRel.id

private theorem mem_coordClose {ι : Type u} [DecidableEq ι] {α : ι → Type v}
    {R : Set (∀ i, α i)} {i : ι} {θ : SetRel (α i) (α i)} {t : ∀ i, α i} :
    t ∈ coordClose R i θ ↔ ∃ a : α i, Function.update t i a ∈ R ∧ (a, t i) ∈ θ :=
  ⟨fun ⟨v, hvR, hv⟩ => by
      have hveq : v = Function.update t i (v i) := funext fun j => by
        rcases eq_or_ne j i with rfl | hji
        · exact (Function.update_self j _ _).symm
        · simpa only [hji, ↓reduceDIte, Function.update_of_ne hji, SetRel.mem_id] using hv j
      exact ⟨v i, hveq ▸ hvR, by simpa only [↓reduceDIte] using hv i⟩,
    fun ⟨a, haR, haθ⟩ => ⟨Function.update t i a, haR, fun j => by
      rcases eq_or_ne j i with rfl | hji
      · simpa only [↓reduceDIte, Function.update_self] using haθ
      · simp only [hji, ↓reduceDIte, Function.update_of_ne hji, SetRel.mem_id]⟩⟩

/-- Coordinate closure of a subalgebra `R` by a compatible binary relation `θ` is a subalgebra. -/
private theorem isSubalg_coordClose {sig : AlgSig.{w}} {ι : Type u} [DecidableEq ι]
    {α : ι → Type v} {A : ∀ i, IdemAlg sig (α i)} {R : Set (∀ i, α i)}
    (hR : (IdemAlg.pi A).IsSubalg R) {i : ι} {θ : SetRel (α i) (α i)}
    (hθ : ((A i).prod (A i)).IsSubalg θ) :
    (IdemAlg.pi A).IsSubalg (coordClose R i θ) :=
  isSubalg_relClose hR fun j => by
    rcases eq_or_ne j i with rfl | hji
    · simpa only [↓reduceDIte] using hθ
    · simpa only [hji, ↓reduceDIte] using (isCong_id (A j)).2

/-- Every reflexive coordinate relation makes `coordClose R i θ` contain `R`. -/
private theorem subset_coordClose {ι : Type u} [DecidableEq ι] {α : ι → Type v}
    {R : Set (∀ i, α i)} {i : ι} {θ : SetRel (α i) (α i)} (hrefl : ∀ a : α i, (a, a) ∈ θ) :
    R ⊆ coordClose R i θ :=
  subset_relClose fun j a => by
    rcases eq_or_ne j i with rfl | hji
    · simpa only [↓reduceDIte] using hrefl a
    · simp only [hji, ↓reduceDIte, SetRel.mem_id]

/-- For a reflexive symmetric relation `θ` on `α i`, coordinate closure `coordClose R i θ` leaves
`R` unchanged iff `θ ⊆ conAt R i`. -/
private theorem coordClose_eq_self_iff {ι : Type u} [DecidableEq ι] {α : ι → Type v}
    {R : Set (∀ i, α i)} {i : ι} {θ : SetRel (α i) (α i)}
    (hrefl : ∀ a : α i, (a, a) ∈ θ) (hsym : ∀ {a b : α i}, (a, b) ∈ θ → (b, a) ∈ θ) :
    coordClose R i θ = R ↔ θ ⊆ conAt R i := by
  constructor
  · intro h p hp t
    have hstep : ∀ {a b : α i}, (a, b) ∈ θ →
        Function.update t i a ∈ R → Function.update t i b ∈ R := fun {a _} hab hta => by
      rw [← h, mem_coordClose]
      exact ⟨a, by simpa only [Function.update_idem] using hta,
        by simpa only [Function.update_self] using hab⟩
    exact ⟨hstep hp, hstep (hsym hp)⟩
  · intro h
    refine Set.Subset.antisymm (fun t ht => ?_) (subset_coordClose hrefl)
    obtain ⟨a, haR, haθ⟩ := mem_coordClose.mp ht
    have ht := (h haθ t).mp haR
    rwa [Function.update_eq_self] at ht

/-- If `conAt R i = θ₁ ∩ θ₂` at a rectangular coordinate `i`, with `θ₁` and `θ₂` reflexive and
`θ₂` transitive, then `R` is the intersection of its coordinate closures under `θ₁` and `θ₂`. -/
private theorem coordClose_inter_eq_of_isRectangularAt {ι : Type u} [DecidableEq ι]
    {α : ι → Type v} {R : Set (∀ i, α i)} {i : ι} (hrect : IsRectangularAt R i)
    {θ₁ θ₂ : SetRel (α i) (α i)}
    (hrefl₁ : ∀ a : α i, (a, a) ∈ θ₁) (hrefl₂ : ∀ a : α i, (a, a) ∈ θ₂)
    (htrans₂ : ∀ {a b c : α i}, (a, b) ∈ θ₂ → (b, c) ∈ θ₂ → (a, c) ∈ θ₂)
    (heq : conAt R i = θ₁ ∩ θ₂) :
    R = coordClose R i θ₁ ∩ coordClose R i θ₂ := by
  refine Set.Subset.antisymm
    (Set.subset_inter (subset_coordClose hrefl₁) (subset_coordClose hrefl₂)) ?_
  rintro t ⟨ht₁, ht₂⟩
  obtain ⟨a₁, ha₁R, ha₁θ₁⟩ := mem_coordClose.mp ht₁
  obtain ⟨a₂, ha₂R, ha₂θ₂⟩ := mem_coordClose.mp ht₂
  have ha₁₂ : (a₁, a₂) ∈ conAt R i :=
    fun u => ⟨hrect t u a₁ a₂ ha₁R ha₂R, hrect t u a₂ a₁ ha₂R ha₁R⟩
  have ha₁t : (a₁, t i) ∈ conAt R i :=
    heq ▸ ⟨ha₁θ₁, htrans₂ (heq ▸ ha₁₂).2 ha₂θ₂⟩
  rw [← Function.update_eq_self i t]
  exact (ha₁t t).mp ha₁R

public section

/-- The intersection of all strict subalgebra extensions lies inside the coordinate closure at any
congruence not contained in the coordinate kernel. -/
theorem sInter_strictCovers_subset_coordClose {sig : AlgSig.{w}} {ι : Type u} [DecidableEq ι]
    {α : ι → Type v} (A : ∀ i, IdemAlg sig (α i)) {R : Set (∀ i, α i)}
    (hRsub : (IdemAlg.pi A).IsSubalg R) (i₀ : ι) {σstar : SetRel (α i₀) (α i₀)}
    (hσs : (A i₀).IsCong σstar) (hnot : ¬ σstar ⊆ conAt R i₀) :
    ⋂₀ {R' | (IdemAlg.pi A).IsSubalg R' ∧ R ⊂ R'} ⊆
      {t | ∃ a : α i₀, Function.update t i₀ a ∈ R ∧ (a, t i₀) ∈ σstar} := by
  have hne : R ≠ coordClose R i₀ σstar := fun h => hnot <|
    (coordClose_eq_self_iff hσs.1.refl (fun h' => hσs.1.symm h')).mp h.symm
  exact fun t ht => mem_coordClose.mp (ht (coordClose R i₀ σstar)
    ⟨isSubalg_coordClose hRsub hσs.2,
      Set.ssubset_iff_subset_ne.mpr ⟨subset_coordClose hσs.1.refl, hne⟩⟩)

/-- If `R` is a critical relation rectangular at coordinate `i`, then its coordinate congruence
`conAt R i` is meet-irreducible in the congruence lattice of `A i`. -/
theorem isMeetIrredCong_conAt_of_isCriticalRel_isRectangularAt {sig : AlgSig.{w}}
    {ι : Type u} [DecidableEq ι] {α : ι → Type v}
    (A : ∀ i, IdemAlg sig (α i)) {R : Set (∀ i, α i)}
    (hR : IsCriticalRel A R) {i : ι} (hrect : IsRectangularAt R i) :
    (A i).IsMeetIrredCong (conAt R i) := by
  refine ⟨(isCong_conAt_of_isRectangularAt A hR.2.1.1 (hR.1 i) hrect).1, hR.2.2 i,
    fun θ₁ θ₂ hθ₁ hθ₂ heq => ?_⟩
  have hsub : ∀ {θ : SetRel (α i) (α i)}, (A i).IsCong θ → R = coordClose R i θ →
      θ ⊆ conAt R i := fun hθ hReq =>
    (coordClose_eq_self_iff hθ.1.refl fun h => hθ.1.symm h).mp hReq.symm
  rcases hR.2.1.2.2 (coordClose R i θ₁) (coordClose R i θ₂)
      (isSubalg_coordClose hR.2.1.1 hθ₁.2)
      (isSubalg_coordClose hR.2.1.1 hθ₂.2)
      (coordClose_inter_eq_of_isRectangularAt hrect hθ₁.1.refl hθ₂.1.refl
        (fun h₁ h₂ => hθ₂.1.trans h₁ h₂) heq) with h1 | h2
  · exact Or.inl <| Set.Subset.antisymm (heq ▸ Set.inter_subset_left) (hsub hθ₁ h1)
  · exact Or.inr <| Set.Subset.antisymm (heq ▸ Set.inter_subset_right) (hsub hθ₂ h2)

/-- Every meet-irreducible congruence `σ` on a finite idempotent algebra `A` admits a unique least
strictly larger congruence `σstar` (its unique upper cover). -/
theorem exists_unique_cover_of_isMeetIrredCong {sig : AlgSig.{w}}
    {α : Type u} [Finite α] (A : IdemAlg sig α)
    {σ : SetRel α α} (hσ : A.IsMeetIrredCong σ) :
    ∃! σstar : SetRel α α, A.IsCong σstar ∧ σ ⊂ σstar ∧
      ∀ θ : SetRel α α, A.IsCong θ → σ ⊂ θ → σstar ⊆ θ := by
  let _ : SemilatticeInf {θ : SetRel α α // A.IsCong θ} :=
    Subtype.semilatticeInf fun _ _ h1 h2 => h1.inter h2
  have hσ_irr : InfIrred (⟨σ, hσ.1⟩ : {θ : SetRel α α // A.IsCong θ}) :=
    ⟨fun hmax => hσ.2.1 (Set.Subset.antisymm (Set.subset_univ _)
      (hmax (b := ⟨Set.univ, isCong_univ A⟩) (Set.subset_univ _))),
      fun θ₁ θ₂ heq => (hσ.2.2 θ₁.val θ₂.val θ₁.property θ₂.property
        (congrArg Subtype.val heq).symm).imp
        (fun h => Subtype.ext h.symm) (fun h => Subtype.ext h.symm)⟩
  obtain ⟨σstar, ⟨hσ_lt, hmin⟩, huniq⟩ := Cslib.ForMathlib.InfIrred.exists_unique_cover hσ_irr
  exact ⟨σstar.val, ⟨σstar.property, hσ_lt, fun θ hθ hlt => hmin ⟨θ, hθ⟩ hlt⟩,
    fun θ' ⟨hθ', hlt', hmin'⟩ =>
      congrArg Subtype.val (huniq ⟨θ', hθ'⟩ ⟨hlt', fun θ hlt => hmin' θ.val θ.property hlt⟩)⟩

end

/-! ### Critical-relation bridges and monolith pairs -/

public section

/-- For a critical relation `R`, distinct coordinates `i ≠ j`, and any strict congruence extensions
`conAt R i ⊂ σ₁star` and `conAt R j ⊂ σ₂star`, `criticalBridge R i j` witnesses a pair in
`(σ₁star \ conAt R i) × (σ₂star \ conAt R j)`. -/
theorem exists_monolith_pair_criticalBridge {sig : AlgSig.{w}}
    {ι : Type u} [DecidableEq ι] {α : ι → Type v}
    (A : ∀ i, IdemAlg sig (α i)) {R : Set (∀ i, α i)}
    (hR : IsCriticalRel A R) {i j : ι} (hij : i ≠ j)
    {σ₁star : SetRel (α i) (α i)} {σ₂star : SetRel (α j) (α j)}
    (h1c : (A i).IsCong σ₁star) (h1s : conAt R i ⊂ σ₁star)
    (h2c : (A j).IsCong σ₂star) (h2s : conAt R j ⊂ σ₂star) :
    ∃ a₁ a₂ b₁ b₂, ((a₁, a₂), (b₁, b₂)) ∈ criticalBridge R i j ∧
      (a₁, a₂) ∈ σ₁star ∧ (a₁, a₂) ∉ conAt R i ∧
      (b₁, b₂) ∈ σ₂star ∧ (b₁, b₂) ∉ conAt R j := by
  let S := coordClose R i σ₁star
  let T := coordClose R j σ₂star
  have hSsub : R ⊆ S := subset_coordClose h1c.1.refl
  have hTsub : R ⊆ T := subset_coordClose h2c.1.refl
  have hSne : R ≠ S := fun h => h1s.2 <|
    (coordClose_eq_self_iff h1c.1.refl (fun h' => h1c.1.symm h')).mp h.symm
  have hTne : R ≠ T := fun h => h2s.2 <|
    (coordClose_eq_self_iff h2c.1.refl (fun h' => h2c.1.symm h')).mp h.symm
  have hne : R ≠ S ∩ T := fun h =>
    (hR.2.1.2.2 S T (isSubalg_coordClose hR.2.1.1 h1c.2)
      (isSubalg_coordClose hR.2.1.1 h2c.2) h).elim hSne hTne
  obtain ⟨t, ⟨htS, htT⟩, htR⟩ :=
    Set.nonempty_of_ssubset
      (Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_inter hSsub hTsub, hne⟩)
  obtain ⟨a₁, ha₁R, ha₁σ⟩ := mem_coordClose.mp htS
  obtain ⟨b₂, hb₂R, hb₂σ⟩ := mem_coordClose.mp htT
  refine ⟨a₁, t i, t j, b₂, ⟨t, ?_, ?_⟩, ha₁σ, ?_, h2c.1.symm hb₂σ, ?_⟩
  · rw [← Function.update_of_ne hij.symm a₁ t, Function.update_eq_self]
    exact ha₁R
  · rw [Function.update_eq_self]
    exact hb₂R
  · intro hcon
    apply htR
    have ht := (hcon t).mp ha₁R
    rwa [Function.update_eq_self] at ht
  · intro hcon
    apply htR
    have ht := (hcon t).mpr hb₂R
    rwa [Function.update_eq_self] at ht

/-- For a critical relation `R` rectangular at distinct coordinates `i ≠ j`, `criticalBridge R i j`
is a congruence bridge from `(A i, conAt R i)` to `(A j, conAt R j)`. -/
theorem isCongBridge_criticalBridge {sig : AlgSig.{w}}
    {ι : Type u} [DecidableEq ι] {α : ι → Type v}
    (A : ∀ i, IdemAlg sig (α i)) {R : Set (∀ i, α i)}
    (hR : IsCriticalRel A R) {i j : ι} (hij : i ≠ j)
    (hi : IsRectangularAt R i) (hj : IsRectangularAt R j) :
    IsCongBridge (A i) (A j) (conAt R i) (conAt R j) (criticalBridge R i j) := by
  have hstep_i {t : ∀ k, α k} {a a' : α i} {b : α j}
      (ht : Function.update (Function.update t i a) j b ∈ R) (ha : (a, a') ∈ conAt R i) :
      Function.update (Function.update t i a') j b ∈ R := by
    rw [Function.update_comm hij]
    exact (ha _).mp (Function.update_comm hij a b t ▸ ht)
  have hdiag {t : ∀ k, α k} (htR : t ∈ R) :
      Function.update (Function.update t i (t i)) j (t j) ∈ R := by
    simpa only [Function.update_eq_self] using htR
  refine
    { isSubalg := fun _ f _ hx => by
        choose t ht1 ht2 using hx
        refine ⟨(IdemAlg.pi A).op f t, ?_, ?_⟩
        · rw [update_pi_op, update_pi_op]
          exact hR.2.1.1.op_mem f _ ht1
        · rw [update_pi_op, update_pi_op]
          exact hR.2.1.1.op_mem f _ ht2
      saturated := fun _ _ _ _ _ _ _ _ ⟨t, ht1, ht2⟩ ha₁ ha₂ hb₁ hb₂ =>
        ⟨t, (hb₁ _).mp (hstep_i ht1 ha₁), (hb₂ _).mp (hstep_i ht2 ha₂)⟩
      mem_iff := fun a₁ a₂ b₁ b₂ ⟨t, ht1, ht2⟩ =>
        ⟨fun ha => ((isCong_conAt_of_isRectangularAt A hR.2.1.1 (hR.1 j) hj).2 b₁ b₂).mpr
            ⟨_, hstep_i ht1 ha, ht2⟩,
          fun hb => ((isCong_conAt_of_isRectangularAt A hR.2.1.1 (hR.1 i) hi).2 a₁ a₂).mpr
            ⟨_, Function.update_comm hij a₁ b₂ t ▸ (hb _).mp ht1,
              Function.update_comm hij a₂ b₂ t ▸ ht2⟩⟩
      diag_left := fun a =>
        let ⟨t, htR, hta⟩ := hR.1 i a
        ⟨t j, t, hta ▸ hdiag htR, hta ▸ hdiag htR⟩
      diag_right := fun b =>
        let ⟨t, htR, htb⟩ := hR.1 j b
        ⟨t i, t, htb ▸ hdiag htR, htb ▸ hdiag htR⟩
      swap := fun _ _ _ _ ⟨t, ht1, ht2⟩ => ⟨t, ht2, ht1⟩
      nontrivial := by
        obtain ⟨a₁, a₂, b₁, b₂, hmem, _, hnot, _, _⟩ :=
          exists_monolith_pair_criticalBridge A hR hij
            (isCong_univ (A i)) (Set.ssubset_univ_iff.mpr (hR.2.2 i))
            (isCong_univ (A j)) (Set.ssubset_univ_iff.mpr (hR.2.2 j))
        exact ⟨a₁, a₂, b₁, b₂, hmem, hnot⟩ }

end

/-! ### Bridge composition -/

/-- A congruence bridge whose left quotient `B / σ₂` is finite, simple, binary-absorption-free,
central-free, and Taylor projects surjectively onto `β × β`. -/
private theorem leftProj_eq_univ_of_simple_baf_cf {sig : AlgSig}
    {β γ : Type*} [Finite β]
    {B : IdemAlg sig β} {C : IdemAlg sig γ}
    {σ₂ : SetRel β β} {σ₃ : SetRel γ γ}
    (hσ₂ : B.IsCong σ₂)
    (hsimp : hσ₂.quotAlg.IsSimple)
    (hBAF : hσ₂.quotAlg.IsBinAbsFree)
    (hCF : hσ₂.quotAlg.IsCentralFree)
    (ht : hσ₂.quotAlg.HasTaylorTerm)
    {δ : SetRel (β × β) (γ × γ)} (hδ : IsCongBridge B C σ₂ σ₃ δ) (b₁ b₂ : β) :
    ∃ c₁ c₂ : γ, ((b₁, b₂), (c₁, c₂)) ∈ δ := by
  let mk : β → Quotient hσ₂.setoid := Quotient.mk hσ₂.setoid
  let Q : SetRel (Quotient hσ₂.setoid) (Quotient hσ₂.setoid) :=
    {p | ∃ a₁ a₂ c₁ c₂, mk a₁ = p.1 ∧ mk a₂ = p.2 ∧ ((a₁, a₂), (c₁, c₂)) ∈ δ}
  have hQsub : (hσ₂.quotAlg.prod hσ₂.quotAlg).IsSubalg Q := fun _ f _ hx => by
    choose a₁ a₂ c₁ c₂ ha₁ ha₂ hmem using hx
    exact ⟨B.op f a₁, B.op f a₂, C.op f c₁, C.op f c₂,
      (hσ₂.quotAlg_op_mk f a₁).symm.trans (congrArg (hσ₂.quotAlg.op f) (funext ha₁)),
      (hσ₂.quotAlg_op_mk f a₂).symm.trans (congrArg (hσ₂.quotAlg.op f) (funext ha₂)),
      hδ.isSubalg.op_mem f (fun i => ((a₁ i, a₂ i), (c₁ i, c₂ i))) hmem⟩
  have hQrefl : ∀ q, (q, q) ∈ Q := fun q => Quotient.inductionOn q fun b =>
    let ⟨c, hc⟩ := hδ.diag_left b
    ⟨b, b, c, c, rfl, rfl, hc⟩
  have hQsubd : IsSubdirect Q := ⟨fun q => ⟨q, hQrefl q⟩, fun q => ⟨q, hQrefl q⟩⟩
  have hQneId : linkedRel Q ≠ SetRel.id := fun hid =>
    let ⟨a₁, a₂, c₁, c₂, hmem, hnot⟩ := hδ.nontrivial
    hnot <| Quotient.exact <| show (mk a₁, mk a₂) ∈ (SetRel.id : SetRel _ _) from
      hid ▸ ⟨1, mk a₁, rfl, mk a₂, ⟨a₁, a₂, c₁, c₂, rfl, rfl, hmem⟩, hQrefl (mk a₂)⟩
  have hLC {R} (hR : (hσ₂.quotAlg.prod hσ₂.quotAlg).IsSubalg R) (hR1 : ∀ q, ∃ q', (q, q') ∈ R)
      (hne : {q | ∀ q', (q, q') ∈ R}.Nonempty) : {q | ∀ q', (q, q') ∈ R} = Set.univ :=
    by_contra fun hU => hCF _ hne hU (isCentralSubalg_leftCenter_of_isBinAbsFree ht hBAF hR hR1)
  have hQuniv : Q = Set.univ := subdirect_linked_eq_univ_of_leftCenter hLC hLC hQsub hQsubd <|
    isLinked_of_linkedRel_eq_univ hQsubd.1 <| (hsimp _
      ⟨⟨linkedRel_refl Q, linkedRel_symm, linkedRel_trans⟩, isSubalg_linkedRel hQsub hQsubd.1⟩
      ).resolve_left hQneId
  obtain ⟨a₁, a₂, c₁, c₂, ha₁, ha₂, hmem⟩ := hQuniv.symm ▸ Set.mem_univ (mk b₁, mk b₂)
  have hrefl₃ (c : γ) : (c, c) ∈ σ₃ :=
    let ⟨d, hd⟩ := hδ.diag_right c
    (hδ.mem_iff d d c c hd).mp (hσ₂.1.refl d)
  exact ⟨c₁, c₂, hδ.saturated _ _ _ _ _ _ _ _ hmem
    (Quotient.exact ha₁) (Quotient.exact ha₂) (hrefl₃ c₁) (hrefl₃ c₂)⟩

public section

/-- Relational composition `δ₁.comp δ₂` of two congruence bridges across a reflexive middle
relation `σ₂` is a congruence bridge whenever `δ₁.comp δ₂` contains a pair whose left component
lies outside `σ₁`. -/
theorem IsCongBridge.comp {sig : AlgSig.{w}} {α β γ : Type*}
    {A : IdemAlg sig α} {B : IdemAlg sig β} {C : IdemAlg sig γ}
    {σ₁ : SetRel α α} {σ₂ : SetRel β β} {σ₃ : SetRel γ γ}
    (hσ₂ : ∀ b : β, (b, b) ∈ σ₂)
    {δ₁ : SetRel (α × α) (β × β)} {δ₂ : SetRel (β × β) (γ × γ)}
    (hδ₁ : IsCongBridge A B σ₁ σ₂ δ₁) (hδ₂ : IsCongBridge B C σ₂ σ₃ δ₂)
    (hnontriv : ∃ a₁ a₂ c₁ c₂, ((a₁, a₂), (c₁, c₂)) ∈ δ₁.comp δ₂ ∧ (a₁, a₂) ∉ σ₁) :
    IsCongBridge A C σ₁ σ₃ (δ₁.comp δ₂) where
  isSubalg := isSubalg_comp hδ₁.isSubalg hδ₂.isSubalg
  saturated a₁ a₂ a₁' a₂' c₁ c₂ c₁' c₂' := fun ⟨⟨b₁, b₂⟩, h1, h2⟩ ha₁ ha₂ hc₁ hc₂ =>
    ⟨(b₁, b₂),
      hδ₁.saturated a₁ a₂ a₁' a₂' b₁ b₂ b₁ b₂ h1 ha₁ ha₂ (hσ₂ b₁) (hσ₂ b₂),
      hδ₂.saturated b₁ b₂ b₁ b₂ c₁ c₂ c₁' c₂' h2 (hσ₂ b₁) (hσ₂ b₂) hc₁ hc₂⟩
  mem_iff a₁ a₂ c₁ c₂ := fun ⟨⟨b₁, b₂⟩, h1, h2⟩ =>
    (hδ₁.mem_iff a₁ a₂ b₁ b₂ h1).trans (hδ₂.mem_iff b₁ b₂ c₁ c₂ h2)
  diag_left a :=
    let ⟨b, hb⟩ := hδ₁.diag_left a
    let ⟨c, hc⟩ := hδ₂.diag_left b
    ⟨c, ⟨(b, b), hb, hc⟩⟩
  diag_right c :=
    let ⟨b, hb⟩ := hδ₂.diag_right c
    let ⟨a, ha⟩ := hδ₁.diag_right b
    ⟨a, ⟨(b, b), ha, hb⟩⟩
  swap a₁ a₂ c₁ c₂ := fun ⟨⟨b₁, b₂⟩, h1, h2⟩ =>
    ⟨(b₂, b₁), hδ₁.swap a₁ a₂ b₁ b₂ h1, hδ₂.swap b₁ b₂ c₁ c₂ h2⟩
  nontrivial := hnontriv

/-- Relational composition `δ₁.comp δ₂` of two congruence bridges across a finite simple,
binary-absorption-free, central-free, Taylor quotient `B / σ₂` is a congruence bridge. -/
theorem IsCongBridge.comp_of_simple_binAbs_centralFree {sig : AlgSig}
    {α β γ : Type*} [Finite β]
    {A : IdemAlg sig α} {B : IdemAlg sig β} {C : IdemAlg sig γ}
    {σ₁ : SetRel α α} {σ₂ : SetRel β β} {σ₃ : SetRel γ γ}
    (hσ₂ : B.IsCong σ₂)
    (hsimp : hσ₂.quotAlg.IsSimple)
    (hBAF : hσ₂.quotAlg.IsBinAbsFree)
    (hCF : hσ₂.quotAlg.IsCentralFree)
    (ht : hσ₂.quotAlg.HasTaylorTerm)
    {δ₁ : SetRel (α × α) (β × β)} {δ₂ : SetRel (β × β) (γ × γ)}
    (hδ₁ : IsCongBridge A B σ₁ σ₂ δ₁) (hδ₂ : IsCongBridge B C σ₂ σ₃ δ₂) :
    IsCongBridge A C σ₁ σ₃ (δ₁.comp δ₂) :=
  let ⟨a₁, a₂, b₁, b₂, h1, hnot⟩ := hδ₁.nontrivial
  let ⟨c₁, c₂, h2⟩ := leftProj_eq_univ_of_simple_baf_cf hσ₂ hsimp hBAF hCF ht hδ₂ b₁ b₂
  hδ₁.comp hσ₂.1.refl hδ₂ ⟨a₁, a₂, c₁, c₂, ⟨(b₁, b₂), h1, h2⟩, hnot⟩

end

/-! ### Prime-linear WNU arithmetic, subgroups, and bridge rigidity -/

/-- `m`-tuple `(x, z, y, …, y)` realizing the Mal'cev operation `x - y + z` in an idempotent
coordinatewise-sum algebra of arity `m ≥ 2`. -/
private def maltsevTuple {m : ℕ} (hm : 2 ≤ m) {γ : Type*} (x y z : γ) : Fin m → γ :=
  Function.update (Function.update (fun _ => y) ⟨0, by omega⟩ x) ⟨1, by omega⟩ z

private theorem maltsevTuple_mem {m : ℕ} (hm : 2 ≤ m) {γ : Type*} {S : Set γ} {x y z : γ}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (k : Fin m) : maltsevTuple hm x y z k ∈ S := by
  unfold maltsevTuple
  rcases eq_or_ne k ⟨1, by omega⟩ with rfl | h1
  · rwa [Function.update_self]
  · rw [Function.update_of_ne h1]
    rcases eq_or_ne k ⟨0, by omega⟩ with rfl | h0
    · rwa [Function.update_self]
    · rwa [Function.update_of_ne h0]

/-- Idempotency of a coordinatewise-sum `wnuSig m` algebra on `ZMod p` forces `(m : ZMod p) = 1`. -/
private theorem primeLinear_natCast_arity {m : ℕ} [NeZero m] {α : Type*}
    {A : IdemAlg (wnuSig m) α} {p : ℕ} (e : α ≃ ZMod p)
    (he : ∀ x : Fin m → α, e (A.op (wnuOp m) x) = ∑ k : Fin m, e (x k)) :
    (m : ZMod p) = 1 := by
  have h := he (fun _ => e.symm 1)
  rw [A.op_idem (wnuOp m) (e.symm 1), e.apply_symm_apply] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  exact h.symm

/-- Evaluating `wnuOp m` on `maltsevTuple hm x y z` in an idempotent coordinatewise-sum algebra
over `ZMod p` (`2 ≤ m`) yields the Mal'cev combination `e x - e y + e z`. -/
private theorem primeLinear_maltsev {m : ℕ} [NeZero m] (hm : 2 ≤ m) {α : Type*}
    {A : IdemAlg (wnuSig m) α} {p : ℕ} (e : α ≃ ZMod p)
    (he : ∀ x : Fin m → α, e (A.op (wnuOp m) x) = ∑ k : Fin m, e (x k))
    (x y z : α) :
    e (A.op (wnuOp m) (maltsevTuple hm x y z)) = e x - e y + e z := by
  have hm1 : (m : ZMod p) = 1 := primeLinear_natCast_arity e he
  have h10 : (⟨1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := by simp
  rw [he]
  simp only [maltsevTuple, Function.apply_update (fun _ => ⇑e)]
  rw [Finset.sum_update_of_mem (Finset.mem_univ _), Finset.sdiff_singleton_eq_erase,
    Finset.sum_erase_eq_sub (Finset.mem_univ _), Function.update_of_ne h10,
    Finset.sum_update_of_mem (Finset.mem_univ _), Finset.sdiff_singleton_eq_erase,
    Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hm1, one_mul]
  abel

/-- Evaluating `wnuOp m` on a mapped `maltsevTuple` in a prime-linear WNU quotient yields the
Mal'cev combination of the three mapped quotient classes. -/
private theorem primeLinear_maltsev_quot {m : ℕ} [NeZero m] (hm : 2 ≤ m) {α γ : Type*}
    {A : IdemAlg (wnuSig m) α} {σ : SetRel α α} (hσ : A.IsCong σ) {p : ℕ}
    (e : Quotient hσ.setoid ≃ ZMod p)
    (he : ∀ x : Fin m → Quotient hσ.setoid,
      e (hσ.quotAlg.op (wnuOp m) x) = ∑ k : Fin m, e (x k))
    (g : γ → α) (x y z : γ) :
    e (Quotient.mk hσ.setoid (A.op (wnuOp m) (fun k => g (maltsevTuple hm x y z k)))) =
      e (Quotient.mk hσ.setoid (g x)) - e (Quotient.mk hσ.setoid (g y)) +
        e (Quotient.mk hσ.setoid (g z)) := by
  have hcomp : (fun k => Quotient.mk hσ.setoid (g (maltsevTuple hm x y z k))) =
      maltsevTuple hm (Quotient.mk hσ.setoid (g x)) (Quotient.mk hσ.setoid (g y))
        (Quotient.mk hσ.setoid (g z)) :=
    funext fun k => by
      simp only [maltsevTuple, Function.apply_update (fun _ u => Quotient.mk hσ.setoid (g u))]
  rw [← hσ.quotAlg_op_mk, hcomp, primeLinear_maltsev hm e he]

/-- The difference image of a congruence bridge between two prime-linear WNU quotients forms an
additive subgroup of `ZMod p × ZMod q` whose coordinates vanish simultaneously and which contains
an element with nonzero first coordinate. -/
private theorem primeLinear_bridge_diff_subgroup
    {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {α β : Type*}
    {A : IdemAlg (wnuSig m) α} {B : IdemAlg (wnuSig m) β}
    {σ₁ : SetRel α α} {σ₂ : SetRel β β}
    (hσ₁ : A.IsCong σ₁) (hσ₂ : B.IsCong σ₂)
    {p q : ℕ}
    (e₁ : Quotient hσ₁.setoid ≃ ZMod p) (e₂ : Quotient hσ₂.setoid ≃ ZMod q)
    (he₁ : ∀ x : Fin m → Quotient hσ₁.setoid,
      e₁ (hσ₁.quotAlg.op (wnuOp m) x) = ∑ k : Fin m, e₁ (x k))
    (he₂ : ∀ x : Fin m → Quotient hσ₂.setoid,
      e₂ (hσ₂.quotAlg.op (wnuOp m) x) = ∑ k : Fin m, e₂ (x k))
    {δ : SetRel (α × α) (β × β)} (hδ : IsCongBridge A B σ₁ σ₂ δ) :
    ∃ L : AddSubgroup (ZMod p × ZMod q),
      (∀ d, d ∈ L ↔ ∃ a₁ a₂ b₁ b₂, ((a₁, a₂), (b₁, b₂)) ∈ δ ∧
        e₁ (Quotient.mk hσ₁.setoid a₁) - e₁ (Quotient.mk hσ₁.setoid a₂) = d.1 ∧
        e₂ (Quotient.mk hσ₂.setoid b₁) - e₂ (Quotient.mk hσ₂.setoid b₂) = d.2) ∧
      (∀ d ∈ L, d.1 = 0 ↔ d.2 = 0) ∧
      ∃ d ∈ L, d.1 ≠ 0 := by
  let L : AddSubgroup (ZMod p × ZMod q) :=
    { carrier := {d | ∃ a₁ a₂ b₁ b₂, ((a₁, a₂), (b₁, b₂)) ∈ δ ∧
        e₁ (Quotient.mk hσ₁.setoid a₁) - e₁ (Quotient.mk hσ₁.setoid a₂) = d.1 ∧
        e₂ (Quotient.mk hσ₂.setoid b₁) - e₂ (Quotient.mk hσ₂.setoid b₂) = d.2}
      zero_mem' :=
        let ⟨a₀, _⟩ := hδ.nontrivial
        let ⟨b₀, hb₀⟩ := hδ.diag_left a₀
        ⟨a₀, a₀, b₀, b₀, hb₀, sub_self _, sub_self _⟩
      add_mem' := by
        rintro _ _ ⟨a₁, a₂, b₁, b₂, hmem, h1, h2⟩ ⟨a₁', a₂', b₁', b₂', hmem', h1', h2'⟩
        obtain ⟨c, hc⟩ := hδ.diag_left a₁
        refine ⟨_, _, _, _, hδ.isSubalg.op_mem (wnuOp m) _ (maltsevTuple_mem hm hmem hc hmem'),
          ?_, ?_⟩
        · simp only [Function.comp_def,
            primeLinear_maltsev_quot hm hσ₁ e₁ he₁ (fun p : (α × α) × (β × β) => p.1.1),
            primeLinear_maltsev_quot hm hσ₁ e₁ he₁ (fun p : (α × α) × (β × β) => p.1.2),
            Prod.fst_add, ← h1, ← h1']
          abel
        · simp only [Function.comp_def,
            primeLinear_maltsev_quot hm hσ₂ e₂ he₂ (fun p : (α × α) × (β × β) => p.2.1),
            primeLinear_maltsev_quot hm hσ₂ e₂ he₂ (fun p : (α × α) × (β × β) => p.2.2),
            Prod.snd_add, ← h2, ← h2']
          abel
      neg_mem' := fun ⟨a₁, a₂, b₁, b₂, hmem, h1, h2⟩ =>
        ⟨a₂, a₁, b₂, b₁, hδ.swap _ _ _ _ hmem,
          by rw [Prod.fst_neg, ← h1, neg_sub], by rw [Prod.snd_neg, ← h2, neg_sub]⟩ }
  refine ⟨L, fun _ => Iff.rfl, fun _ ⟨a₁, a₂, b₁, b₂, hmem, h1, h2⟩ => by
      rw [← h1, ← h2, sub_eq_zero, sub_eq_zero, e₁.apply_eq_iff_eq, e₂.apply_eq_iff_eq,
        Quotient.eq, Quotient.eq]
      exact hδ.mem_iff a₁ a₂ b₁ b₂ hmem,
    let ⟨a₁, a₂, b₁, b₂, hmem, hnot⟩ := hδ.nontrivial
    ⟨(e₁ (Quotient.mk hσ₁.setoid a₁) - e₁ (Quotient.mk hσ₁.setoid a₂),
      e₂ (Quotient.mk hσ₂.setoid b₁) - e₂ (Quotient.mk hσ₂.setoid b₂)),
      ⟨a₁, a₂, b₁, b₂, hmem, rfl, rfl⟩,
      fun h => hnot (Quotient.exact (e₁.injective (sub_eq_zero.mp h)))⟩⟩

public section

/-- Any congruence bridge between prime-linear WNU quotients over `ZMod p` and `ZMod q` forces
`p = q` and a nonzero slope `k : ZMod p` scaling every left difference to the right difference. -/
theorem primeLinear_eq_prime_and_slope_of_isCongBridge
    {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {α β : Type*}
    {A : IdemAlg (wnuSig m) α} {B : IdemAlg (wnuSig m) β}
    {σ₁ : SetRel α α} {σ₂ : SetRel β β}
    (hσ₁ : A.IsCong σ₁) (hσ₂ : B.IsCong σ₂)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (e₁ : Quotient hσ₁.setoid ≃ ZMod p) (e₂ : Quotient hσ₂.setoid ≃ ZMod q)
    (he₁ : ∀ x : Fin m → Quotient hσ₁.setoid,
      e₁ (hσ₁.quotAlg.op (wnuOp m) x) = ∑ k : Fin m, e₁ (x k))
    (he₂ : ∀ x : Fin m → Quotient hσ₂.setoid,
      e₂ (hσ₂.quotAlg.op (wnuOp m) x) = ∑ k : Fin m, e₂ (x k))
    {δ : SetRel (α × α) (β × β)} (hδ : IsCongBridge A B σ₁ σ₂ δ) :
    p = q ∧ ∃ k : ZMod p, k ≠ 0 ∧
      ∀ a₁ a₂ b₁ b₂, ((a₁, a₂), (b₁, b₂)) ∈ δ →
        (e₂ (Quotient.mk hσ₂.setoid b₁) - e₂ (Quotient.mk hσ₂.setoid b₂)).val =
          (k * (e₁ (Quotient.mk hσ₁.setoid a₁) - e₁ (Quotient.mk hσ₁.setoid a₂))).val := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨L, hLmem, hLzero, d₀, hd₀, hd₀1⟩ :=
    primeLinear_bridge_diff_subgroup hm hσ₁ hσ₂ e₁ e₂ he₁ he₂ hδ
  have hd₀2 : d₀.2 ≠ 0 := fun h => hd₀1 ((hLzero d₀ hd₀).mpr h)
  have hpq : p = q := by
    have hp2 := (hLzero _ (nsmul_mem hd₀ p)).mp <| by
      rw [Prod.smul_fst, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [Prod.smul_snd, nsmul_eq_mul, mul_eq_zero] at hp2
    exact ((hp.eq_one_or_self_of_dvd q
      ((ZMod.natCast_eq_zero_iff p q).mp (hp2.resolve_right hd₀2))).resolve_left hq.ne_one).symm
  subst hpq
  refine ⟨rfl, d₀.2 / d₀.1, div_ne_zero hd₀2 hd₀1, fun a₁ a₂ b₁ b₂ hmem => ?_⟩
  let d : ZMod p × ZMod p :=
    (e₁ (Quotient.mk hσ₁.setoid a₁) - e₁ (Quotient.mk hσ₁.setoid a₂),
     e₂ (Quotient.mk hσ₂.setoid b₁) - e₂ (Quotient.mk hσ₂.setoid b₂))
  have hd : d ∈ L := (hLmem d).mpr ⟨a₁, a₂, b₁, b₂, hmem, rfl, rfl⟩
  have hz2 := (hLzero _ (sub_mem (nsmul_mem hd₀ d.1.val) (nsmul_mem hd d₀.1.val))).mp <| by
    rw [Prod.fst_sub, Prod.smul_fst, Prod.smul_fst, nsmul_eq_mul, nsmul_eq_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_comm d.1, sub_self]
  rw [Prod.snd_sub, Prod.smul_snd, Prod.smul_snd, nsmul_eq_mul, nsmul_eq_mul,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_eq_zero] at hz2
  exact congrArg ZMod.val <| by
    rw [div_mul_eq_mul_div, eq_div_iff hd₀1, mul_comm d.2 d₀.1, ← hz2, mul_comm]

end

/-! ### Prime-linear critical-relation hyperplanes -/

public section

/-- A critical relation `R` on a finite index set whose coordinate congruences `conAt R i` all
yield prime-linear `ZMod q` quotients is defined by a single affine equation
`∑ i, c i * e i [t i] = b` with every coefficient `c i` nonzero. -/
theorem isCriticalRel_primeLinear_quot_hyperplane
    {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*}
    (A : ∀ i, IdemAlg (wnuSig m) (α i))
    {R : Set (∀ i, α i)}
    (hR : IsCriticalRel A R) (hσ : ∀ i, (A i).IsCong (conAt R i))
    {q : ℕ} (hq : q.Prime)
    (e : ∀ i, Quotient (hσ i).setoid ≃ ZMod q)
    (he : ∀ (i : ι) (x : Fin m → Quotient (hσ i).setoid),
      e i ((hσ i).quotAlg.op (wnuOp m) x) = ∑ k : Fin m, e i (x k)) :
    ∃ (c : ι → ZMod q) (b : ZMod q),
      (∀ i, c i ≠ 0) ∧
      ∀ t : ∀ i, α i, t ∈ R ↔
        ∑ i : ι, c i * e i (Quotient.mk (hσ i).setoid (t i)) = b := by
  have : Fact q.Prime := ⟨hq⟩
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · refine ⟨isEmptyElim, 1, isEmptyElim, fun t => ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_ne_one, iff_false]
    exact fun htR => hR.2.1.2.1 (Set.eq_univ_of_forall fun u => Subsingleton.elim u t ▸ htR)
  let ePi : (∀ i, Quotient (hσ i).setoid) ≃ (ι → ZMod q) := Equiv.piCongrRight e
  let φ : (∀ i, α i) → (ι → ZMod q) := fun t i => e i (Quotient.mk (hσ i).setoid (t i))
  have hm1 : (m : ZMod q) = 1 := primeLinear_natCast_arity (e i₀) (he i₀)
  obtain ⟨t₀, ht₀R, _⟩ := hR.1 i₀ (@Quotient.out _ (hσ i₀).setoid ((e i₀).symm 0))
  let R' : Set (ι → ZMod q) := φ '' R
  have hmem_R' (t : ∀ i, α i) : t ∈ R ↔ φ t ∈ R' :=
    (mem_image_quotMk_conAt_iff hσ t).symm.trans <| ePi.injective.mem_set_image.symm.trans <|
      by rw [← Set.image_comp]; rfl
  have hmaltsev : ∀ {u v w : ι → ZMod q}, u ∈ R' → v ∈ R' → w ∈ R' → u - v + w ∈ R' := by
    rintro _ _ _ ⟨tu, htu, rfl⟩ ⟨tv, htv, rfl⟩ ⟨tw, htw, rfl⟩
    exact ⟨(IdemAlg.pi A).op (wnuOp m) (maltsevTuple hm tu tv tw),
      hR.2.1.1.op_mem (wnuOp m) _ (maltsevTuple_mem hm htu htv htw),
      funext fun i =>
        primeLinear_maltsev_quot hm (hσ i) (e i) (he i) (fun t : ∀ j, α j => t i) tu tv tw⟩
  let W : AddSubgroup (ι → ZMod q) :=
    { carrier := {d | d + φ t₀ ∈ R'}
      zero_mem' := by simpa only [Set.mem_ofPred_eq, zero_add] using ⟨t₀, ht₀R, rfl⟩
      add_mem' := fun {d₁ d₂} hd₁ hd₂ => by
        simpa only [Set.mem_ofPred_eq, show d₁ + φ t₀ - φ t₀ + (d₂ + φ t₀) = d₁ + d₂ + φ t₀ by
          abel] using hmaltsev hd₁ ⟨t₀, ht₀R, rfl⟩ hd₂
      neg_mem' := fun {d} hd => by
        simpa only [Set.mem_ofPred_eq, show φ t₀ - (d + φ t₀) + φ t₀ = -d + φ t₀ by abel] using
          hmaltsev ⟨t₀, ht₀R, rfl⟩ hd ⟨t₀, ht₀R, rfl⟩ }
  obtain ⟨s, hs⟩ := Cslib.ForMathlib.ZMod.addSubgroup_zmod_prime_eq_inter_dot_zero hq W
  let H (c : ι → ZMod q) : Set (∀ i, α i) :=
    {t | ∑ i : ι, c i * φ t i = ∑ i : ι, c i * φ t₀ i}
  obtain ⟨c, _, hRc⟩ := hR.2.1.exists_mem_finset_eq s H
    (fun c _ n ⟨hn⟩ x hx => by
      subst n
      dsimp only [H, Set.mem_ofPred_eq, φ] at hx ⊢
      simp only [pi_op, ← (hσ _).quotAlg_op_mk,
        show PLift.up rfl = wnuOp m from rfl, he, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [hx, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm1,
        one_mul])
    fun t => by
      have htR : t ∈ R ↔ φ t - φ t₀ ∈ W :=
        (hmem_R' t).trans (congrArg (· ∈ R') (sub_add_cancel (φ t) (φ t₀)).symm).to_iff
      simp only [htR, hs, H, Set.mem_ofPred_eq, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
        sub_eq_zero]
  have hRc_mem t : t ∈ R ↔ ∑ i : ι, c i * φ t i = ∑ i : ι, c i * φ t₀ i := Set.ext_iff.mp hRc t
  refine ⟨c, ∑ i : ι, c i * φ t₀ i, fun i hci => hR.2.2 i <| Set.eq_univ_of_forall fun ⟨_, _⟩ t =>
    ?_, hRc_mem⟩
  have hsum (u : α i) : ∑ j : ι, c j * φ (Function.update t i u) j = ∑ j : ι, c j * φ t j :=
    Finset.sum_congr rfl fun j _ => by
      rcases eq_or_ne j i with rfl | hji
      · simp only [hci, zero_mul]
      · simp only [φ, Function.update_of_ne hji]
  simp only [hRc_mem, hsum]

end

/-! ### Incompatibility of polynomially complete and prime-linear bridges -/

/-- In a coordinatewise-sum `wnuSig m` algebra mapped into `ZMod p`, term evaluation preserves
the 6-tuple difference-additivity relation
`e (x i) - e (y i) + (e (z i) - e (w i)) = e (u i) - e (v i)`. -/
private theorem primeLinear_eval_diff_add {m p : ℕ} [NeZero m] {β ι : Type*}
    {B : IdemAlg (wnuSig m) β} (e : β → ZMod p)
    (he : ∀ x : Fin m → β, e (B.op (wnuOp m) x) = ∑ k : Fin m, e (x k))
    (t : (wnuSig m).toLanguage.Term ι) (x y z w u v : ι → β)
    (h : ∀ i : ι, e (x i) - e (y i) + (e (z i) - e (w i)) = e (u i) - e (v i)) :
    e (B.eval t x) - e (B.eval t y) + (e (B.eval t z) - e (B.eval t w)) =
      e (B.eval t u) - e (B.eval t v) := by
  induction t with
  | var i => exact h i
  | @func l f ts ih =>
    have hl : l = m := f.down
    subst l
    have hf : f = wnuOp m := rfl
    simp only [FirstOrder.Language.Term.realize_func, funMap_toStructure, hf, he,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => ih k

public section

/-- No congruence bridge links a polynomially complete quotient to a prime-linear WNU quotient. -/
theorem not_isCongBridge_pc_primeLinear
    {m : ℕ} [NeZero m] {α β : Type*}
    {A : IdemAlg (wnuSig m) α} {B : IdemAlg (wnuSig m) β}
    {σ₁ : SetRel α α} {σ₂ : SetRel β β}
    (hσ₁ : A.IsCong σ₁) (hσ₂ : B.IsCong σ₂)
    (hPC : hσ₁.quotAlg.IsPolynomiallyComplete)
    (hlin : hσ₂.quotAlg.IsPrimeLinearWNU)
    {δ : SetRel (α × α) (β × β)} :
    ¬ IsCongBridge A B σ₁ σ₂ δ := by
  classical
  intro hδ
  obtain ⟨_, p, _, e, he⟩ := hlin
  obtain ⟨a₁, a₂, b₁, b₂, h12, hne⟩ := hδ.nontrivial
  obtain ⟨b₀, hb₀⟩ := hδ.diag_left a₁
  let mk₁ := Quotient.mk hσ₁.setoid
  let mk₂ := Quotient.mk hσ₂.setoid
  let out := @Quotient.out α hσ₁.setoid
  have hqne : mk₁ a₁ ≠ mk₁ a₂ := fun h => hne (Quotient.exact h)
  let f : (Fin 2 → Quotient hσ₁.setoid) → Quotient hσ₁.setoid :=
    fun x => if x 0 = mk₁ a₂ ∧ x 1 = mk₁ a₁ then mk₁ a₂ else mk₁ a₁
  obtain ⟨t, ht⟩ := hPC 2 f
  let mkA (a₀ a₁' : α) : Fin 2 ⊕ Quotient hσ₁.setoid → α := Sum.elim ![a₀, a₁'] out
  let mkB (b₀' b₁' : β) : Fin 2 ⊕ Quotient hσ₁.setoid → β :=
    Sum.elim ![b₀', b₁'] fun q => (hδ.diag_left (out q)).choose
  have hδ_pair {a₀ a₁' a₂' a₃' : α} {b₀' b₁' b₂' b₃' : β}
      (h0 : ((a₀, a₂'), (b₀', b₂')) ∈ δ) (h1 : ((a₁', a₃'), (b₁', b₃')) ∈ δ) :
      ((A.eval t (mkA a₀ a₁'), A.eval t (mkA a₂' a₃')),
       (B.eval t (mkB b₀' b₁'), B.eval t (mkB b₂' b₃'))) ∈ δ := by
    simpa only [eval_prod, Function.comp_def] using hδ.isSubalg.eval_mem t
      (x := fun s => ((mkA a₀ a₁' s, mkA a₂' a₃' s), (mkB b₀' b₁' s, mkB b₂' b₃' s))) fun s => by
        rcases s with i | q
        · fin_cases i <;> assumption
        · exact (hδ.diag_left (out q)).choose_spec
  have hmkA (a₀ a₁' : α) : mk₁ (A.eval t (mkA a₀ a₁')) = f ![mk₁ a₀, mk₁ a₁'] := by
    dsimp only [mk₁]
    rw [← hσ₁.quotAlg_eval_mk, ← ht ![Quotient.mk hσ₁.setoid a₀, Quotient.mk hσ₁.setoid a₁']]
    refine congrArg (hσ₁.quotAlg.eval t) (funext fun s => ?_)
    rcases s with i | q
    · fin_cases i <;> rfl
    · exact @Quotient.out_eq α hσ₁.setoid q
  have hB_eq {a₀ a₁' a₂' a₃' : α} {b₀' b₁' b₂' b₃' : β}
      (h0 : ((a₀, a₂'), (b₀', b₂')) ∈ δ) (h1 : ((a₁', a₃'), (b₁', b₃')) ∈ δ)
      (hL : ¬ (mk₁ a₀ = mk₁ a₂ ∧ mk₁ a₁' = mk₁ a₁))
      (hR : ¬ (mk₁ a₂' = mk₁ a₂ ∧ mk₁ a₃' = mk₁ a₁)) :
      mk₂ (B.eval t (mkB b₀' b₁')) = mk₂ (B.eval t (mkB b₂' b₃')) :=
    Quotient.sound <| (hδ.mem_iff _ _ _ _ (hδ_pair h0 h1)).mp <| Quotient.exact <|
      show mk₁ (A.eval t (mkA a₀ a₁')) = mk₁ (A.eval t (mkA a₂' a₃')) by
        simp only [hmkA, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          ite_eq_right hL, ite_eq_right hR]
  have hswap := hδ.swap a₁ a₂ b₁ b₂ h12
  have hzwB := hB_eq hswap hswap (fun h => hqne h.2.symm) (fun h => hqne h.1)
  have huvB := hB_eq hb₀ hswap (fun h => hqne h.1) (fun h => hqne h.1)
  have hdiff := primeLinear_eval_diff_add e he t
    (mk₂ ∘ mkB b₁ b₀) (mk₂ ∘ mkB b₂ b₀) (mk₂ ∘ mkB b₂ b₂)
    (mk₂ ∘ mkB b₁ b₁) (mk₂ ∘ mkB b₀ b₂) (mk₂ ∘ mkB b₀ b₁) fun s => by
      rcases s with i | q
      · fin_cases i
        · simp only [Function.comp_apply, mkB, Sum.elim_inl, Fin.zero_eta, Fin.isValue,
            Matrix.cons_val_zero, sub_add_sub_cancel, sub_self]
        · simp only [Function.comp_apply, mkB, Sum.elim_inl, Fin.mk_one, Fin.isValue,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self, zero_add]
      · simp only [Function.comp_apply, mkB, Sum.elim_inr, sub_self, add_zero]
  dsimp only [mk₂] at hzwB huvB
  simp only [Function.comp_def, mk₂, hσ₂.quotAlg_eval_mk, hzwB, huvB, sub_self, add_zero,
    sub_eq_zero] at hdiff
  have hxyA : mk₁ (A.eval t (mkA a₁ a₁)) = mk₁ (A.eval t (mkA a₂ a₁)) :=
    Quotient.sound ((hδ.mem_iff _ _ _ _ (hδ_pair h12 hb₀)).mpr (Quotient.exact (e.injective hdiff)))
  simp only [hmkA, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    hqne, false_and, and_self, ↓reduceIte] at hxyA

end

/-! ### Non-vacuity and boundary witnesses -/

/-- Non-vacuity witness: the 3-ary parity relation `t 0 + t 1 + t 2 = 0` over the ternary-sum
`ZMod 2` algebra is critical, rectangular at coordinate `0`, and has `conAt R 0 = SetRel.id`
meet-irreducible. -/
private example :
    let A : IdemAlg (wnuSig 3) (ZMod 2) :=
      wnuAlg 3 (fun x => x 0 + x 1 + x 2) (fun a => by fin_cases a <;> rfl)
    let R : Set (Fin 3 → ZMod 2) := {t | t 0 + t 1 + t 2 = 0}
    IsCriticalRel (fun _ : Fin 3 => A) R ∧ IsRectangularAt R 0 ∧
      A.IsMeetIrredCong (conAt R 0) := by
  intro A R
  have hRsub : (IdemAlg.pi (fun _ : Fin 3 => A)).IsSubalg R := fun {n} f x hx => by
    cases f with | up hn =>
    cases hn
    have h (k : Fin 3) : x k 0 + x k 1 + x k 2 = 0 := hx k
    simp only [R, A, Set.mem_ofPred_eq, pi_op, show PLift.up rfl = wnuOp 3 from rfl, wnuAlg_op]
    rw [show x 0 0 + x 1 0 + x 2 0 + (x 0 1 + x 1 1 + x 2 1) + (x 0 2 + x 1 2 + x 2 2) =
        (x 0 0 + x 0 1 + x 0 2) + (x 1 0 + x 1 1 + x 1 2) + (x 2 0 + x 2 1 + x 2 2) by abel,
      h 0, h 1, h 2, add_zero, add_zero]
  have hsub : IsSubdirectPi R := fun i a => by
    fin_cases i <;> fin_cases a <;> first
      | exact ⟨![0, 0, 0], by decide, rfl⟩
      | exact ⟨![1, 1, 0], by decide, rfl⟩
      | exact ⟨![1, 0, 1], by decide, rfl⟩
  have hcon (i : Fin 3) : conAt R i ≠ Set.univ := fun hU => by
    have h0 := (Set.eq_univ_iff_forall.mp hU (0, 1)) ![0, 0, 0]
    fin_cases i <;> exact absurd h0 (by decide)
  have hnot001 : (![0, 0, 1] : Fin 3 → ZMod 2) ∉ R := by decide
  have hRext {S : Set (Fin 3 → ZMod 2)} (hS : (IdemAlg.pi (fun _ : Fin 3 => A)).IsSubalg S)
      (hRS : R ⊆ S) (hne : R ≠ S) : S = Set.univ := by
    obtain ⟨t₀, ht₀S, ht₀R⟩ := Set.nonempty_of_ssubset ⟨hRS, fun h => hne (hRS.antisymm h)⟩
    refine Set.eq_univ_of_forall fun t => if ht : t ∈ R then hRS ht else ?_
    have hz : (fun _ : Fin 3 => (0 : ZMod 2)) ∈ R := by decide
    have hd : (fun i => t i + t₀ i) ∈ R := by
      dsimp only [R, Set.mem_ofPred_eq]
      rw [show t 0 + t₀ 0 + (t 1 + t₀ 1) + (t 2 + t₀ 2) =
          (t 0 + t 1 + t 2) + (t₀ 0 + t₀ 1 + t₀ 2) by abel]
      exact (by decide : ∀ x y : ZMod 2, x ≠ 0 → y ≠ 0 → y + x = 0) _ _ ht₀R ht
    have hm := hS.op_mem (wnuOp 3) ![t₀, fun _ => 0, fun i => t i + t₀ i] fun k => by
      fin_cases k
      · exact ht₀S
      · exact hRS hz
      · exact hRS hd
    rwa [show (IdemAlg.pi (fun _ : Fin 3 => A)).op (wnuOp 3)
        ![t₀, fun _ => 0, fun i => t i + t₀ i] = t from
      funext fun i => (by decide : ∀ u v : ZMod 2, u + 0 + (v + u) = v) (t₀ i) (t i)] at hm
  have hRmir : (IdemAlg.pi (fun _ : Fin 3 => A)).IsMeetIrredSubalg R := by
    refine ⟨hRsub, fun h => hnot001 (h ▸ trivial), fun S T hS hT hST => by_contra fun h => ?_⟩
    have hSU := hRext hS (hST ▸ Set.inter_subset_left) fun e => h (Or.inl e)
    have hTU := hRext hT (hST ▸ Set.inter_subset_right) fun e => h (Or.inr e)
    exact hnot001 ((hST.trans (by rw [hSU, hTU, Set.univ_inter])) ▸ trivial)
  have hrect : IsRectangularAt R 0 := fun t u a b hta htb hua =>
    (by decide : ∀ x y z₁ z₂ w₁ w₂ : ZMod 2, x + z₁ + z₂ = 0 → y + z₁ + z₂ = 0 →
      x + w₁ + w₂ = 0 → y + w₁ + w₂ = 0) a b (t 1) (t 2) (u 1) (u 2) hta htb hua
  exact ⟨⟨hsub, hRmir, hcon⟩, hrect,
    isMeetIrredCong_conAt_of_isCriticalRel_isRectangularAt (fun _ => A) ⟨hsub, hRmir, hcon⟩ hrect⟩

/-- Non-vacuity witness: the 3-ary parity relation `t 0 + t 1 + t 2 = 0` over the ternary-sum
`ZMod 2` algebra induces a congruence bridge `criticalBridge R 0 1` whose composition with
`criticalBridge R 1 2` is again a congruence bridge. -/
private example :
    let A : IdemAlg (wnuSig 3) (ZMod 2) :=
      wnuAlg 3 (fun x => x 0 + x 1 + x 2) (fun a => by fin_cases a <;> rfl)
    let R : Set (Fin 3 → ZMod 2) := {t | t 0 + t 1 + t 2 = 0}
    IsCongBridge A A (conAt R 0) (conAt R 1) (criticalBridge R 0 1) ∧
      IsCongBridge A A (conAt R 0) (conAt R 2)
        ((criticalBridge R 0 1).comp (criticalBridge R 1 2)) := by
  intro A R
  have hcon (i : Fin 3) : conAt R i = SetRel.id := by
    refine Set.ext fun ⟨a, b⟩ => ⟨fun h => ?_, fun h t => (show a = b from h) ▸ Iff.rfl⟩
    have h0 := h ![0, 0, 0]
    fin_cases i <;> fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h0 (by decide)
  have hcb (a₁ a₂ b₁ b₂ : ZMod 2) :
      (((a₁, a₂), (b₁, b₂)) ∈ criticalBridge R 0 1 ↔ a₁ + a₂ = b₁ + b₂) ∧
      (((a₁, a₂), (b₁, b₂)) ∈ criticalBridge R 1 2 ↔ a₁ + a₂ = b₁ + b₂) := by
    constructor <;> refine ⟨fun ⟨t, h1, h2⟩ => ?_, fun heq => ⟨fun _ => a₁ + b₁, ?_, ?_⟩⟩
    · exact (by decide : ∀ s u₁ u₂ v₁ v₂ : ZMod 2,
        u₁ + v₁ + s = 0 → u₂ + v₂ + s = 0 → u₁ + u₂ = v₁ + v₂) (t 2) _ _ _ _ h1 h2
    · exact (by decide : ∀ u v : ZMod 2, u + v + (u + v) = 0) a₁ b₁
    · exact (by decide : ∀ u₁ u₂ v₁ v₂ : ZMod 2, u₁ + u₂ = v₁ + v₂ → u₂ + v₂ + (u₁ + v₁) = 0)
        _ _ _ _ heq
    · exact (by decide : ∀ s u₁ u₂ v₁ v₂ : ZMod 2,
        s + u₁ + v₁ = 0 → s + u₂ + v₂ = 0 → u₁ + u₂ = v₁ + v₂) (t 0) _ _ _ _ h1 h2
    · exact (by decide : ∀ u v : ZMod 2, (u + v) + u + v = 0) a₁ b₁
    · exact (by decide : ∀ u₁ u₂ v₁ v₂ : ZMod 2, u₁ + u₂ = v₁ + v₂ → (u₁ + v₁) + u₂ + v₂ = 0)
        _ _ _ _ heq
  have hcomp : (criticalBridge R 0 1).comp (criticalBridge R 1 2) = criticalBridge R 0 1 := by
    ext ⟨⟨a₁, a₂⟩, ⟨c₁, c₂⟩⟩
    rw [(hcb _ _ _ _).1]
    exact ⟨fun ⟨⟨b₁, b₂⟩, h1, h2⟩ => ((hcb _ _ _ _).1.mp h1).trans ((hcb _ _ _ _).2.mp h2),
      fun h => ⟨(c₁, c₂), (hcb _ _ _ _).1.mpr h, (hcb _ _ _ _).2.mpr rfl⟩⟩
  have hbridge : IsCongBridge A A SetRel.id SetRel.id (criticalBridge R 0 1) :=
    { isSubalg := fun _ f x hx => by
        cases f with | up hn =>
        cases hn
        refine (hcb _ _ _ _).1.mpr ?_
        have h (k : Fin 3) := (hcb _ _ _ _).1.mp (hx k)
        have hacc {u₁ u₂ u₃ v₁ v₂ v₃ : ZMod 2} :
            u₁ + u₂ + u₃ + (v₁ + v₂ + v₃) = (u₁ + v₁) + (u₂ + v₂) + (u₃ + v₃) := by abel
        simpa only [prod_op, Function.comp_def, A, show PLift.up rfl = wnuOp 3 from rfl,
          wnuAlg_op, hacc] using congrArg₂ (· + ·) (congrArg₂ (· + ·) (h 0) (h 1)) (h 2)
      saturated := fun _ _ _ _ _ _ _ _ h h1 h2 h3 h4 =>
        (show _ = _ from h1) ▸ (show _ = _ from h2) ▸ (show _ = _ from h3) ▸
          (show _ = _ from h4) ▸ h
      mem_iff := fun a₁ a₂ b₁ b₂ h => (by decide : ∀ u₁ u₂ v₁ v₂ : ZMod 2,
        u₁ + u₂ = v₁ + v₂ → (u₁ = u₂ ↔ v₁ = v₂)) _ _ _ _ ((hcb _ _ _ _).1.mp h)
      diag_left := fun a => ⟨a, (hcb a a a a).1.mpr rfl⟩
      diag_right := fun b => ⟨b, (hcb b b b b).1.mpr rfl⟩
      swap := fun a₁ a₂ b₁ b₂ h => (hcb _ _ _ _).1.mpr (by rw [add_comm a₂, add_comm b₂,
        (hcb _ _ _ _).1.mp h])
      nontrivial := ⟨0, 1, 0, 1, (hcb 0 1 0 1).1.mpr rfl,
        fun h => (by decide : (0 : ZMod 2) ≠ 1) h⟩ }
  exact ⟨by simpa only [hcon] using hbridge, by simpa only [hcon, hcomp] using hbridge⟩

/-- Non-vacuity witness: on `ZMod 4` equipped with the idempotent 5-ary sum operation,
`SetRel.id` is meet-irreducible and its unique strict upper cover is the nontrivial congruence
`mod2 = {p | 2 * (p.1 - p.2) = 0}` (`SetRel.id ⊂ mod2 ⊂ Set.univ`). -/
private example :
    let A : IdemAlg (wnuSig 5) (ZMod 4) :=
      wnuAlg 5 (fun x => ∑ k : Fin 5, x k) fun a => by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        exact (by decide : ∀ x : ZMod 4, 5 • x = x) a
    let mod2 : SetRel (ZMod 4) (ZMod 4) := {p | 2 * (p.1 - p.2) = 0}
    A.IsMeetIrredCong SetRel.id ∧
      A.IsCong mod2 ∧ SetRel.id ⊂ mod2 ∧ mod2 ⊂ Set.univ ∧
      ∀ θ : SetRel (ZMod 4) (ZMod 4), A.IsCong θ → SetRel.id ⊂ θ → mod2 ⊆ θ := by
  intro A mod2
  have hmod2 : A.IsCong mod2 :=
    ⟨⟨fun a => by simp only [mod2, Set.mem_ofPred_eq, sub_self, mul_zero],
      by decide, by decide⟩,
      fun _ f x hx => by
        cases f with | up hn =>
        cases hn
        simp only [mod2, A, Set.mem_ofPred_eq, prod_op, Function.comp_def,
          show PLift.up rfl = wnuOp 5 from rfl, wnuAlg_op, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_eq_zero fun k _ => hx k⟩
  have hid_lt : SetRel.id ⊂ mod2 :=
    ⟨fun ⟨a, b⟩ h => (show a = b from h) ▸ hmod2.1.refl a,
      fun h => (by decide : (0 : ZMod 4) ≠ 2) (h (by decide : ((0 : ZMod 4), 2) ∈ mod2))⟩
  have hmod2_lt : mod2 ⊂ Set.univ :=
    ⟨Set.subset_univ _, fun h =>
      (by decide : ¬ 2 * ((0 : ZMod 4) - 1) = 0) (h (Set.mem_univ ((0 : ZMod 4), 1)))⟩
  have hcover (θ : SetRel (ZMod 4) (ZMod 4)) (hθ : A.IsCong θ) (hst : SetRel.id ⊂ θ) :
      mod2 ⊆ θ := by
    have hmal {a₁ a₂ b₁ b₂ c₁ c₂ : ZMod 4} (ha : (a₁, a₂) ∈ θ) (hb : (b₁, b₂) ∈ θ)
        (hc : (c₁, c₂) ∈ θ) : (a₁ - b₁ + c₁, a₂ - b₂ + c₂) ∈ θ := by
      have hm := hθ.2.op_mem (wnuOp 5) ![(a₁, a₂), (c₁, c₂), (b₁, b₂), (b₁, b₂), (b₁, b₂)]
        fun k => by fin_cases k <;> assumption
      have heq : ∀ u v w : ZMod 4, u + w + v + v + v = u - v + w := by decide
      simpa only [prod_op, Function.comp_def, A, wnuAlg_op, Fin.sum_univ_five,
        Matrix.cons_val, heq] using hm
    obtain ⟨⟨a, b⟩, hab, hne⟩ := Set.nonempty_of_ssubset hst
    have hd : (a - b, (0 : ZMod 4)) ∈ θ := by
      simpa only [add_zero, sub_self] using hmal hab (hθ.1.refl b) (hθ.1.refl 0)
    have h20 : ((2 : ZMod 4), (0 : ZMod 4)) ∈ θ := by
      rcases (by decide : ∀ d : ZMod 4, d ≠ 0 → d = 1 ∨ d = 2 ∨ d = 3) (a - b)
        (sub_ne_zero.mpr hne) with h | h | h <;> rw [h] at hd
      · exact hmal hd (hθ.1.refl 0) hd
      · exact hd
      · exact hmal hd (hθ.1.refl 0) hd
    rintro ⟨u, v⟩ huv
    rcases (by decide : ∀ x y : ZMod 4, 2 * (x - y) = 0 → x = y ∨ x = y + 2) u v huv with rfl | rfl
    · exact hθ.1.refl u
    · simpa only [sub_zero, add_zero, add_comm] using hmal h20 (hθ.1.refl 0) (hθ.1.refl v)
  refine ⟨⟨isCong_id A,
      fun hU => (by decide : (0 : ZMod 4) ≠ 1) (Set.eq_univ_iff_forall.mp hU (0, 1)),
      fun θ₁ θ₂ h1 h2 heq => by_contra fun hne => hid_lt.2 <| heq.symm ▸ Set.subset_inter
        (hcover θ₁ h1 (lt_of_le_of_ne (heq ▸ Set.inter_subset_left) fun h => hne (Or.inl h)))
        (hcover θ₂ h2 (lt_of_le_of_ne (heq ▸ Set.inter_subset_right) fun h => hne (Or.inr h)))⟩,
    hmod2, hid_lt, hmod2_lt, hcover⟩

/-- Boundary witness: on the empty index type `Empty`, `R = ∅` is critical and equals the solution
set of the empty-sum hyperplane equation `∑ i : Empty, c i * _ = b` with `b = 1 ≠ 0` in `ZMod 2`
(while `b = 0` would accept the unique empty tuple). -/
private example :
    let A : Empty → IdemAlg (wnuSig 3) (ZMod 2) := fun i => i.elim
    let R : Set (∀ _ : Empty, ZMod 2) := ∅
    let c : Empty → ZMod 2 := Empty.elim
    let b : ZMod 2 := 1
    IsCriticalRel A R ∧ b ≠ 0 ∧ (∀ i : Empty, c i ≠ 0) ∧
      ∀ t : ∀ _ : Empty, ZMod 2, t ∈ R ↔ ∑ i : Empty, c i * t i = b := by
  intro A R c b
  refine ⟨⟨fun i => i.elim,
    ⟨fun _ f => by cases f with | up hn => cases hn; intro _ hx; exact (hx 0).elim,
      fun hU => Set.notMem_empty Empty.elim (Set.eq_univ_iff_forall.mp hU Empty.elim),
      fun S T _ _ hST => by
        by_cases hS : Empty.elim ∈ S
        · right
          ext t
          exact ⟨False.elim, fun ht => by
            have heq : t = Empty.elim := funext fun i => i.elim
            exact (Set.notMem_empty Empty.elim
              (Set.ext_iff.mp hST Empty.elim |>.mpr ⟨hS, heq ▸ ht⟩)).elim⟩
        · left
          ext t
          exact ⟨False.elim, fun ht => hS ((funext fun i => i.elim : t = Empty.elim) ▸ ht)⟩⟩,
    fun i => i.elim⟩, by decide, fun i => i.elim, fun _ => by simp [R, b]⟩

end Cslib.Logic.Polymorphism.IdemAlg
