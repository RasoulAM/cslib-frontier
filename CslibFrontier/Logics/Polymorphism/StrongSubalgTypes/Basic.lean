/-
Copyright (c) 2027 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.Bridge
public import CslibFrontier.Logics.Polymorphism.StrongSubalg.Basic

/-!
# Typed Global Strong Subalgebras: Core Definitions

This module defines the linear and polynomially complete (PC) classification of irreducible
congruences (`IsLinearCong`, `IsPCCong`), the five-way refined step kind tag (`StrongStepKind`),
and typed global strong steps (`IsTypedStrongStep`) for idempotent algebras `IdemAlg sig α` over
an arbitrary positive-arity signature `sig`.

It also proves `IsCongBridge.comp_of_isIrredCong`, showing that relational composition of two
congruence bridges across an arbitrary irreducible congruence `σ₂` (with no finiteness assumption)
is again a congruence bridge whose diagonal trace equals the relational composition of the factor
diagonal traces.

## Boundary behavior

* On a `Subsingleton` carrier (or `Empty`), no congruence is irreducible (`σ ≠ Set.univ` fails),
  so neither `IsLinearCong A σ` nor `IsPCCong A σ` holds, and no `IsTypedStrongStep` exists.
* For `StrongStepKind.binAbs`, `.central`, and `.both`, the witness congruence argument `σ` of
  `IsTypedStrongStep` is unconstrained; for `.linear` and `.pc`, it records the dividing
  irreducible congruence and its type.

## Provenance

Independent universal-algebraic formulation over arbitrary signatures `AlgSig.{w}` refining the
coarse global strong subalgebra definitions in `CslibFrontier.Logics.Polymorphism.StrongSubalg`.
Background definitions of idempotent algebras, absorption, congruences, and Taylor terms follow
[Barto and Kozik][BartoKozik2012], [Barto, Krokhin, and Willard][BartoKrokhinWillard2017], and
[Burris and Sankappanavar][BurrisSankappanavar1981].

## Main definitions

* `Cslib.Logic.Polymorphism.IdemAlg.IsLinearCong`
* `Cslib.Logic.Polymorphism.IdemAlg.IsPCCong`
* `Cslib.Logic.Polymorphism.IdemAlg.StrongStepKind`
* `Cslib.Logic.Polymorphism.IdemAlg.IsTypedStrongStep`

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.IsCongBridge.comp_of_isIrredCong`

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
* [S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*][BurrisSankappanavar1981]
-/

namespace Cslib.Logic.Polymorphism.IdemAlg

open Cslib.Logic Cslib.Logic.Polymorphism

universe u v w

/-- The left coordinate projection of a congruence bridge strictly contains its left congruence
and is a stable binary subalgebra. -/
theorem isCongBridge_projLeft_spec {sig : AlgSig.{w}} {α β : Type*}
    {A : IdemAlg sig α} {B : IdemAlg sig β} {σ : SetRel α α} {τ : SetRel β β}
    (hσ : ∀ a, (a, a) ∈ σ) (hτ : ∀ b, (b, b) ∈ τ)
    {δ : SetRel (α × α) (β × β)} (hδ : IsCongBridge A B σ τ δ) :
    (A.prod A).IsSubalg {p | ∃ q : β × β, (p, q) ∈ δ} ∧
    IsStableRel σ {p | ∃ q : β × β, (p, q) ∈ δ} ∧
    σ ⊂ {p | ∃ q : β × β, (p, q) ∈ δ} := by
  refine ⟨fun _ f x hx => ?_, fun _ _ _ _ ⟨⟨b₁, b₂⟩, h⟩ h₁ h₂ => ?_,
    Set.ssubset_iff_subset_ne.mpr ⟨fun ⟨a₁, a₂⟩ ha => ?_, fun heq => ?_⟩⟩
  · choose q hq using hx
    exact ⟨(B.prod B).op f q, hδ.isSubalg.op_mem f (fun i => (x i, q i)) hq⟩
  · exact ⟨(b₁, b₂), hδ.saturated _ _ _ _ b₁ b₂ b₁ b₂ h h₁ h₂ (hτ b₁) (hτ b₂)⟩
  · obtain ⟨b, hb⟩ := hδ.diag_left a₁
    exact ⟨(b, b), hδ.saturated a₁ a₁ a₁ a₂ b b b b hb (hσ a₁) ha (hτ b) (hτ b)⟩
  · obtain ⟨a₁, a₂, b₁, b₂, hmem, hnot⟩ := hδ.nontrivial
    exact hnot (heq ▸ ⟨(b₁, b₂), hmem⟩)

public section

/-- An irreducible congruence `σ` on `A` is linear if it admits a self-bridge `δ` whose diagonal
trace strictly contains `σ`. -/
@[expose] def IsLinearCong {sig : AlgSig.{w}} {α : Type u}
    (A : IdemAlg sig α) (σ : SetRel α α) : Prop :=
  IsIrredCong A σ ∧ ∃ δ : SetRel (α × α) (α × α),
    IsCongBridge A A σ σ δ ∧ σ ⊂ bridgeDiag δ

/-- An irreducible congruence `σ` on `A` is of polynomially complete (PC) type if it is not
linear. -/
@[expose] def IsPCCong {sig : AlgSig.{w}} {α : Type u}
    (A : IdemAlg sig α) (σ : SetRel α α) : Prop :=
  IsIrredCong A σ ∧ ¬ IsLinearCong A σ

/-- Step kind tag distinguishing the five refined global strong step types. -/
inductive StrongStepKind : Type
  | binAbs | central | both | linear | pc

/-- Refined global strong step `C <_{k(σ)}^A B` carrying its step kind `k` and (for `linear` or
`pc` steps) its witness congruence `σ`. -/
@[expose] def IsTypedStrongStep {sig : AlgSig.{w}} {α : Type u}
    (A : IdemAlg sig α) (k : StrongStepKind) (σ : SetRel α α) (B C : Set α) : Prop :=
  ∃ hB : A.IsSubalg B, C.Nonempty ∧ C ⊂ B ∧ A.IsSubalg C ∧
    match k with
    | .binAbs => hB.subtypeAlg.IsBinAbsorbing (Subtype.val ⁻¹' C)
    | .central => hB.subtypeAlg.IsCentralSubalg (Subtype.val ⁻¹' C)
    | .both => ∃ D : Set B, D.Nonempty ∧ D ⊆ Subtype.val ⁻¹' C ∧
        hB.subtypeAlg.IsBinAbsorbing D ∧ hB.subtypeAlg.IsCentralSubalg D
    | .linear => IsLinearCong A σ ∧ IsDividingStep A σ B C
    | .pc => IsPCCong A σ ∧ IsDividingStep A σ B C

/-- Composing two congruence bridges across an irreducible congruence `σ₂` yields a congruence
bridge whose diagonal trace is the relational composition of the factor diagonal traces. -/
theorem IsCongBridge.comp_of_isIrredCong {sig : AlgSig.{w}} {α β γ : Type*}
    {A : IdemAlg sig α} {B : IdemAlg sig β} {C : IdemAlg sig γ}
    {σ₁ : SetRel α α} {σ₂ : SetRel β β} {σ₃ : SetRel γ γ}
    (hσ₂ : B.IsIrredCong σ₂)
    {δ₁ : SetRel (α × α) (β × β)} {δ₂ : SetRel (β × β) (γ × γ)}
    (hδ₁ : IsCongBridge A B σ₁ σ₂ δ₁) (hδ₂ : IsCongBridge B C σ₂ σ₃ δ₂) :
    IsCongBridge A C σ₁ σ₃ (δ₁.comp δ₂) ∧
    bridgeDiag (δ₁.comp δ₂) = (bridgeDiag δ₁).comp (bridgeDiag δ₂) := by
  have hσ₂r := hσ₂.1.1.refl
  have hσ₁ : ∀ a, (a, a) ∈ σ₁ := fun a =>
    let ⟨b, hb⟩ := hδ₁.diag_left a
    (hδ₁.mem_iff a a b b hb).mpr (hσ₂r b)
  have hσ₃ : ∀ c, (c, c) ∈ σ₃ := fun c =>
    let ⟨b, hb⟩ := hδ₂.diag_right c
    (hδ₂.mem_iff b b c c hb).mp (hσ₂r b)
  obtain ⟨hP₁_sub, hP₁_stab, hP₁_ss⟩ := isCongBridge_projLeft_spec hσ₂r hσ₁ hδ₁.symm
  obtain ⟨hP₂_sub, hP₂_stab, hP₂_ss⟩ := isCongBridge_projLeft_spec hσ₂r hσ₃ hδ₂
  have hne : σ₂ ≠ {p | ∃ q : α × α, (p, q) ∈ δ₁.inv} ∩ {p | ∃ q : γ × γ, (p, q) ∈ δ₂} :=
    fun heq => (hσ₂.2.2 _ _ hP₁_sub hP₂_sub hP₁_stab hP₂_stab heq).elim hP₁_ss.ne hP₂_ss.ne
  obtain ⟨⟨b₁, b₂⟩, ⟨⟨⟨a₁, a₂⟩, h₁⟩, ⟨⟨c₁, c₂⟩, h₂⟩⟩, hbnot⟩ :=
    Set.exists_of_ssubset (Set.ssubset_iff_subset_ne.mpr
      ⟨Set.subset_inter hP₁_ss.subset hP₂_ss.subset, hne⟩)
  refine ⟨hδ₁.comp hσ₂r hδ₂ ⟨a₁, a₂, c₁, c₂, ⟨(b₁, b₂), h₁, h₂⟩,
    fun ha => hbnot ((hδ₁.mem_iff _ _ _ _ h₁).mp ha)⟩, ?_⟩
  ext ⟨a, c⟩
  constructor
  · rintro ⟨⟨x₁, x₂⟩, hx₁, hx₂⟩
    have hx : (x₁, x₂) ∈ σ₂ := (hδ₁.mem_iff a a x₁ x₂ hx₁).mp (hσ₁ a)
    exact ⟨x₁, hδ₁.saturated a a a a x₁ x₂ x₁ x₁ hx₁ (hσ₁ a) (hσ₁ a) (hσ₂r x₁) (hσ₂.1.1.symm hx),
      hδ₂.saturated x₁ x₂ x₁ x₁ c c c c hx₂ (hσ₂r x₁) (hσ₂.1.1.symm hx) (hσ₃ c) (hσ₃ c)⟩
  · rintro ⟨b, h₁, h₂⟩
    exact ⟨(b, b), h₁, h₂⟩

end

end Cslib.Logic.Polymorphism.IdemAlg
