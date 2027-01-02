/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.Absorption
public import CslibFrontier.Logics.Polymorphism.Absorption.Binary
public import CslibFrontier.Logics.Polymorphism.Cyclic.Basic
public import CslibFrontier.Logics.Polymorphism.FourTypes.Basic

import CslibFrontier.Foundations.Order.Irreducible
import CslibFrontier.Logics.Polymorphism.PCLinear.AffineSum
import Mathlib.Tactic.FinCases

/-!
# Global Strong Subalgebras and Irreducible Congruences: Core Definitions

This module defines stable binary relations (`IsStableRel`), irreducible congruences
(`IsIrredCong`) and their least strict stable cover (`irredCongCover`), S-freeness (`IsSFree`),
congruence-bridge diagonal traces (`bridgeDiag`), dividing congruences and steps
(`IsDividingCong`, `IsDividingStep`), coarse global strong steps (`IsGlobalStrongStep`), global
strong subalgebra chains (`IsGlobalStrongSubalg`), and parametric multi-dividing reductions
(`IsMultiDividing`) for idempotent algebras `IdemAlg sig α` over an arbitrary positive-arity
signature `sig`.

It also proves the minimal characteristic interface consumed by the sibling chain and intersection
modules and `CslibFrontier.Logics.Polymorphism.StrongSubalg`: basic closure/nonemptiness lemmas for
`IsGlobalStrongSubalg`, the finite least-cover specification `irredCongCover_spec`, subcongruence
saturation `IsDividingStep.comp_cong`, and surjective-homomorphism pullback
`IsIrredCong.preimage_of_surjHom`.

## Boundary behavior

* `IsGlobalStrongSubalg.refl` requires both `B.Nonempty` and `A.IsSubalg B`, so neither `∅` nor
  non-subalgebras participate in `IsGlobalStrongSubalg`.
* On a `Subsingleton` carrier, no congruence is irreducible (`σ ≠ Set.univ` fails) and no global
  strong step exists (`C ⊂ B` fails for nonempty `C`).
* `IsMultiDividing A P B B` holds for every nonempty subalgebra `B` via the empty `Finset`.

## Provenance

Independent universal-algebraic formulation over arbitrary signatures `AlgSig.{w}` motivated by
global strong subalgebras, dividing congruences, and propagation in finite-domain CSP dichotomy
proofs. Background definitions of idempotent algebras, absorption, congruences, and Taylor terms
follow [Barto and Kozik][BartoKozik2012], [Barto, Krokhin, and Willard][BartoKrokhinWillard2017],
and [Burris and Sankappanavar][BurrisSankappanavar1981].

## Main definitions

* `Cslib.Logic.Polymorphism.IdemAlg.IsStableRel`
* `Cslib.Logic.Polymorphism.IdemAlg.IsIrredCong`
* `Cslib.Logic.Polymorphism.IdemAlg.irredCongCover`
* `Cslib.Logic.Polymorphism.IdemAlg.IsSFree`
* `Cslib.Logic.Polymorphism.IdemAlg.bridgeDiag`
* `Cslib.Logic.Polymorphism.IdemAlg.IsDividingCong`
* `Cslib.Logic.Polymorphism.IdemAlg.IsDividingStep`
* `Cslib.Logic.Polymorphism.IdemAlg.IsGlobalStrongStep`
* `Cslib.Logic.Polymorphism.IdemAlg.IsGlobalStrongSubalg`
* `Cslib.Logic.Polymorphism.IdemAlg.IsMultiDividing`

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.irredCongCover_spec`
* `Cslib.Logic.Polymorphism.IdemAlg.IsDividingStep.comp_cong`
* `Cslib.Logic.Polymorphism.IdemAlg.IsIrredCong.preimage_of_surjHom`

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

public section

/-- A binary relation `R` is stable under `σ` if membership in `R` is invariant under replacing
either coordinate by a `σ`-related element. -/
@[expose] def IsStableRel {α : Type u} (σ R : SetRel α α) : Prop :=
  ∀ a b a' b', (a, b) ∈ R → (a, a') ∈ σ → (b, b') ∈ σ → (a', b') ∈ R

/-- A congruence `σ` on `A` is irreducible (strongly meet-irreducible among `σ`-stable binary
subalgebras) if `σ ≠ Set.univ` and `σ` is not the intersection of two strictly larger `σ`-stable
subalgebras of `A.prod A`. -/
@[expose] def IsIrredCong {sig : AlgSig.{w}} {α : Type u}
    (A : IdemAlg sig α) (σ : SetRel α α) : Prop :=
  A.IsCong σ ∧ σ ≠ Set.univ ∧
  ∀ S T : SetRel α α, (A.prod A).IsSubalg S → (A.prod A).IsSubalg T →
    IsStableRel σ S → IsStableRel σ T → σ = S ∩ T → σ = S ∨ σ = T

/-- Intersection of all `σ`-stable binary subalgebras of `A.prod A` strictly containing `σ` (the
unique least strict `σ`-stable cover when `A.IsIrredCong σ` on a finite carrier). -/
@[expose] def irredCongCover {sig : AlgSig.{w}} {α : Type u}
    (A : IdemAlg sig α) (σ : SetRel α α) : SetRel α α :=
  ⋂₀ {S : SetRel α α | (A.prod A).IsSubalg S ∧ IsStableRel σ S ∧ σ ⊂ S}

/-- An idempotent algebra `A` is S-free if it has no proper nonempty subalgebra that is
simultaneously binary absorbing and central. -/
@[expose] def IsSFree {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) : Prop :=
  ∀ D : Set α, D.Nonempty → D ≠ Set.univ → ¬ (A.IsBinAbsorbing D ∧ A.IsCentralSubalg D)

/-- Diagonal trace of a congruence bridge `δ`: pairs `(a, b)` with `((a, a), (b, b)) ∈ δ`. -/
@[expose] def bridgeDiag {α : Type u} {β : Type v}
    (δ : SetRel (α × α) (β × β)) : SetRel α β :=
  {p | ((p.1, p.1), (p.2, p.2)) ∈ δ}

/-- A congruence `σ` on `A` is dividing for a subalgebra `B` if `A.IsIrredCong σ`,
`B ×ˢ B ⊆ A.irredCongCover σ`, `σ` does not collapse `B` to a single class, and the restricted
quotient of `B` modulo `σ` is binary-absorption-free and central-free. -/
@[expose] def IsDividingCong {sig : AlgSig.{w}} {α : Type u}
    (A : IdemAlg sig α) (σ : SetRel α α) (B : Set α) : Prop :=
  A.IsIrredCong σ ∧ B ×ˢ B ⊆ A.irredCongCover σ ∧
  (∃ a ∈ B, ∃ b ∈ B, (a, b) ∉ σ) ∧
  ∃ (hB : A.IsSubalg B)
    (hσB : hB.subtypeAlg.IsCong {p : B × B | (p.1.val, p.2.val) ∈ σ}),
    hσB.quotAlg.IsBinAbsFree ∧ hσB.quotAlg.IsCentralFree

/-- `C` is a single-class dividing step from `B` along a dividing congruence `σ` of `A` on `B`. -/
@[expose] def IsDividingStep {sig : AlgSig.{w}} {α : Type u}
    (A : IdemAlg sig α) (σ : SetRel α α) (B C : Set α) : Prop :=
  A.IsDividingCong σ B ∧ ∃ a₀ ∈ B, C = {a ∈ B | (a₀, a) ∈ σ}

/-- `C` is a proper nonempty global strong step of `B` relative to ambient algebra `A`
(binary absorbing, central, S-type containing a nonempty simultaneously BA and central subalgebra,
or a single-class dividing step along an irreducible congruence of `A`). -/
@[expose] def IsGlobalStrongStep {sig : AlgSig.{w}} {α : Type u}
    (A : IdemAlg sig α) (B C : Set α) : Prop :=
  ∃ hB : A.IsSubalg B, C.Nonempty ∧ C ⊂ B ∧ A.IsSubalg C ∧
    let CB : Set B := Subtype.val ⁻¹' C
    (hB.subtypeAlg.IsBinAbsorbing CB ∨
     hB.subtypeAlg.IsCentralSubalg CB ∨
     (∃ D : Set B, D.Nonempty ∧ D ⊆ CB ∧
       hB.subtypeAlg.IsBinAbsorbing D ∧ hB.subtypeAlg.IsCentralSubalg D) ∨
     ∃ σ : SetRel α α, A.IsDividingStep σ B C)

/-- Reflexive-transitive closure of `A.IsGlobalStrongStep` restricted to nonempty subalgebras of
`A` (empty sets and non-subalgebras are excluded by `refl`). -/
inductive IsGlobalStrongSubalg {sig : AlgSig.{w}} {α : Type u}
    (A : IdemAlg sig α) : Set α → Set α → Prop
  | refl {B : Set α} (hB_ne : B.Nonempty) (hB : A.IsSubalg B) :
      IsGlobalStrongSubalg A B B
  | step {B B₁ C : Set α} (hstep : A.IsGlobalStrongStep B B₁)
      (hrest : IsGlobalStrongSubalg A B₁ C) :
      IsGlobalStrongSubalg A B C

/-- `C` is a nonempty finite intersection of dividing steps from `B` along congruences satisfying
`P` (allowing the empty intersection `C = B` when `B` is a nonempty subalgebra). -/
@[expose] def IsMultiDividing {sig : AlgSig.{w}} {α : Type u}
    (A : IdemAlg sig α) (P : SetRel α α → Prop) (B C : Set α) : Prop :=
  A.IsSubalg B ∧
  ∃ c₀ ∈ B, ∃ s : Finset (SetRel α α),
    (∀ σ ∈ s, P σ ∧ A.IsDividingCong σ B) ∧
    C = {a ∈ B | ∀ σ ∈ s, (c₀, a) ∈ σ}

/-! ### Characteristic API consumed across `StrongSubalg` -/

/-- The target of a global strong chain is nonempty. -/
theorem IsGlobalStrongSubalg.nonempty_right {sig : AlgSig.{w}} {α : Type u}
    {A : IdemAlg sig α} {B C : Set α} (h : A.IsGlobalStrongSubalg B C) : C.Nonempty := by
  induction h with
  | refl hne _ => exact hne
  | step _ _ ih => exact ih

/-- The source of a global strong chain is nonempty. -/
theorem IsGlobalStrongSubalg.nonempty_left {sig : AlgSig.{w}} {α : Type u}
    {A : IdemAlg sig α} {B C : Set α} (h : A.IsGlobalStrongSubalg B C) : B.Nonempty := by
  induction h with
  | refl hne _ => exact hne
  | step hs _ _ => exact hs.2.1.mono hs.2.2.1.subset

/-- The source of a global strong chain is a subalgebra of `A`. -/
private theorem IsGlobalStrongSubalg.isSubalg_left {sig : AlgSig.{w}} {α : Type u}
    {A : IdemAlg sig α} {B C : Set α} (h : A.IsGlobalStrongSubalg B C) : A.IsSubalg B := by
  induction h with
  | refl _ hb => exact hb
  | step hs _ _ => exact hs.1

/-- The target of a global strong chain is a subalgebra of `A`. -/
theorem IsGlobalStrongSubalg.isSubalg_right {sig : AlgSig.{w}} {α : Type u}
    {A : IdemAlg sig α} {B C : Set α} (h : A.IsGlobalStrongSubalg B C) : A.IsSubalg C := by
  induction h with
  | refl _ hb => exact hb
  | step _ _ ih => exact ih

/-- The target of a global strong chain is contained in its source. -/
theorem IsGlobalStrongSubalg.subset {sig : AlgSig.{w}} {α : Type u}
    {A : IdemAlg sig α} {B C : Set α} (h : A.IsGlobalStrongSubalg B C) : C ⊆ B := by
  induction h with
  | refl _ _ => exact Set.Subset.rfl
  | step hs _ ih => exact ih.trans hs.2.2.1.subset

/-- Global strong subalgebra chains compose transitively. -/
theorem IsGlobalStrongSubalg.trans {sig : AlgSig.{w}} {α : Type u}
    {A : IdemAlg sig α} {B C D : Set α}
    (h1 : A.IsGlobalStrongSubalg B C) (h2 : A.IsGlobalStrongSubalg C D) :
    A.IsGlobalStrongSubalg B D := by
  induction h1 with
  | refl _ _ => exact h2
  | step hs _ ih => exact .step hs (ih h2)

/-- Every dividing step is a global strong step. -/
theorem IsDividingStep.toGlobalStrongStep {sig : AlgSig.{w}} {α : Type u}
    {A : IdemAlg sig α} {σ : SetRel α α} {B C : Set α}
    (h : A.IsDividingStep σ B C) : A.IsGlobalStrongStep B C := by
  have hsave := h
  obtain ⟨⟨hirr, _, ⟨a₁, ha₁, a₂, ha₂, hne⟩, hB, _⟩, a₀, ha₀, hC⟩ := h
  subst hC
  refine ⟨hB, ⟨a₀, ha₀, hirr.1.1.refl a₀⟩, Set.ssubset_iff_subset_ne.mpr ⟨fun _ hx => hx.1,
    fun heq => by
      have h1 : (a₀, a₁) ∈ σ := (show a₁ ∈ {a | a ∈ B ∧ (a₀, a) ∈ σ} from heq.symm ▸ ha₁).2
      have h2 : (a₀, a₂) ∈ σ := (show a₂ ∈ {a | a ∈ B ∧ (a₀, a) ∈ σ} from heq.symm ▸ ha₂).2
      exact hne (hirr.1.1.trans (hirr.1.1.symm h1) h2)⟩,
    hB.inter (hirr.1.isSubalg_class a₀), Or.inr (Or.inr (Or.inr ⟨σ, hsave⟩))⟩

/-- Characteristic specification of `A.irredCongCover σ` on a finite carrier: it is the unique
least `σ`-stable binary subalgebra of `A.prod A` strictly containing `σ`, and is symmetric. -/
theorem irredCongCover_spec {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} {σ : SetRel α α} (hσ : A.IsIrredCong σ) :
    (A.prod A).IsSubalg (A.irredCongCover σ) ∧
    IsStableRel σ (A.irredCongCover σ) ∧
    σ ⊂ A.irredCongCover σ ∧
    SetRel.inv (A.irredCongCover σ) = A.irredCongCover σ ∧
    ∀ S : SetRel α α, (A.prod A).IsSubalg S → IsStableRel σ S → σ ⊂ S →
      A.irredCongCover σ ⊆ S := by
  let _ : SemilatticeInf {S : SetRel α α // (A.prod A).IsSubalg S ∧ IsStableRel σ S} :=
    Subtype.semilatticeInf fun _ _ h1 h2 =>
      ⟨h1.1.inter h2.1, fun a b a' b' hab ha hb =>
        ⟨h1.2 a b a' b' hab.1 ha hb, h2.2 a b a' b' hab.2 ha hb⟩⟩
  have hσ_stab : IsStableRel σ σ := fun _ _ _ _ hab ha hb =>
    hσ.1.1.trans (hσ.1.1.symm ha) (hσ.1.1.trans hab hb)
  have hσ_irr : InfIrred
      (⟨σ, hσ.1.2, hσ_stab⟩ : {S : SetRel α α // (A.prod A).IsSubalg S ∧ IsStableRel σ S}) :=
    ⟨fun hmax => hσ.2.1 (Set.Subset.antisymm (Set.subset_univ _)
      (hmax (b := ⟨Set.univ, isSubalg_univ _, fun _ _ _ _ _ _ _ => trivial⟩) (Set.subset_univ _))),
      fun S T heq => (hσ.2.2 S.val T.val S.property.1 T.property.1 S.property.2 T.property.2
        (congrArg Subtype.val heq).symm).imp
        (fun h => Subtype.ext h.symm) (fun h => Subtype.ext h.symm)⟩
  obtain ⟨C, ⟨hσC, hmin⟩, _⟩ := Cslib.ForMathlib.InfIrred.exists_unique_cover hσ_irr
  have hcov_eq : A.irredCongCover σ = C.val :=
    Set.Subset.antisymm
      (Set.sInter_subset_of_mem ⟨C.property.1, C.property.2, hσC⟩)
      (Set.subset_sInter fun S hS => hmin ⟨S, hS.1, hS.2.1⟩ hS.2.2)
  have hσC' : σ ⊂ C.val := hσC
  have hinv_sub : C.val ⊆ SetRel.inv C.val :=
    hmin ⟨SetRel.inv C.val, isSubalg_inv C.property.1,
      fun a b a' b' hab ha hb => C.property.2 b a b' a' hab hb ha⟩
      (Set.ssubset_iff_subset_ne.mpr ⟨fun ⟨_, _⟩ hab => hσC'.subset (hσ.1.1.symm hab),
        fun h => hσC'.ne (Set.ext fun ⟨a, b⟩ =>
          ⟨fun hab => (Set.ext_iff.mp h (b, a)).mp (hσ.1.1.symm hab),
           fun hab => hσ.1.1.symm ((Set.ext_iff.mp h (b, a)).mpr hab)⟩)⟩)
  rw [hcov_eq]
  exact ⟨C.property.1, C.property.2, hσC,
    Set.Subset.antisymm (fun ⟨_, _⟩ hab => hinv_sub hab) hinv_sub,
    fun S hS hs hss => hmin ⟨S, hS, hs⟩ hss⟩

/-- Saturation of a dividing step by a subcongruence `δ ⊆ σ` preserves the dividing step along the
same congruence `σ` (without requiring `B` to be globally strong). -/
theorem IsDividingStep.comp_cong {sig : AlgSig.{w}} {α : Type u}
    {A : IdemAlg sig α} {σ δ : SetRel α α} {B C : Set α}
    (hstep : A.IsDividingStep σ B C) (hδ : A.IsCong δ) (hδσ : δ ⊆ σ) :
    A.IsDividingStep σ {x | ∃ b ∈ B, (b, x) ∈ δ} {x | ∃ c ∈ C, (c, x) ∈ δ} := by
  obtain ⟨⟨hirr, hcov, ⟨a₁, ha₁, a₂, ha₂, hne⟩, hB, hσB, hBAF, hCF⟩, a₀, ha₀, rfl⟩ := hstep
  let B' : Set α := {x | ∃ b ∈ B, (b, x) ∈ δ}
  have hcov_stab : IsStableRel σ (A.irredCongCover σ) := fun a b a' b' hab ha hb S hS =>
    hS.2.1 a b a' b' (hab S hS) ha hb
  have hB'_sub : A.IsSubalg B' := fun _ f x hx => by
    choose b hb hbd using hx
    exact ⟨A.op f b, hB.op_mem f b hb, hδ.2.op_mem f (fun i => (b i, x i)) hbd⟩
  have hσB' := hirr.1.restrict hB'_sub
  let φ : Quotient hσB.setoid → Quotient hσB'.setoid :=
    Quotient.lift (fun x : B => Quotient.mk hσB'.setoid ⟨x.val, x.val, x.property, hδ.1.refl _⟩)
      fun _ _ h => Quotient.sound h
  have hφ : ∀ {n} (g : sig.toLanguage.Functions n) (x : Fin n → Quotient hσB.setoid),
      φ (hσB.quotAlg.op g x) = hσB'.quotAlg.op g (φ ∘ x) :=
    fun g x => hσB.quotAlg_lift_hom hσB'
      (fun x : B => (⟨x.val, x.val, x.property, hδ.1.refl _⟩ : B'))
      (fun _ _ => rfl) (fun _ _ h => h) g x
  have hφ_surj : Function.Surjective φ := fun q => Quotient.inductionOn q fun ⟨_, b, hb, hbx⟩ =>
    ⟨Quotient.mk hσB.setoid ⟨b, hb⟩, Quotient.sound (hδσ hbx)⟩
  refine ⟨⟨hirr, fun ⟨x₁, x₂⟩ ⟨⟨b₁, hb₁, hd₁⟩, ⟨b₂, hb₂, hd₂⟩⟩ =>
      hcov_stab b₁ b₂ x₁ x₂ (hcov ⟨hb₁, hb₂⟩) (hδσ hd₁) (hδσ hd₂),
    ⟨a₁, ⟨a₁, ha₁, hδ.1.refl _⟩, a₂, ⟨a₂, ha₂, hδ.1.refl _⟩, hne⟩, hB'_sub, hσB',
    hBAF.of_surjHom φ hφ hφ_surj, hCF.of_surjHom φ hφ hφ_surj⟩,
    a₀, ⟨a₀, ha₀, hδ.1.refl _⟩, Set.ext fun x =>
      ⟨fun ⟨c, ⟨hcB, ha₀c⟩, hcx⟩ => ⟨⟨c, hcB, hcx⟩, hirr.1.1.trans ha₀c (hδσ hcx)⟩,
       fun ⟨⟨b, hbB, hbx⟩, ha₀x⟩ => ⟨b, ⟨hbB, hirr.1.1.trans ha₀x (hirr.1.1.symm (hδσ hbx))⟩, hbx⟩⟩⟩

/-- Pulling back an irreducible congruence along a surjective algebra homomorphism preserves
irreducibility (no finiteness needed). -/
theorem IsIrredCong.preimage_of_surjHom {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    {A : IdemAlg sig α} {A' : IdemAlg sig β} (f : α → β)
    (hf : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → α),
      f (A.op g x) = A'.op g (f ∘ x))
    (hsurj : Function.Surjective f) {σ' : SetRel β β} (hσ' : A'.IsIrredCong σ') :
    A.IsIrredCong {p : α × α | (f p.1, f p.2) ∈ σ'} := by
  let ff : α × α → β × β := Prod.map f f
  have hff : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → α × α),
      ff ((A.prod A).op g x) = (A'.prod A').op g (ff ∘ x) :=
    fun g x => Prod.ext (hf g (Prod.fst ∘ x)) (hf g (Prod.snd ∘ x))
  have hstab_img {R : SetRel α α} (hR : IsStableRel {p : α × α | (f p.1, f p.2) ∈ σ'} R) :
      IsStableRel σ' (ff '' R) := by
    rintro b₁ b₂ b₁' b₂' ⟨⟨a₁, a₂⟩, ha, hfa⟩ hb₁ hb₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfa
    obtain ⟨a₁', rfl⟩ := hsurj b₁'
    obtain ⟨a₂', rfl⟩ := hsurj b₂'
    exact ⟨(a₁', a₂'), hR a₁ a₂ a₁' a₂' ha hb₁ hb₂, rfl⟩
  have hpre_img {R : SetRel α α} (hR : IsStableRel {p : α × α | (f p.1, f p.2) ∈ σ'} R) :
      ff ⁻¹' (ff '' R) = R := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image ff R)
    rintro ⟨a₁', a₂'⟩ ⟨⟨a₁, a₂⟩, ha, hfa⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj hfa
    have h1' : (f a₁, f a₁') ∈ σ' := by
      rw [h1]
      exact hσ'.1.1.refl (f a₁')
    have h2' : (f a₂, f a₂') ∈ σ' := by
      rw [h2]
      exact hσ'.1.1.refl (f a₂')
    exact hR a₁ a₂ a₁' a₂' ha h1' h2'
  refine ⟨⟨⟨fun a => hσ'.1.1.refl (f a), fun h => hσ'.1.1.symm h,
      fun h₁ h₂ => hσ'.1.1.trans h₁ h₂⟩, hσ'.1.2.preimage ff hff⟩, ?_, ?_⟩
  · intro huniv
    apply hσ'.2.1
    refine Set.eq_univ_of_forall fun ⟨b₁, b₂⟩ => ?_
    obtain ⟨a₁, rfl⟩ := hsurj b₁
    obtain ⟨a₂, rfl⟩ := hsurj b₂
    exact Set.eq_univ_iff_forall.mp huniv (a₁, a₂)
  · intro S T hS hT hSs hTs heq
    have heq' : σ' = (ff '' S) ∩ (ff '' T) := by
      ext ⟨b₁, b₂⟩
      obtain ⟨a₁, rfl⟩ := hsurj b₁
      obtain ⟨a₂, rfl⟩ := hsurj b₂
      have hmS : (f a₁, f a₂) ∈ ff '' S ↔ (a₁, a₂) ∈ S :=
        Set.ext_iff.mp (hpre_img hSs) (a₁, a₂)
      have hmT : (f a₁, f a₂) ∈ ff '' T ↔ (a₁, a₂) ∈ T :=
        Set.ext_iff.mp (hpre_img hTs) (a₁, a₂)
      rw [Set.mem_inter_iff, hmS, hmT, ← Set.mem_inter_iff, ← heq]
      rfl
    rcases hσ'.2.2 (ff '' S) (ff '' T) (hS.image ff hff) (hT.image ff hff)
      (hstab_img hSs) (hstab_img hTs) heq' with h | h
    · left
      change ff ⁻¹' σ' = S
      rw [h, hpre_img hSs]
    · right
      change ff ⁻¹' σ' = T
      rw [h, hpre_img hTs]

end

/-! ### Boundary and non-vacuity witnesses (non-public) -/

private example {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) (B C : Set α)
    (hns : ¬ A.IsSubalg B) :
    ¬ A.IsGlobalStrongSubalg B ∅ ∧ ¬ A.IsGlobalStrongSubalg ∅ B ∧
    ¬ A.IsGlobalStrongSubalg B C ∧ ¬ A.IsGlobalStrongSubalg C B :=
  ⟨fun h => Set.not_nonempty_empty h.nonempty_right,
   fun h => Set.not_nonempty_empty h.nonempty_left,
   fun h => hns h.isSubalg_left,
   fun h => hns h.isSubalg_right⟩

private example :
    let A : IdemAlg (wnuSig 3) (ZMod 3) :=
      wnuAlg 3 (fun x => x 0 - x 1 + x 2) (fun a => sub_add_cancel a a)
    ¬ A.IsSubalg ({0, 1} : Set (ZMod 3)) ∧
    ¬ A.IsGlobalStrongSubalg ({0, 1} : Set (ZMod 3)) ({0, 1} : Set (ZMod 3)) := by
  intro A
  have hns : ¬ A.IsSubalg ({0, 1} : Set (ZMod 3)) := fun h => by
    have hm := h 3 (wnuOp 3) ![0, 1, 0] (fun i => by fin_cases i <;> decide)
    exact (show ¬ ((2 : ZMod 3) = 0 ∨ (2 : ZMod 3) = 1) by decide) hm
  exact ⟨hns, fun h => hns h.isSubalg_left⟩

private example {sig : AlgSig.{w}} {α : Type u} [Subsingleton α]
    (A : IdemAlg sig α) (B C : Set α) (σ : SetRel α α) :
    ¬ A.IsGlobalStrongStep B C ∧ ¬ A.IsIrredCong σ :=
  ⟨fun ⟨_, ⟨c, hc⟩, ⟨_, hne⟩, _⟩ => hne fun b _ => Subsingleton.elim c b ▸ hc,
   fun ⟨hσ, hne, _⟩ => hne <|
     Set.eq_univ_of_forall fun ⟨a, b⟩ => Subsingleton.elim a b ▸ hσ.1.refl a⟩

private example :
    let A : IdemAlg (wnuSig 3) (ZMod 2) :=
      wnuAlg 3 (fun x => x 0 + x 1 + x 2) (fun a => by fin_cases a <;> rfl)
    A.IsIrredCong SetRel.id ∧
    A.IsDividingCong SetRel.id Set.univ ∧
    A.IsDividingStep SetRel.id Set.univ {0} ∧
    A.IsMultiDividing (fun _ => True) Set.univ {0} := by
  intro A
  have hstrict : ∀ S : SetRel (ZMod 2) (ZMod 2), (A.prod A).IsSubalg S → SetRel.id ⊂ S →
      S = Set.univ := fun S hS hss => by
    obtain ⟨⟨u, v⟩, huvS, huv⟩ := Set.exists_of_ssubset hss
    have hvu : (v, u) ∈ S := by
      have hm := hS 3 (wnuOp 3) ![(u, u), (v, v), (u, v)]
        (fun i => by fin_cases i <;> [exact hss.subset rfl; exact hss.subset rfl; exact huvS])
      have heq : (A.prod A).op (wnuOp 3) ![(u, u), (v, v), (u, v)] = (v, u) := by
        fin_cases u <;> fin_cases v <;> decide
      exact heq ▸ hm
    refine Set.eq_univ_of_forall fun ⟨x, y⟩ => ?_
    by_cases hxy : x = y
    · exact hss.subset hxy
    · have huv' : u ≠ v := huv
      have : (x, y) = (u, v) ∨ (x, y) = (v, u) := by
        fin_cases x <;> fin_cases y <;> fin_cases u <;> fin_cases v <;>
          first | exact (hxy rfl).elim | exact (huv' rfl).elim | decide
      exact this.elim (fun e => e ▸ huvS) (fun e => e ▸ hvu)
  have hneU : (SetRel.id : SetRel (ZMod 2) (ZMod 2)) ≠ Set.univ := fun h =>
    (show (0 : ZMod 2) ≠ 1 by decide) (Set.eq_univ_iff_forall.mp h (0, 1))
  have hirr : A.IsIrredCong SetRel.id := ⟨isCong_id A, hneU, fun S T hS hT _ _ heq => by
    by_contra h
    push Not at h
    have hSu := hstrict S hS (Set.ssubset_iff_subset_ne.mpr ⟨heq ▸ Set.inter_subset_left, h.1⟩)
    have hTu := hstrict T hT (Set.ssubset_iff_subset_ne.mpr ⟨heq ▸ Set.inter_subset_right, h.2⟩)
    exact hneU (by rw [heq, hSu, hTu, Set.inter_self])⟩
  have hU : A.IsSubalg (Set.univ : Set (ZMod 2)) := isSubalg_univ A
  have hσU := (isCong_id A).restrict hU
  have hqFree : hσU.quotAlg.IsAbsFree := isAbsFree_of_surjHom
    (fun a : ZMod 2 => Quotient.mk hσU.setoid ⟨a, trivial⟩)
    (fun g x => (hσU.quotAlg_op_mk g fun i => ⟨x i, trivial⟩).symm)
    (fun q => Quotient.inductionOn q fun ⟨a, _⟩ => ⟨a, rfl⟩)
    (isAbsFree_of_addCommGroup_sum fun x => (Fin.sum_univ_three x).symm)
  have hdiv : A.IsDividingCong SetRel.id Set.univ :=
    ⟨hirr, fun _ _ S hS => hstrict S hS.1 hS.2.2 ▸ trivial,
      ⟨0, trivial, 1, trivial, fun h => (show (0 : ZMod 2) ≠ 1 by decide) h⟩, hU, hσU,
      fun S hne hnu ⟨t, ht⟩ => hqFree S hne hnu ⟨2, t, ht⟩,
      fun S hne hnu hc => hqFree S hne hnu hc.1⟩
  refine ⟨hirr, hdiv, ⟨hdiv, 0, trivial, Set.ext fun a => by
      simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_univ, true_and, SetRel.mem_id,
        eq_comm]⟩,
    hU, 0, trivial, {SetRel.id}, fun σ hσ => ⟨trivial, (Finset.mem_singleton.mp hσ) ▸ hdiv⟩,
    Set.ext fun a => by
      simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_univ, true_and,
        Finset.mem_singleton, forall_eq, SetRel.mem_id, eq_comm]⟩

private example :
    let A : IdemAlg (wnuSig 2) Bool := wnuAlg 2 (fun x => x 0 && x 1) Bool.and_self
    A.IsGlobalStrongStep Set.univ {false} ∧ A.IsGlobalStrongSubalg Set.univ {false} := by
  intro A
  have hba : A.IsBinAbsorbing {false} :=
    ⟨wnuTerm 2, isSubalg_singleton A false, isSubalg_univ A, Set.subset_univ _, fun x j _ hx => by
      fin_cases j
      · rw [eval_wnuTerm, wnuAlg_op, hx 1 (by decide), Bool.and_false]; rfl
      · rw [eval_wnuTerm, wnuAlg_op, hx 0 (by decide), Bool.false_and]; rfl⟩
  have hss : ({false} : Set Bool) ⊂ Set.univ := Set.ssubset_univ_iff.mpr fun h =>
    Bool.noConfusion (show true = false from Set.eq_univ_iff_forall.mp h true)
  have hs : A.IsGlobalStrongStep Set.univ {false} :=
    ⟨isSubalg_univ A, ⟨false, rfl⟩, hss, isSubalg_singleton A false,
      Or.inl (hba.preimage Subtype.val fun _ _ => rfl)⟩
  exact ⟨hs, .step hs (.refl ⟨false, rfl⟩ (isSubalg_singleton A false))⟩

end Cslib.Logic.Polymorphism.IdemAlg
