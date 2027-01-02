/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.Absorption
public import CslibFrontier.Logics.Polymorphism.Bridge
public import CslibFrontier.Logics.Polymorphism.StrongSubalg.Basic

import CslibFrontier.Logics.Polymorphism.FourTypes
import CslibFrontier.Logics.Polymorphism.StrongSubalg.Intersection

/-!
# Global Strong Subalgebras, Dividing Congruences, and Propagation

This module establishes the coarse-type (binary absorbing, central, simultaneous binary absorbing
and central, dividing, and parametric multi-dividing) theory of global strong subalgebras for
idempotent algebras `IdemAlg sig α` over an arbitrary positive-arity signature `sig`:

* **Intersection and dichotomy:** `nonempty_inter_of_binAbs_central`,
  `isDividingStep_inter_strong`, `isGlobalStrongSubalg_inter_right`,
  `isGlobalStrongSubalg_inter_sInter`, `isMultiDividing_isGlobalStrongSubalg`, and
  `disjoint_globalStrongStep_dichotomy`.
* **Ubiquity and factorization:** `exists_globalStrongStep_of_two_le_card` and
  `isDividingStep_image_of_surjHom_or_bridge`.
* **Homomorphism and subdirect-product propagation:** `isGlobalStrongSubalg_image_of_surjHom`,
  `isGlobalStrongSubalg_preimage_of_surjHom`, `isDividingStep_preimage_of_surjHom`,
  `isMultiDividing_image_of_surjHom`, `isGlobalStrongSubalg_inter_subdirectPi`, and
  `isMultiDividing_inter_subdirectPi`.
* **Projected absorption and centrality:** `proj_inter_isAbsorbingInBy` (requiring a shared
  `k`-ary absorbing term), `proj_inter_isAbsorbing` (finite index, arbitrary per-coordinate
  absorbing terms), and `proj_inter_isCentralSubalg` (finite index and finite carriers), each with
  explicit surjectivity of `R` at the projected coordinate `i₀`.
* **Linkedness preservation:** `inter_multiDividing_nonempty_of_rectClosure`.

Core definitions (`IsStableRel`, `IsIrredCong`, `irredCongCover`, `IsSFree`, `bridgeDiag`,
`IsDividingCong`, `IsDividingStep`, `IsGlobalStrongStep`, `IsGlobalStrongSubalg`, and
`IsMultiDividing`) live in `CslibFrontier.Logics.Polymorphism.StrongSubalg.Basic` and are
re-exported here. Internal proof submodules (`Chain` and `Intersection`) are imported privately.
Typed linear vs. polynomially complete dividing congruences are outside the scope of this module.

## Provenance

Independent universal-algebraic formulation motivated by global strong subalgebras, dividing
congruences, and propagation in finite-domain CSP dichotomy proofs. Background universal-algebraic
and polymorphism notions follow [Barto and Kozik][BartoKozik2012],
[Barto, Krokhin, and Willard][BartoKrokhinWillard2017], and
[Burris and Sankappanavar][BurrisSankappanavar1981].

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.nonempty_inter_of_binAbs_central`
* `Cslib.Logic.Polymorphism.IdemAlg.isDividingStep_inter_strong`
* `Cslib.Logic.Polymorphism.IdemAlg.isGlobalStrongSubalg_inter_right`
* `Cslib.Logic.Polymorphism.IdemAlg.isGlobalStrongSubalg_inter_sInter`
* `Cslib.Logic.Polymorphism.IdemAlg.exists_globalStrongStep_of_two_le_card`
* `Cslib.Logic.Polymorphism.IdemAlg.isDividingStep_image_of_surjHom_or_bridge`
* `Cslib.Logic.Polymorphism.IdemAlg.isGlobalStrongSubalg_image_of_surjHom`
* `Cslib.Logic.Polymorphism.IdemAlg.isGlobalStrongSubalg_preimage_of_surjHom`
* `Cslib.Logic.Polymorphism.IdemAlg.isDividingStep_preimage_of_surjHom`
* `Cslib.Logic.Polymorphism.IdemAlg.isMultiDividing_isGlobalStrongSubalg`
* `Cslib.Logic.Polymorphism.IdemAlg.isMultiDividing_image_of_surjHom`
* `Cslib.Logic.Polymorphism.IdemAlg.isGlobalStrongSubalg_inter_subdirectPi`
* `Cslib.Logic.Polymorphism.IdemAlg.isMultiDividing_inter_subdirectPi`
* `Cslib.Logic.Polymorphism.IdemAlg.proj_inter_isAbsorbingInBy`
* `Cslib.Logic.Polymorphism.IdemAlg.proj_inter_isAbsorbing`
* `Cslib.Logic.Polymorphism.IdemAlg.proj_inter_isCentralSubalg`
* `Cslib.Logic.Polymorphism.IdemAlg.disjoint_globalStrongStep_dichotomy`
* `Cslib.Logic.Polymorphism.IdemAlg.inter_multiDividing_nonempty_of_rectClosure`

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

/-! ### Preimage propagation -/

/-- Pulling back a global strong step along a surjective homomorphism preserves strong steps. -/
private theorem isGlobalStrongStep_preimage_of_surjHom {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    {A : IdemAlg sig α} {A' : IdemAlg sig β} (f : α → β)
    (hf : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → α),
      f (A.op g x) = A'.op g (f ∘ x))
    (hsurj : Function.Surjective f) {B' C' : Set β} (hstep : A'.IsGlobalStrongStep B' C') :
    A.IsGlobalStrongStep (f ⁻¹' B') (f ⁻¹' C') := by
  obtain ⟨hB', hC'ne, hC'ss, hC', hkind⟩ := hstep
  have hB : A.IsSubalg (f ⁻¹' B') := hB'.preimage f hf
  let fB : (f ⁻¹' B') → B' := fun x => ⟨f x.val, x.property⟩
  have hfB : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → (f ⁻¹' B')),
      fB (hB.subtypeAlg.op g x) = hB'.subtypeAlg.op g (fB ∘ x) :=
    fun g x => Subtype.ext (hf g (Subtype.val ∘ x))
  refine ⟨hB, hC'ne.preimage hsurj, Set.ssubset_iff_subset_ne.mpr
      ⟨Set.preimage_mono hC'ss.subset, fun heq => hC'ss.ne (hsurj.preimage_injective heq)⟩,
    hC'.preimage f hf, ?_⟩
  rcases hkind with hba | hc | ⟨D', hD'ne, hD'sub, hD'ba, hD'c⟩ | ⟨σ', hdivc', b₀, hb₀, hC'eq⟩
  · exact Or.inl (hba.preimage fB hfB)
  · exact Or.inr (Or.inl (hc.preimage fB hfB))
  · refine Or.inr (Or.inr (Or.inl ⟨fB ⁻¹' D', ?_, Set.preimage_mono hD'sub,
      hD'ba.preimage fB hfB, hD'c.preimage fB hfB⟩))
    obtain ⟨⟨b', hb'⟩, hd'⟩ := hD'ne
    obtain ⟨b, rfl⟩ := hsurj b'
    exact ⟨⟨b, hb'⟩, hd'⟩
  · obtain ⟨a₀, rfl⟩ := hsurj b₀
    exact Or.inr (Or.inr (Or.inr ⟨{p : α × α | (f p.1, f p.2) ∈ σ'},
      isDividingCong_preimage_of_surjHom f hf hsurj hdivc', a₀, hb₀,
      Set.ext fun a => by simp only [Set.mem_preimage, hC'eq, Set.mem_ofPred_eq]⟩))

public section

/-- Preimage of a global strong chain under a surjective homomorphism (no finiteness needed). -/
theorem isGlobalStrongSubalg_preimage_of_surjHom {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    {A : IdemAlg sig α} {A' : IdemAlg sig β}
    (f : α → β)
    (hf : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → α),
      f (A.op g x) = A'.op g (f ∘ x))
    (hsurj : Function.Surjective f)
    {B' C' : Set β} (hBC' : A'.IsGlobalStrongSubalg B' C') :
    A.IsGlobalStrongSubalg (f ⁻¹' B') (f ⁻¹' C') := by
  induction hBC' with
  | refl hne hB' =>
    obtain ⟨b, hb⟩ := hne
    obtain ⟨a, rfl⟩ := hsurj b
    exact .refl ⟨a, hb⟩ (hB'.preimage f hf)
  | step hs _ ih => exact .step (isGlobalStrongStep_preimage_of_surjHom f hf hsurj hs) ih

/-- Preimage of a dividing step under a surjective homomorphism (no finiteness needed). -/
theorem isDividingStep_preimage_of_surjHom {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    {A : IdemAlg sig α} {A' : IdemAlg sig β}
    (f : α → β)
    (hf : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → α),
      f (A.op g x) = A'.op g (f ∘ x))
    (hsurj : Function.Surjective f)
    {σ' : SetRel β β} {B' C' : Set β} (hstep : A'.IsDividingStep σ' B' C') :
    A.IsDividingStep {p : α × α | (f p.1, f p.2) ∈ σ'} (f ⁻¹' B') (f ⁻¹' C') := by
  obtain ⟨hdiv, b₀, hb₀, rfl⟩ := hstep
  obtain ⟨a₀, rfl⟩ := hsurj b₀
  exact ⟨isDividingCong_preimage_of_surjHom f hf hsurj hdiv, a₀, hb₀, rfl⟩

end

/-! ### Intersection and dichotomy -/

public section

/-- If `B` and `C` are intersecting global strong subalgebras of a finite Taylor algebra `A`,
every nonempty subalgebra of `B` that is both binary absorbing and central in `B` meets `C`. -/
theorem nonempty_inter_of_binAbs_central {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) {B C : Set α}
    (hB : A.IsGlobalStrongSubalg Set.univ B) (hC : A.IsGlobalStrongSubalg Set.univ C)
    (hne : (B ∩ C).Nonempty) (hBsub : A.IsSubalg B) {G : Set B}
    (hGne : G.Nonempty) (hGba : hBsub.subtypeAlg.IsBinAbsorbing G)
    (hGc : hBsub.subtypeAlg.IsCentralSubalg G) :
    ∃ b ∈ G, b.val ∈ C := by
  obtain ⟨k, ω₁, hB'⟩ := hB.exists_chain
  obtain ⟨l, ω₂, hC'⟩ := hC.exists_chain
  exact (inter_chain_binAbs_central_and_dividing ht hB' hC' hne).1
    hBsub G hGne hGba hGc

/-- Intersecting a dividing step `C <_D(σ) B` with a global strong subalgebra `D` yields either
`B ∩ D` or a dividing step along the same congruence `σ` (whenever `C ∩ D` is nonempty). -/
theorem isDividingStep_inter_strong {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) {σ : SetRel α α} {B C D : Set α}
    (hB : A.IsGlobalStrongSubalg Set.univ B) (hD : A.IsGlobalStrongSubalg Set.univ D)
    (hstep : A.IsDividingStep σ B C) (hne : (C ∩ D).Nonempty) :
    C ∩ D = B ∩ D ∨ A.IsDividingStep σ (B ∩ D) (C ∩ D) := by
  have ⟨hdiv, a₀, _, hC⟩ := hstep
  have ⟨hirr, hcov, ⟨a₁, ha₁, a₂, ha₂, ha12⟩, hBsub, hσB, hBAF, hCF⟩ := hdiv
  obtain ⟨c₀, hc₀C, hc₀D⟩ := hne
  have hc₀ := (Set.ext_iff.mp hC c₀).mp hc₀C
  obtain ⟨k, ω₁, hB'⟩ := hB.exists_chain
  obtain ⟨l, ω₂, hD'⟩ := hD.exists_chain
  have hCD_eq : C ∩ D = {a ∈ B ∩ D | (c₀, a) ∈ σ} := Set.ext fun a =>
    ⟨fun ⟨haC, haD⟩ =>
        let ha := (Set.ext_iff.mp hC a).mp haC
        ⟨⟨ha.1, haD⟩, hirr.1.1.trans (hirr.1.1.symm hc₀.2) ha.2⟩,
     fun ⟨⟨haB, haD⟩, hca⟩ =>
        ⟨(Set.ext_iff.mp hC a).mpr ⟨haB, hirr.1.1.trans hc₀.2 hca⟩, haD⟩⟩
  rcases (inter_chain_binAbs_central_and_dividing ht hB' hD' ⟨c₀, hc₀.1, hc₀D⟩).2 σ hdiv
    with hsur | hsub
  · right
    have hBDsub : A.IsSubalg (B ∩ D) := hBsub.inter hD.isSubalg_right
    have hσBD := hirr.1.restrict hBDsub
    let e : Quotient hσBD.setoid ≃ Quotient hσB.setoid :=
      Equiv.ofBijective
        (Quotient.lift (fun x : ↥(B ∩ D) => Quotient.mk hσB.setoid ⟨x.val, x.property.1⟩)
          fun _ _ h => Quotient.sound h)
        ⟨fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun _ _ h =>
            Quotient.sound (Quotient.exact (s := hσB.setoid) h),
         Quotient.ind fun b => let ⟨x, hxBD, hbx⟩ := hsur b.val b.property
            ⟨Quotient.mk hσBD.setoid ⟨x, hxBD⟩, Quotient.sound (hirr.1.1.symm hbx)⟩⟩
    have he : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → Quotient hσBD.setoid),
        e (hσBD.quotAlg.op g x) = hσB.quotAlg.op g (e ∘ x) :=
      fun g x => hσBD.quotAlg_lift_hom hσB (fun x : ↥(B ∩ D) => (⟨x.val, x.property.1⟩ : B))
        (fun _ _ => rfl) (fun _ _ h => h) g x
    have hBAF' := hBAF.of_surjHom e.symm (equiv_symm_hom e he) e.symm.surjective
    have hCF' := hCF.of_surjHom e.symm (equiv_symm_hom e he) e.symm.surjective
    obtain ⟨x₁, hx₁, h1⟩ := hsur a₁ ha₁
    obtain ⟨x₂, hx₂, h2⟩ := hsur a₂ ha₂
    exact ⟨⟨hirr, fun ⟨_, _⟩ ⟨hx, hy⟩ => hcov ⟨hx.1, hy.1⟩,
      ⟨x₁, hx₁, x₂, hx₂, fun h12 => ha12
        (hirr.1.1.trans h1 (hirr.1.1.trans h12 (hirr.1.1.symm h2)))⟩,
      hBDsub, hσBD, hBAF', hCF'⟩, c₀, ⟨hc₀.1, hc₀D⟩, hCD_eq⟩
  · left
    rw [hCD_eq]
    exact Set.ext fun _ =>
      ⟨fun hx => hx.1, fun hx => ⟨hx, hsub ⟨hB'.rel_of_mem hc₀.1 hx.1, hD'.rel_of_mem hc₀D hx.2⟩⟩⟩

end

/-- Intersecting any global strong step `B → C` (with `B, D ≪ A`) with `D` yields either
`B ∩ D` or a global strong step `B ∩ D → C ∩ D` whenever `C ∩ D` is nonempty. -/
theorem isGlobalStrongStep_inter_strong {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) {B C D : Set α}
    (hB : A.IsGlobalStrongSubalg Set.univ B) (hD : A.IsGlobalStrongSubalg Set.univ D)
    (hstep : A.IsGlobalStrongStep B C) (hne : (C ∩ D).Nonempty) :
    C ∩ D = B ∩ D ∨ A.IsGlobalStrongStep (B ∩ D) (C ∩ D) := by
  obtain ⟨hBsub, _, hCss, hCsub, hkind⟩ := hstep
  by_cases heq : C ∩ D = B ∩ D
  · exact Or.inl heq
  have hBDsub : A.IsSubalg (B ∩ D) := hBsub.inter hD.isSubalg_right
  have hss : C ∩ D ⊂ B ∩ D :=
    Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_inter_left D hCss.subset, heq⟩
  have hCDsub : A.IsSubalg (C ∩ D) := hCsub.inter hD.isSubalg_right
  let ι : ↥(B ∩ D) → B := fun x => ⟨x.val, x.property.1⟩
  have hpre : (ι ⁻¹' (Subtype.val ⁻¹' C) : Set ↥(B ∩ D)) = Subtype.val ⁻¹' (C ∩ D) :=
    Set.ext fun x => ⟨fun hx => ⟨hx, x.property.2⟩, And.left⟩
  rcases hkind with hba | hc | ⟨G, hGne, hGsub, hGba, hGc⟩ | ⟨σ, hdiv⟩
  · exact Or.inr ⟨hBDsub, hne, hss, hCDsub, Or.inl (hpre ▸ hba.preimage ι fun _ _ => rfl)⟩
  · exact Or.inr ⟨hBDsub, hne, hss, hCDsub, Or.inr (Or.inl (hpre ▸ hc.preimage ι fun _ _ => rfl))⟩
  · obtain ⟨b, hbG, hbD⟩ := nonempty_inter_of_binAbs_central ht hB hD
      (hne.mono (Set.inter_subset_inter_left D hCss.subset)) hBsub hGne hGba hGc
    exact Or.inr ⟨hBDsub, hne, hss, hCDsub, Or.inr (Or.inr (Or.inl
      ⟨ι ⁻¹' G, ⟨⟨b.val, b.property, hbD⟩, hbG⟩, fun x hx => ⟨hGsub hx, x.property.2⟩,
        hGba.preimage ι fun _ _ => rfl, hGc.preimage ι fun _ _ => rfl⟩))⟩
  · exact (isDividingStep_inter_strong ht hB hD hdiv hne).imp id
      IsDividingStep.toGlobalStrongStep

public section

/-- The nonempty intersection of two global strong subalgebras `B` and `D` of a finite Taylor
algebra `A` is a global strong subalgebra of `D` (relative to `A`). -/
theorem isGlobalStrongSubalg_inter_right {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) {B D : Set α}
    (hB : A.IsGlobalStrongSubalg Set.univ B) (hD : A.IsGlobalStrongSubalg Set.univ D)
    (hne : (B ∩ D).Nonempty) :
    A.IsGlobalStrongSubalg D (B ∩ D) := by
  have haux : ∀ {U B : Set α}, A.IsGlobalStrongSubalg U B →
      A.IsGlobalStrongSubalg Set.univ U → (B ∩ D).Nonempty →
      A.IsGlobalStrongSubalg (U ∩ D) (B ∩ D) := by
    intro U B hUB
    induction hUB with
    | refl _ hsub =>
      exact fun _ hne' => .refl hne' (hsub.inter hD.isSubalg_right)
    | @step U U₁ _ hstep hrest ih =>
      intro hU hne'
      have hU₁ : A.IsGlobalStrongSubalg Set.univ U₁ :=
        hU.trans (.step hstep (.refl hstep.2.1 hstep.2.2.2.1))
      have htail := ih hU₁ hne'
      have hU₁D_ne : (U₁ ∩ D).Nonempty :=
        hne'.mono (Set.inter_subset_inter_left D hrest.subset)
      rcases isGlobalStrongStep_inter_strong ht hU hD hstep hU₁D_ne with heq | hstep'
      · rwa [heq] at htail
      · exact .step hstep' htail
  have h := haux hB (.refl (hne.mono (Set.subset_univ _)) (isSubalg_univ A)) hne
  rwa [Set.univ_inter] at h

/-- Intersecting a global strong subalgebra `Y` with any family `S` of global strong subalgebras
of a finite Taylor algebra yields a global strong subalgebra whenever the intersection is
nonempty. -/
theorem isGlobalStrongSubalg_inter_sInter {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) {Y : Set α}
    (hY : A.IsGlobalStrongSubalg Set.univ Y) (S : Set (Set α))
    (hs : ∀ D ∈ S, A.IsGlobalStrongSubalg Set.univ D) (hne : (Y ∩ ⋂₀ S).Nonempty) :
    A.IsGlobalStrongSubalg Set.univ (Y ∩ ⋂₀ S) := by
  induction S, Set.toFinite S using Set.Finite.induction_on with
  | empty => rwa [Set.sInter_empty, Set.inter_univ]
  | @insert D S _ _ ih =>
    rw [Set.sInter_insert, Set.inter_left_comm] at hne ⊢
    have h := ih (fun U hU => hs U (Set.mem_insert_of_mem _ hU))
      (hne.mono Set.inter_subset_right)
    exact h.trans (isGlobalStrongSubalg_inter_right ht (hs D (Set.mem_insert_self _ _)) h hne)

end

/-- If `X₁, X₂ ≪^A Set.univ`, a binary-absorbing or central subset `Y₁ ⊆ X₁` and a dividing step
`Y₂` of `X₂` that each meet the other's parent subalgebra must intersect. -/
theorem inter_nonempty_of_binAbs_or_central_dividing {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) {τ : SetRel α α} {X₁ Y₁ X₂ Y₂ : Set α}
    (hX₁s : A.IsGlobalStrongSubalg Set.univ X₁) (hX₂s : A.IsGlobalStrongSubalg Set.univ X₂)
    (hX₁ : A.IsSubalg X₁) (hY₁ : Y₁ ⊆ X₁) (h12 : (Y₁ ∩ X₂).Nonempty) (h21 : (X₁ ∩ Y₂).Nonempty)
    (hbc : hX₁.subtypeAlg.IsBinAbsorbing (Subtype.val ⁻¹' Y₁) ∨
      hX₁.subtypeAlg.IsCentralSubalg (Subtype.val ⁻¹' Y₁))
    (hdiv : A.IsDividingStep τ X₂ Y₂) : (Y₁ ∩ Y₂).Nonempty := by
  obtain ⟨u, hu1, hu2⟩ := h12
  rcases isDividingStep_inter_strong ht hX₂s hX₁s hdiv (Set.inter_comm _ _ ▸ h21) with
    heq | ⟨⟨⟨hτ, _⟩, _, _, hX₂₁, hτ', hBAF, hCF⟩, a₀, ha₀, hY₂eq⟩
  · exact ⟨u, hu1, ((Set.ext_iff.mp heq u).mpr ⟨hu2, hY₁ hu1⟩).1⟩
  · let f₁ : ↥(X₂ ∩ X₁) → X₁ := fun x => ⟨x.val, x.property.2⟩
    let q : ↥(X₂ ∩ X₁) → Quotient hτ'.setoid := Quotient.mk hτ'.setoid
    have hq : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → ↥(X₂ ∩ X₁)),
        q (hX₂₁.subtypeAlg.op g x) = hτ'.quotAlg.op g (q ∘ x) :=
      fun g x => (hτ'.quotAlg_op_mk g x).symm
    have hne : (q '' (f₁ ⁻¹' (Subtype.val ⁻¹' Y₁))).Nonempty :=
      ⟨q ⟨u, hu2, hY₁ hu1⟩, ⟨u, hu2, hY₁ hu1⟩, hu1, rfl⟩
    have huniv : q '' (f₁ ⁻¹' (Subtype.val ⁻¹' Y₁)) = Set.univ := hbc.elim
      (fun h => by_contra fun hn => hBAF _ hne hn
        (isBinAbsorbing_image_of_surjHom q hq Quotient.mk_surjective
          (h.preimage f₁ fun _ _ => rfl)))
      (fun h => by_contra fun hn => hCF _ hne hn
        (isCentralSubalg_image_of_surjHom q hq Quotient.mk_surjective
          (h.preimage f₁ fun _ _ => rfl)))
    obtain ⟨x, hxG, hxq⟩ := Set.eq_univ_iff_forall.mp huniv (q ⟨a₀, ha₀⟩)
    exact ⟨x.val, hxG, ((Set.ext_iff.mp hY₂eq x.val).mpr
      ⟨x.property, hτ.1.symm (Quotient.exact (s := hτ'.setoid) hxq)⟩).1⟩

/-- Pairwise disjoint, cross-intersecting global strong steps from global strong subalgebras
`B₁, B₂ ≪^A Set.univ` share the same coarse type (both binary absorbing, both central, or both
dividing). -/
theorem disjoint_globalStrongStep_kind {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) {B₁ C₁ B₂ C₂ : Set α}
    (hB₁ : A.IsGlobalStrongSubalg Set.univ B₁) (hB₂ : A.IsGlobalStrongSubalg Set.univ B₂)
    (hs₁ : A.IsGlobalStrongStep B₁ C₁) (hs₂ : A.IsGlobalStrongStep B₂ C₂)
    (h12 : (C₁ ∩ B₂).Nonempty) (h21 : (B₁ ∩ C₂).Nonempty) (hdisj : C₁ ∩ C₂ = ∅) :
    (∃ hB₁s : A.IsSubalg B₁, hB₁s.subtypeAlg.IsBinAbsorbing (Subtype.val ⁻¹' C₁)) ∧
    (∃ hB₂s : A.IsSubalg B₂, hB₂s.subtypeAlg.IsBinAbsorbing (Subtype.val ⁻¹' C₂)) ∨
    (∃ hB₁s : A.IsSubalg B₁, hB₁s.subtypeAlg.IsCentralSubalg (Subtype.val ⁻¹' C₁)) ∧
    (∃ hB₂s : A.IsSubalg B₂, hB₂s.subtypeAlg.IsCentralSubalg (Subtype.val ⁻¹' C₂)) ∨
    (∃ σ₁ : SetRel α α, A.IsDividingStep σ₁ B₁ C₁) ∧
    (∃ σ₂ : SetRel α α, A.IsDividingStep σ₂ B₂ C₂) := by
  have hshrink {X Y W : Set α} (hXs : A.IsGlobalStrongSubalg Set.univ X)
      (hWs : A.IsGlobalStrongSubalg Set.univ W) (hX : A.IsSubalg X) (hYX : Y ⊆ X)
      (hYW : (Y ∩ W).Nonempty) {D : Set X} (hDne : D.Nonempty) (hDsub : D ⊆ Subtype.val ⁻¹' Y)
      (hDba : hX.subtypeAlg.IsBinAbsorbing D) (hDc : hX.subtypeAlg.IsCentralSubalg D) :
      (Subtype.val '' D ∩ W).Nonempty ∧ Subtype.val '' D ⊆ Y ∧
        hX.subtypeAlg.IsBinAbsorbing (Subtype.val ⁻¹' (Subtype.val '' D)) ∧
        hX.subtypeAlg.IsCentralSubalg (Subtype.val ⁻¹' (Subtype.val '' D)) := by
    obtain ⟨g, hgD, hgW⟩ := nonempty_inter_of_binAbs_central ht hXs hWs
      (hYW.mono (Set.inter_subset_inter_left W hYX)) hX hDne hDba hDc
    rw [Set.preimage_image_eq D Subtype.val_injective]
    exact ⟨⟨g.val, ⟨g, hgD, rfl⟩, hgW⟩, fun _ ⟨x, hx, he⟩ => he ▸ hDsub hx, hDba, hDc⟩
  have hno_s {X₁ Y₁ X₂ Y₂ : Set α} (hX₁s : A.IsGlobalStrongSubalg Set.univ X₁)
      (hX₂s : A.IsGlobalStrongSubalg Set.univ X₂) (hs₁' : A.IsGlobalStrongStep X₁ Y₁)
      (hs₂' : A.IsGlobalStrongStep X₂ Y₂) (h12' : (Y₁ ∩ X₂).Nonempty) (h21' : (X₁ ∩ Y₂).Nonempty)
      (hd : Y₁ ∩ Y₂ = ∅) {D : Set X₁} (hDne : D.Nonempty) (hDsub : D ⊆ Subtype.val ⁻¹' Y₁)
      (hDba : hs₁'.1.subtypeAlg.IsBinAbsorbing D)
      (hDc : hs₁'.1.subtypeAlg.IsCentralSubalg D) : False := by
    obtain ⟨hD12, hDY, hba', hc'⟩ :=
      hshrink hX₁s hX₂s hs₁'.1 hs₁'.2.2.1.subset h12' hDne hDsub hDba hDc
    have hDX := hDY.trans hs₁'.2.2.1.subset
    have hhit {Z : Set α} (hZ : Z ⊆ Y₂) (h : (Subtype.val '' D ∩ Z).Nonempty) : False :=
      h.elim fun _ hx => hd.subset ⟨hDY hx.1, hZ hx.2⟩
    rcases hs₂'.2.2.2.2 with hba₂ | hc₂ | ⟨D₂, hn₂, hs₂'', hb₂, hc₂⟩ | ⟨_, hdiv₂⟩
    · exact hhit .rfl (Set.inter_comm _ _ ▸ inter_nonempty_of_binAbs_central hs₂'.1 hs₁'.1
        hs₂'.2.2.1.subset hDX (Set.inter_comm _ _ ▸ h21') (Set.inter_comm _ _ ▸ hD12) hba₂ hc')
    · exact hhit .rfl (inter_nonempty_of_binAbs_central hs₁'.1 hs₂'.1 hDX hs₂'.2.2.1.subset
        hD12 h21' hba' hc₂)
    · obtain ⟨hD21, hD₂Y, _, hc₂'⟩ := hshrink hX₂s hX₁s hs₂'.1 hs₂'.2.2.1.subset
        (Set.inter_comm _ _ ▸ h21') hn₂ hs₂'' hb₂ hc₂
      exact hhit hD₂Y (inter_nonempty_of_binAbs_central hs₁'.1 hs₂'.1 hDX
        (hD₂Y.trans hs₂'.2.2.1.subset) hD12 (Set.inter_comm _ _ ▸ hD21) hba' hc₂')
    · exact hhit .rfl (inter_nonempty_of_binAbs_or_central_dividing ht hX₁s hX₂s hs₁'.1 hDX
        hD12 h21' (Or.inl hba') hdiv₂)
  have hnot (h : (C₁ ∩ C₂).Nonempty) : False := h.elim fun _ hx => hdisj.subset hx
  have hnot' (h : (C₂ ∩ C₁).Nonempty) : False := h.elim fun _ hx => hdisj.subset ⟨hx.2, hx.1⟩
  have ⟨hss₁, hss₂⟩ := And.intro hs₁.2.2.1.subset hs₂.2.2.1.subset
  have ⟨h21s, h12s, hdisjs⟩ : (C₂ ∩ B₁).Nonempty ∧ (B₂ ∩ C₁).Nonempty ∧ C₂ ∩ C₁ = ∅ :=
    ⟨Set.inter_comm _ _ ▸ h21, Set.inter_comm _ _ ▸ h12, Set.inter_comm _ _ ▸ hdisj⟩
  rcases hs₁.2.2.2.2 with h₁ | h₁ | ⟨D₁, hn₁, hs₁', hb₁, hc₁⟩ | ⟨_, h₁⟩
  · rcases hs₂.2.2.2.2 with h₂ | h₂ | ⟨D₂, hn₂, hs₂', hb₂, hc₂⟩ | ⟨_, h₂⟩
    · exact Or.inl ⟨⟨hs₁.1, h₁⟩, ⟨hs₂.1, h₂⟩⟩
    · exact (hnot <| inter_nonempty_of_binAbs_central hs₁.1 hs₂.1 hss₁ hss₂ h12 h21 h₁ h₂).elim
    · exact (hno_s hB₂ hB₁ hs₂ hs₁ h21s h12s hdisjs hn₂ hs₂' hb₂ hc₂).elim
    · exact (hnot <| inter_nonempty_of_binAbs_or_central_dividing ht hB₁ hB₂ hs₁.1 hss₁ h12 h21
        (Or.inl h₁) h₂).elim
  · rcases hs₂.2.2.2.2 with h₂ | h₂ | ⟨D₂, hn₂, hs₂', hb₂, hc₂⟩ | ⟨_, h₂⟩
    · exact (hnot' <| inter_nonempty_of_binAbs_central hs₂.1 hs₁.1 hss₂ hss₁ h21s h12s h₂ h₁).elim
    · exact Or.inr (Or.inl ⟨⟨hs₁.1, h₁⟩, ⟨hs₂.1, h₂⟩⟩)
    · exact (hno_s hB₂ hB₁ hs₂ hs₁ h21s h12s hdisjs hn₂ hs₂' hb₂ hc₂).elim
    · exact (hnot <| inter_nonempty_of_binAbs_or_central_dividing ht hB₁ hB₂ hs₁.1 hss₁ h12 h21
        (Or.inr h₁) h₂).elim
  · exact (hno_s hB₁ hB₂ hs₁ hs₂ h12 h21 hdisj hn₁ hs₁' hb₁ hc₁).elim
  · rcases hs₂.2.2.2.2 with h₂ | h₂ | ⟨D₂, hn₂, hs₂', hb₂, hc₂⟩ | ⟨_, h₂⟩
    · exact (hnot' <| inter_nonempty_of_binAbs_or_central_dividing ht hB₂ hB₁ hs₂.1 hss₂ h21s h12s
        (Or.inl h₂) h₁).elim
    · exact (hnot' <| inter_nonempty_of_binAbs_or_central_dividing ht hB₂ hB₁ hs₂.1 hss₂ h21s h12s
        (Or.inr h₂) h₁).elim
    · exact (hno_s hB₂ hB₁ hs₂ hs₁ h21s h12s hdisjs hn₂ hs₂' hb₂ hc₂).elim
    · exact Or.inr (Or.inr ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩)

public section

/-- Pairwise disjoint minimal global strong steps must share the same coarse type (both BA, both
central, or both dividing), and any two dividing steps carry a congruence bridge `δ` with
`bridgeDiag δ = σ₁.comp σ₂`. -/
theorem disjoint_globalStrongStep_dichotomy {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) {B₁ C₁ B₂ C₂ : Set α}
    (hB₁ : A.IsGlobalStrongSubalg Set.univ B₁) (hB₂ : A.IsGlobalStrongSubalg Set.univ B₂)
    (hs₁ : A.IsGlobalStrongStep B₁ C₁) (hs₂ : A.IsGlobalStrongStep B₂ C₂)
    (h12 : (C₁ ∩ B₂).Nonempty) (h21 : (B₁ ∩ C₂).Nonempty) (hdisj : C₁ ∩ C₂ = ∅) :
    ((∃ hB₁s : A.IsSubalg B₁, hB₁s.subtypeAlg.IsBinAbsorbing (Subtype.val ⁻¹' C₁)) ∧
     (∃ hB₂s : A.IsSubalg B₂, hB₂s.subtypeAlg.IsBinAbsorbing (Subtype.val ⁻¹' C₂)) ∨
     (∃ hB₁s : A.IsSubalg B₁, hB₁s.subtypeAlg.IsCentralSubalg (Subtype.val ⁻¹' C₁)) ∧
     (∃ hB₂s : A.IsSubalg B₂, hB₂s.subtypeAlg.IsCentralSubalg (Subtype.val ⁻¹' C₂)) ∨
     (∃ σ₁ : SetRel α α, A.IsDividingStep σ₁ B₁ C₁) ∧
     (∃ σ₂ : SetRel α α, A.IsDividingStep σ₂ B₂ C₂)) ∧
    ∀ σ₁ σ₂ : SetRel α α, A.IsDividingStep σ₁ B₁ C₁ → A.IsDividingStep σ₂ B₂ C₂ →
      ∃ δ : SetRel (α × α) (α × α), IsCongBridge A A σ₁ σ₂ δ ∧ bridgeDiag δ = σ₁.comp σ₂ := by
  refine ⟨disjoint_globalStrongStep_kind ht hB₁ hB₂ hs₁ hs₂ h12 h21 hdisj,
    fun σ₁ σ₂ hdiv₁ hdiv₂ => ?_⟩
  obtain ⟨_, ω₁, hch₁⟩ := hB₁.exists_chain
  obtain ⟨_, ω₂, hch₂⟩ := hB₂.exists_chain
  have hsub {k₁ k₂ : ℕ} {ω₁' ω₂' τ₁ τ₂ : SetRel α α} {U₁ V₁ U₂ V₂ : Set α}
      (hc₁ : IsGlobalStrongChain A k₁ ω₁' Set.univ U₁)
      (hc₂ : IsGlobalStrongChain A k₂ ω₂' Set.univ U₂)
      (hd₁ : A.IsDividingStep τ₁ U₁ V₁) (hd₂ : A.IsDividingStep τ₂ U₂ V₂)
      (h21' : (U₁ ∩ V₂).Nonempty) (hd : V₁ ∩ V₂ = ∅) : ω₁' ∩ (ω₂' ∩ τ₂) ⊆ τ₁ :=
    ((inter_chain_binAbs_central_and_dividing ht hc₁ (.stepDiv hc₂ hd₂) h21').2 τ₁ hd₁.1)
      |>.resolve_left fun hcov =>
      let ⟨_, a₁, ha₁, hV₁⟩ := hd₁
      let ⟨x, ⟨hx1, hx2⟩, hax⟩ := hcov a₁ ha₁
      hd.subset ⟨hV₁.symm ▸ ⟨hx1, hax⟩, hx2⟩
  have heq : (ω₁ ∩ ω₂) ∩ σ₁ = (ω₁ ∩ ω₂) ∩ σ₂ := Set.Subset.antisymm
    (fun _ ⟨⟨h1, h2⟩, hs⟩ => ⟨⟨h1, h2⟩, hsub hch₂ hch₁ hdiv₂ hdiv₁
      (Set.inter_comm _ _ ▸ h12) (Set.inter_comm _ _ ▸ hdisj) ⟨h2, h1, hs⟩⟩)
    (fun _ ⟨⟨h1, h2⟩, hs⟩ => ⟨⟨h1, h2⟩, hsub hch₁ hch₂ hdiv₁ hdiv₂ h21 hdisj ⟨h1, h2, hs⟩⟩)
  obtain ⟨u, hu1, hu2⟩ := h12
  obtain ⟨v, hv1, hv2⟩ := h21
  obtain ⟨⟨⟨hσ₁, _⟩, _⟩, _, _, hC₁eq⟩ := hdiv₁
  refine exists_bridge_of_cong_inter_eq (hch₁.isCong_omega.inter hch₂.isCong_omega) hσ₁
    hdiv₂.1.1.1 heq ⟨u, v,
      ⟨hch₁.rel_of_mem (hs₁.2.2.1.subset hu1) hv1, hch₂.rel_of_mem hu2 (hs₂.2.2.1.subset hv2)⟩,
      fun huv => hdisj.subset ⟨hC₁eq.symm ▸ ⟨hv1,
        hσ₁.1.trans ((Set.ext_iff.mp hC₁eq u).mp hu1).2 huv⟩, hv2⟩⟩

end

/-! ### Center pushing, full left-linkedness, and factorization -/

/-- If a subdirect binary subalgebra `R` meeting `B₁ ×ˢ B₂` (with `B₁, B₂ ≪ A`) has an element
`c : β` hitting every `σ`-class of `B₁` (where `B₁/σ` is BAF and CF), then such an element can be
chosen inside `B₂`. -/
theorem exists_rightCenter_mem_of_strong {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    [Finite α] [Finite β] {A : IdemAlg sig α} {B : IdemAlg sig β}
    (htA : A.HasTaylorTerm) (htB : B.HasTaylorTerm)
    {R : SetRel α β} (hR : (A.prod B).IsSubalg R) (hsd : IsSubdirect R)
    {B₁ : Set α} {B₂ : Set β}
    (hB₁ : A.IsGlobalStrongSubalg Set.univ B₁) (hB₂ : B.IsGlobalStrongSubalg Set.univ B₂)
    (hne : (R ∩ (B₁ ×ˢ B₂)).Nonempty) {σ : SetRel α α} (hσ : A.IsCong σ)
    (hBAF : (hσ.restrict hB₁.isSubalg_right).quotAlg.IsBinAbsFree)
    (hCF : (hσ.restrict hB₁.isSubalg_right).quotAlg.IsCentralFree)
    (hc : ∃ c : β, ∀ a ∈ B₁, ∃ a' ∈ B₁, (a, a') ∈ σ ∧ (a', c) ∈ R) :
    ∃ c ∈ B₂, ∀ a ∈ B₁, ∃ a' ∈ B₁, (a, a') ∈ σ ∧ (a', c) ∈ R := by
  have hB₁s := hB₁.isSubalg_right
  let hσB₁ := hσ.restrict hB₁s
  obtain ⟨⟨a₀, c₁⟩, _, ha₀, hc₁⟩ := hne
  have : Nonempty (Quotient hσB₁.setoid) := ⟨Quotient.mk hσB₁.setoid ⟨a₀, ha₀⟩⟩
  let D : Set β := {b : β | ∃ a ∈ B₁, (a, b) ∈ R}
  have hD : B.IsSubalg D := fun _ g y hy => by
    choose x hxB₁ hxR using hy
    exact ⟨A.op g x, hB₁s.op_mem g x hxB₁, hR.op_mem g (fun i => (x i, y i)) hxR⟩
  let R' : SetRel (Quotient hσB₁.setoid) D :=
    {p | ∃ (a : α) (ha : a ∈ B₁), Quotient.mk hσB₁.setoid ⟨a, ha⟩ = p.1 ∧ (a, p.2.val) ∈ R}
  have hR' : (hσB₁.quotAlg.prod hD.subtypeAlg).IsSubalg R' := fun _ g x hx => by
    choose a ha hqa haR using hx
    refine ⟨A.op g a, hB₁s.op_mem g a ha, ?_, hR.op_mem g (fun i => (a i, (x i).2.val)) haR⟩
    exact (hσB₁.quotAlg_op_mk g fun i => ⟨a i, ha i⟩).symm.trans
      (congrArg (hσB₁.quotAlg.op g) (funext hqa))
  have hsd' : IsSubdirect R' :=
    ⟨fun q => Quotient.inductionOn q fun a =>
        let ⟨b, hab⟩ := hsd.1 a.val
        ⟨⟨b, a.val, a.property, hab⟩, a.val, a.property, rfl, hab⟩,
     fun ⟨b, a, ha, hab⟩ => ⟨Quotient.mk hσB₁.setoid ⟨a, ha⟩, a, ha, rfl, hab⟩⟩
  obtain ⟨c₀, hc₀⟩ := hc
  obtain ⟨a₀', ha₀', _, ha₀'c₀⟩ := hc₀ a₀ ha₀
  have hc₀D : c₀ ∈ D := ⟨a₀', ha₀', ha₀'c₀⟩
  have hto_c₀ : ∀ q : Quotient hσB₁.setoid, (q, (⟨c₀, hc₀D⟩ : D)) ∈ R' := fun q =>
    Quotient.inductionOn q fun a => by
      obtain ⟨a', ha', haa', ha'c₀⟩ := hc₀ a.val a.property
      exact ⟨a', ha', Quotient.sound (hσ.1.symm haa'), ha'c₀⟩
  have hlink' : linkedRel R' = Set.univ :=
    Set.eq_univ_of_forall fun ⟨q₁, q₂⟩ => ⟨1, q₁, rfl, ⟨c₀, hc₀D⟩, hto_c₀ q₁, hto_c₀ q₂⟩
  obtain ⟨_, hCba, hCc⟩ := isBinAbs_central_rightCenter_of_linked
    (hasTaylorTerm_quotient (htA.subtype hB₁s) hσB₁) hBAF hCF hR' hsd' hlink'
  let π₁ : R → α := fun p => p.val.1
  let π₂ : R → β := fun p => p.val.2
  have hR₀ := isGlobalStrongSubalg_preimage_of_surjHom (A := hR.subtypeAlg) (A' := A)
    π₁ (fun _ _ => rfl) (fun a => let ⟨b, hb⟩ := hsd.1 a; ⟨⟨(a, b), hb⟩, rfl⟩) hB₁
  have hR₂ := isGlobalStrongSubalg_preimage_of_surjHom (A := hR.subtypeAlg) (A' := B)
    π₂ (fun _ _ => rfl) (fun b => let ⟨a, ha⟩ := hsd.2 b; ⟨⟨(a, b), ha⟩, rfl⟩) hB₂
  let ψ : ↥(π₁ ⁻¹' B₁) → D := fun p => ⟨p.val.val.2, p.val.val.1, p.property, p.val.property⟩
  let G : Set ↥(π₁ ⁻¹' B₁) := ψ ⁻¹' {d : D | ∀ q : Quotient hσB₁.setoid, (q, d) ∈ R'}
  have hGne : G.Nonempty := ⟨⟨⟨(a₀', c₀), ha₀'c₀⟩, ha₀'⟩, hto_c₀⟩
  obtain ⟨p, hpG, hpB₂⟩ := nonempty_inter_of_binAbs_central ((htA.prod htB).subtype hR)
    hR₀ hR₂ ⟨⟨(a₀, c₁), ‹(a₀, c₁) ∈ R›⟩, ha₀, hc₁⟩ hR₀.isSubalg_right hGne
    (hCba.preimage ψ fun _ _ => rfl) (hCc.preimage ψ fun _ _ => rfl)
  refine ⟨p.val.val.2, hpB₂, fun a ha => ?_⟩
  obtain ⟨a', ha', hq, ha'c⟩ := hpG (Quotient.mk hσB₁.setoid ⟨a, ha⟩)
  exact ⟨a', ha', hσ.1.symm (Quotient.exact (s := hσB₁.setoid) hq), ha'c⟩

/-- If the `σ`-quotient left-projection of a subdirect binary subalgebra `R` (meeting `B₁ ×ˢ B₂`,
with `B₁/σ` BAF and CF) is totally linked, some `c ∈ B₂` hits every `σ`-class of `B₁` via `R`. -/
theorem exists_rightCenter_quot_of_linked {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    [Finite α] [Finite β] {A : IdemAlg sig α} {B : IdemAlg sig β}
    (htA : A.HasTaylorTerm) (htB : B.HasTaylorTerm)
    {R : SetRel α β} (hR : (A.prod B).IsSubalg R) (hsd : IsSubdirect R)
    {B₁ : Set α} {B₂ : Set β}
    (hB₁ : A.IsGlobalStrongSubalg Set.univ B₁) (hB₂ : B.IsGlobalStrongSubalg Set.univ B₂)
    (hne : (R ∩ (B₁ ×ˢ B₂)).Nonempty) {σ : SetRel α α} (hσ : A.IsCong σ)
    (hBAF : (hσ.restrict hB₁.isSubalg_right).quotAlg.IsBinAbsFree)
    (hCF : (hσ.restrict hB₁.isSubalg_right).quotAlg.IsCentralFree)
    (hpair : ∀ a₁ ∈ B₁, ∀ a₂ ∈ B₁, ∃ x₁ ∈ B₁, ∃ x₂ ∈ B₁, ∃ b : β,
      (a₁, x₁) ∈ σ ∧ (a₂, x₂) ∈ σ ∧ (x₁, b) ∈ R ∧ (x₂, b) ∈ R) :
    ∃ c ∈ B₂, ∀ a ∈ B₁, ∃ a' ∈ B₁, (a, a') ∈ σ ∧ (a', c) ∈ R := by
  have hB₁s := hB₁.isSubalg_right
  let hσB₁ := hσ.restrict hB₁s
  let q : B₁ → Quotient hσB₁.setoid := Quotient.mk hσB₁.setoid
  have ⟨⟨a₀, _⟩, _, ha₀, _⟩ := hne
  have : Nonempty (Quotient hσB₁.setoid) := ⟨q ⟨a₀, ha₀⟩⟩
  let S : SetRel (Quotient hσB₁.setoid) β := {p | ∃ a : B₁, q a = p.1 ∧ (a.val, p.2) ∈ R}
  have hS1 : ∀ u : Quotient hσB₁.setoid, ∃ b : β, (u, b) ∈ S :=
    Quotient.ind fun a => let ⟨b, hb⟩ := hsd.1 a.val; ⟨b, a, rfl, hb⟩
  have hlinkS : linkedRel S = Set.univ := Set.eq_univ_of_forall fun ⟨u₁, u₂⟩ =>
    Quotient.inductionOn₂ u₁ u₂ fun a₁ a₂ => by
      obtain ⟨x₁, hx₁, x₂, hx₂, b, hσ₁, hσ₂, h1, h2⟩ := hpair a₁.val a₁.property a₂.val a₂.property
      exact ⟨1, q a₁, rfl, b, ⟨⟨x₁, hx₁⟩, Quotient.sound (hσ.1.symm hσ₁), h1⟩,
        ⟨⟨x₂, hx₂⟩, Quotient.sound (hσ.1.symm hσ₂), h2⟩⟩
  obtain ⟨c₀, hc₀⟩ := exists_rightCenter_of_linked
    (hasTaylorTerm_quotient (htA.subtype hB₁s) hσB₁) hBAF hCF (isSubalg_quotLeft hB₁s hσB₁ hR)
    hS1 hlinkS
  exact exists_rightCenter_mem_of_strong htA htB hR hsd hB₁ hB₂ hne hσ hBAF hCF
    ⟨c₀, fun a ha =>
      let ⟨a', hq, ha'c⟩ := hc₀ (q ⟨a, ha⟩)
      ⟨a'.val, a'.property, hσ.1.symm (Quotient.exact (s := hσB₁.setoid) hq), ha'c⟩⟩

/-- Doubling step for `relPow (R.comp R.inv)`: if `relPow (R.comp R.inv) (2 * n)` is full on
`B₁/σ`, then `relPow (R.comp R.inv) n` is already full on `B₁/σ`. -/
theorem relPow_comp_inv_quot_univ_of_double {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    [Finite α] {A : IdemAlg sig α} {B : IdemAlg sig β}
    (htA : A.HasTaylorTerm) {R : SetRel α β} (hR : (A.prod B).IsSubalg R) (hsd : IsSubdirect R)
    {B₁ : Set α} (hB₁ : A.IsGlobalStrongSubalg Set.univ B₁) {σ : SetRel α α} (hσ : A.IsCong σ)
    (hBAF : (hσ.restrict hB₁.isSubalg_right).quotAlg.IsBinAbsFree)
    (hCF : (hσ.restrict hB₁.isSubalg_right).quotAlg.IsCentralFree)
    {n : ℕ}
    (h2n : ∀ a₁ ∈ B₁, ∀ a₂ ∈ B₁, ∃ x₁ ∈ B₁, ∃ x₂ ∈ B₁,
      (a₁, x₁) ∈ σ ∧ (a₂, x₂) ∈ σ ∧ (x₁, x₂) ∈ relPow (R.comp R.inv) (2 * n)) :
    ∀ a₁ ∈ B₁, ∀ a₂ ∈ B₁, ∃ x₁ ∈ B₁, ∃ x₂ ∈ B₁,
      (a₁, x₁) ∈ σ ∧ (a₂, x₂) ∈ σ ∧ (x₁, x₂) ∈ relPow (R.comp R.inv) n := by
  obtain ⟨a₀, ha₀⟩ := hB₁.nonempty_right
  let T : SetRel α α := relPow (R.comp R.inv) n
  have hrefl_T : ∀ a : α, (a, a) ∈ T := fun a =>
    relPow_mono_of_refl (R := R.comp R.inv) (fun x => let ⟨b, hb⟩ := hsd.1 x; ⟨b, hb, hb⟩)
      (Nat.zero_le n) rfl
  have hsymm_T : T.inv = T := inv_relPow (by rw [SetRel.inv_comp, SetRel.inv_inv]) n
  have hT : (A.prod A).IsSubalg T := isSubalg_relPow (isSubalg_comp hR (isSubalg_inv hR)) n
  obtain ⟨c, hcB₁, hc⟩ := exists_rightCenter_quot_of_linked htA htA hT
    ⟨fun a => ⟨a, hrefl_T a⟩, fun a => ⟨a, hrefl_T a⟩⟩ hB₁ hB₁
    ⟨(a₀, a₀), hrefl_T a₀, ha₀, ha₀⟩ hσ hBAF hCF fun a₁ ha₁ a₂ ha₂ => by
      obtain ⟨x₁, hx₁, x₂, hx₂, hσ₁, hσ₂, hrel⟩ := h2n a₁ ha₁ a₂ ha₂
      obtain ⟨z, hx₁z, hzx₂⟩ : (x₁, x₂) ∈ T.comp T := by rwa [two_mul, ← relPow_add] at hrel
      exact ⟨x₁, hx₁, x₂, hx₂, z, hσ₁, hσ₂, hx₁z, by rwa [← hsymm_T]⟩
  exact quotPair_univ_of_center htA hB₁.isSubalg_right hσ hT
    (fun a ha => ⟨a, ha, hrefl_T a⟩) hBAF hCF hcB₁
    fun a ha => let ⟨a', ha', haa', ha'c⟩ := hc a ha
      ⟨c, hcB₁, a', ha', hσ.1.refl c, haa', hsymm_T.subset ha'c⟩

/-- If `linkedRel R` covers all of `(B₁/σ)²` for a subdirect relation `R` meeting `B₁ ×ˢ B₂` (with
`B₁, B₂` globally strong and `B₁/σ` BAF and CF), then `linkedRel (R ∩ (B₁ ×ˢ B₂))` already covers
all of `(B₁/σ)²`. -/
theorem linkedRel_inter_quot_univ {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    [Finite α] [Finite β] {A : IdemAlg sig α} {B : IdemAlg sig β}
    (htA : A.HasTaylorTerm) (htB : B.HasTaylorTerm)
    {R : SetRel α β} (hR : (A.prod B).IsSubalg R) (hsd : IsSubdirect R)
    {B₁ : Set α} {B₂ : Set β}
    (hB₁ : A.IsGlobalStrongSubalg Set.univ B₁) (hB₂ : B.IsGlobalStrongSubalg Set.univ B₂)
    (hne : (R ∩ (B₁ ×ˢ B₂)).Nonempty) {σ : SetRel α α} (hσ : A.IsCong σ)
    (hBAF : (hσ.restrict hB₁.isSubalg_right).quotAlg.IsBinAbsFree)
    (hCF : (hσ.restrict hB₁.isSubalg_right).quotAlg.IsCentralFree)
    (hfull : ∀ a₁ ∈ B₁, ∀ a₂ ∈ B₁, ∃ x₁ ∈ B₁, ∃ x₂ ∈ B₁,
      (a₁, x₁) ∈ σ ∧ (a₂, x₂) ∈ σ ∧ (x₁, x₂) ∈ linkedRel R) :
    ∀ a₁ ∈ B₁, ∀ a₂ ∈ B₁, ∃ x₁ ∈ B₁, ∃ x₂ ∈ B₁,
      (a₁, x₁) ∈ σ ∧ (a₂, x₂) ∈ σ ∧ (x₁, x₂) ∈ linkedRel (R ∩ (B₁ ×ˢ B₂)) := by
  have hrefl_RR : ∀ a : α, (a, a) ∈ R.comp R.inv := fun a => let ⟨b, hb⟩ := hsd.1 a; ⟨b, hb, hb⟩
  choose x₁ hx₁ x₂ hx₂ hσ₁ hσ₂ m hm using fun p : B₁ × B₁ =>
    hfull p.1.val p.1.property p.2.val p.2.property
  let _ : Fintype (B₁ × B₁) := Fintype.ofFinite _
  let N : ℕ := Finset.univ.sup m
  have hfull_2N : ∀ a₁ ∈ B₁, ∀ a₂ ∈ B₁, ∃ x₁ ∈ B₁, ∃ x₂ ∈ B₁,
      (a₁, x₁) ∈ σ ∧ (a₂, x₂) ∈ σ ∧ (x₁, x₂) ∈ relPow (R.comp R.inv) (2 ^ N) := fun a₁ h1 a₂ h2 =>
    let p : B₁ × B₁ := (⟨a₁, h1⟩, ⟨a₂, h2⟩)
    ⟨x₁ p, hx₁ p, x₂ p, hx₂ p, hσ₁ p, hσ₂ p, relPow_mono_of_refl hrefl_RR
      ((Finset.le_sup (Finset.mem_univ p)).trans Nat.lt_two_pow_self.le) (hm p)⟩
  have hdesc : ∀ k : ℕ,
      (∀ a₁ ∈ B₁, ∀ a₂ ∈ B₁, ∃ x₁ ∈ B₁, ∃ x₂ ∈ B₁,
        (a₁, x₁) ∈ σ ∧ (a₂, x₂) ∈ σ ∧ (x₁, x₂) ∈ relPow (R.comp R.inv) (2 ^ k)) →
      ∀ a₁ ∈ B₁, ∀ a₂ ∈ B₁, ∃ x₁ ∈ B₁, ∃ x₂ ∈ B₁,
        (a₁, x₁) ∈ σ ∧ (a₂, x₂) ∈ σ ∧ (x₁, x₂) ∈ relPow (R.comp R.inv) 1 := fun k => by
    induction k with
    | zero => exact id
    | succ k ih =>
      intro hk
      exact ih (relPow_comp_inv_quot_univ_of_double htA hR hsd hB₁ hσ hBAF hCF
        (by rwa [← pow_succ']))
  have h1 := hdesc N hfull_2N
  obtain ⟨c, hcB₂, hc⟩ := exists_rightCenter_quot_of_linked htA htB hR hsd hB₁ hB₂ hne hσ hBAF hCF
    fun a₁ ha₁ a₂ ha₂ =>
      let ⟨x₁, hx₁, x₂, hx₂, hσ₁, hσ₂, _, rfl, b, hx₁b, hbx₂⟩ := h1 a₁ ha₁ a₂ ha₂
      ⟨x₁, hx₁, x₂, hx₂, b, hσ₁, hσ₂, hx₁b, hbx₂⟩
  intro a₁ ha₁ a₂ ha₂
  obtain ⟨x₁, hx₁, hσ₁, hx₁c⟩ := hc a₁ ha₁
  obtain ⟨x₂, hx₂, hσ₂, hx₂c⟩ := hc a₂ ha₂
  exact ⟨x₁, hx₁, x₂, hx₂, hσ₁, hσ₂, 1, x₁, rfl, c, ⟨hx₁c, hx₁, hcB₂⟩, ⟨hx₂c, hx₂, hcB₂⟩⟩

/-- Congruence cut-or-triviality lemma: if a congruence `δ` fails to cover `(B/σ)²` for a dividing
congruence `σ` of `B` (reached by a chain with dividing-congruence meet `ω`), then `δ ∩ ω ⊆ σ` and
the join congruence `linkedRel (δ.comp (σ ∩ ω))` also intersects `ω` in `σ ∩ ω`. -/
theorem cong_join_inter_omega_of_not_quot_univ {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) {k : ℕ} {ω σ δ : SetRel α α} {B : Set α}
    (hB : IsGlobalStrongChain A k ω Set.univ B) (hσ : A.IsDividingCong σ B) (hδ : A.IsCong δ)
    (hnot : ¬ ∀ a₁ ∈ B, ∀ a₂ ∈ B, ∃ x₁ ∈ B, ∃ x₂ ∈ B,
      (a₁, x₁) ∈ σ ∧ (a₂, x₂) ∈ σ ∧ (x₁, x₂) ∈ δ) :
    δ ∩ ω ⊆ σ ∧ linkedRel (δ.comp (σ ∩ ω)) ∩ ω = σ ∩ ω := by
  have hω := hB.isCong_omega
  have hBgs := hB.toGlobalStrongSubalg
  have ⟨hirr, _, ⟨s₁, hs₁, s₂, hs₂, hsep⟩, hBsub, _, hBAF, hCF⟩ := hσ
  have hσc := hirr.1
  let C : Set α := {a ∈ B | (s₁, a) ∈ σ}
  have hstep : A.IsDividingStep σ B C := ⟨hσ, s₁, hs₁, rfl⟩
  have hCgs : A.IsGlobalStrongSubalg C C :=
    .refl ⟨s₁, hs₁, hσc.1.refl s₁⟩ hstep.toGlobalStrongStep.2.2.2.1
  have hdich {η : SetRel α α} (hη : A.IsCong η) :=
    (selfInter_dividing_dichotomy ht hB hstep hCgs hη).imp
      (fun hcov => quotPair_univ_of_center ht hBsub hσc hη.2
        (fun a ha => ⟨a, ha, hη.1.refl a⟩) hBAF hCF hs₁
        fun b hb => let ⟨d, ⟨hdB, hs₁d⟩, b', hb'B, hdb', hb'b⟩ := hcov b hb
          ⟨d, hdB, b', hb'B, hs₁d, hσc.1.symm hb'b, hdb'⟩)
      id
  have hδω : δ ∩ ω ⊆ σ := (hdich hδ).resolve_left hnot
  let R : SetRel α α := δ.comp (σ ∩ ω)
  have hR : (A.prod A).IsSubalg R := isSubalg_comp hδ.2 (hσc.2.inter hω.2)
  have hRrefl : ∀ a : α, (a, a) ∈ R := fun a => ⟨a, hδ.1.refl a, hσc.1.refl a, hω.1.refl a⟩
  have hsdR : IsSubdirect R := ⟨fun a => ⟨a, hRrefl a⟩, fun a => ⟨a, hRrefl a⟩⟩
  have hLsub : linkedRel R ∩ ω ⊆ σ :=
    (hdich (isCong_linkedRel hR hsdR.1)).resolve_left fun hfull => by
      have hinter := linkedRel_inter_quot_univ ht ht hR hsdR hBgs hBgs
        ⟨(s₁, s₁), hRrefl s₁, hs₁, hs₁⟩ hσc hBAF hCF hfull
      have hRBσ : R ∩ (B ×ˢ B) ⊆ σ := fun ⟨u, v⟩ ⟨⟨w, huw, hwvσ, hwvω⟩, huB, hvB⟩ =>
        hσc.1.trans (hδω ⟨huw, hω.1.trans (hB.rel_of_mem huB hvB) (hω.1.symm hwvω)⟩) hwvσ
      have hpowσ : ∀ m : ℕ, relPow ((R ∩ (B ×ˢ B)).comp (R ∩ (B ×ˢ B)).inv) m ⊆ σ := fun m => by
        induction m with
        | zero => exact fun ⟨a, _⟩ h => SetRel.mem_id.mp h ▸ hσc.1.refl a
        | succ m ih => exact fun ⟨_, _⟩ ⟨_, hab, _, hbd, hcd⟩ =>
            hσc.1.trans (ih hab) (hσc.1.trans (hRBσ hbd) (hσc.1.symm (hRBσ hcd)))
      obtain ⟨x₁, _, x₂, _, hx₁, hx₂, m, hm⟩ := hinter s₁ hs₁ s₂ hs₂
      exact hsep (hσc.1.trans hx₁ (hσc.1.trans (hpowσ m hm) (hσc.1.symm hx₂)))
  exact ⟨hδω, Set.Subset.antisymm (fun _ hp => ⟨hLsub hp, hp.2⟩)
    fun ⟨a, b⟩ ⟨habσ, habω⟩ => ⟨⟨1, a, rfl, b, ⟨a, hδ.1.refl a, habσ, habω⟩, hRrefl b⟩, habω⟩⟩

/-! ### Existence of dividing congruences and forward propagation -/

/-- Every congruence `σ` of `A` not collapsing a global strong subalgebra `B` to a single class,
with `B/σ` BAF and CF, extends to a dividing congruence `δ ⊇ σ` for `B`. -/
theorem exists_dividingCong_of_isCong_ge {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) {σ : SetRel α α} {B : Set α}
    (hB : A.IsGlobalStrongSubalg Set.univ B) (hσ : A.IsCong σ)
    (hsep : ∃ a ∈ B, ∃ b ∈ B, (a, b) ∉ σ)
    (hBAF : (hσ.restrict hB.isSubalg_right).quotAlg.IsBinAbsFree)
    (hCF : (hσ.restrict hB.isSubalg_right).quotAlg.IsCentralFree) :
    ∃ δ : SetRel α α, σ ⊆ δ ∧ A.IsDividingCong δ B := by
  have hBs := hB.isSubalg_right
  obtain ⟨aₛ, haₛ, bₛ, hbₛ, hsepₛ⟩ := hsep
  have h𝒞ne : {δ : SetRel α α | A.IsCong δ ∧ σ ⊆ δ ∧ ¬ B ×ˢ B ⊆ δ}.Nonempty :=
    ⟨σ, hσ, Set.Subset.rfl, fun h => hsepₛ (h ⟨haₛ, hbₛ⟩)⟩
  obtain ⟨δ, ⟨hδ, hσδ, hnot⟩, hmax⟩ := (Set.toFinite _).exists_maximal h𝒞ne
  obtain ⟨⟨a₁, b₁⟩, ⟨ha₁, hb₁⟩, hab₁⟩ := Set.not_subset.mp hnot
  have hneU : δ ≠ Set.univ := fun h => hab₁ (h.symm ▸ trivial)
  let hσB := hσ.restrict hBs
  let hδB := hδ.restrict hBs
  let qδ : B → Quotient hδB.setoid := Quotient.mk hδB.setoid
  let π : Quotient hσB.setoid → Quotient hδB.setoid :=
    Quotient.lift qδ fun _ _ h => Quotient.sound (hσδ h)
  have hπ : ∀ {n} (g : sig.toLanguage.Functions n) (x : Fin n → Quotient hσB.setoid),
      π (hσB.quotAlg.op g x) = hδB.quotAlg.op g (π ∘ x) :=
    fun g x => hσB.quotAlg_lift_hom hδB id (fun _ _ => rfl) (fun _ _ h => hσδ h) g x
  have hπ_surj : Function.Surjective π := Quotient.ind fun a => ⟨Quotient.mk hσB.setoid a, rfl⟩
  have hBAFδ := hBAF.of_surjHom π hπ hπ_surj
  have hCFδ := hCF.of_surjHom π hπ hπ_surj
  have : Nonempty (Quotient hδB.setoid) := ⟨qδ ⟨a₁, ha₁⟩⟩
  have hQ_taylor := hasTaylorTerm_quotient (ht.subtype hBs) hδB
  have hcov_S : ∀ S : SetRel α α, (A.prod A).IsSubalg S → IsStableRel δ S → δ ⊂ S →
      B ×ˢ B ⊆ S := by
    intro S hS hSs hδS
    have hreflS : ∀ a : α, (a, a) ∈ S := fun a => hδS.subset (hδ.1.refl a)
    have hS_link : S ⊆ linkedRel S := fun ⟨a, b⟩ hab => ⟨1, a, rfl, b, hab, hreflS b⟩
    have hlink_cov : B ×ˢ B ⊆ linkedRel S := by_contra fun hnotL =>
      hδS.ne (Set.Subset.antisymm hδS.subset (hS_link.trans
        (hmax ⟨isCong_linkedRel hS fun a => ⟨a, hreflS a⟩,
          hσδ.trans (hδS.subset.trans hS_link), hnotL⟩ (hδS.subset.trans hS_link))))
    have hfull_inter := linkedRel_inter_quot_univ ht ht hS
      ⟨fun a => ⟨a, hreflS a⟩, fun a => ⟨a, hreflS a⟩⟩ hB hB
      ⟨(a₁, a₁), hreflS a₁, ha₁, ha₁⟩ hδ hBAFδ hCFδ
      fun x hx y hy => ⟨x, hx, y, hy, hδ.1.refl x, hδ.1.refl y, hlink_cov ⟨hx, hy⟩⟩
    let S₀ : SetRel (Quotient hδB.setoid) (Quotient hδB.setoid) :=
      {p | ∃ x₁ x₂ : B, qδ x₁ = p.1 ∧ qδ x₂ = p.2 ∧ (x₁.val, x₂.val) ∈ S}
    have hsdS₀ : IsSubdirect S₀ :=
      ⟨Quotient.ind fun a => ⟨qδ a, a, a, rfl, rfl, hreflS a.val⟩,
       Quotient.ind fun a => ⟨qδ a, a, a, rfl, rfl, hreflS a.val⟩⟩
    have hpow_map : ∀ m {x₁ x₂ : α} (hx₁ : x₁ ∈ B) (hx₂ : x₂ ∈ B),
        (x₁, x₂) ∈ relPow ((S ∩ (B ×ˢ B)).comp (S ∩ (B ×ˢ B)).inv) m →
        (qδ ⟨x₁, hx₁⟩, qδ ⟨x₂, hx₂⟩) ∈ relPow (S₀.comp S₀.inv) m := fun m => by
      induction m with
      | zero => exact fun _ _ h => SetRel.mem_id.mp h ▸ rfl
      | succ m ih =>
        rintro x₁ x₃ hx₁ hx₃ ⟨x₂, h12, y, ⟨h2y, hx₂, hy⟩, ⟨h3y, _, _⟩⟩
        exact ⟨qδ ⟨x₂, hx₂⟩, ih hx₁ hx₂ h12, qδ ⟨y, hy⟩,
          ⟨⟨x₂, hx₂⟩, ⟨y, hy⟩, rfl, rfl, h2y⟩, ⟨⟨x₃, hx₃⟩, ⟨y, hy⟩, rfl, rfl, h3y⟩⟩
    have hlinkS₀ : linkedRel S₀ = Set.univ := Set.eq_univ_of_forall fun ⟨u₁, u₂⟩ =>
      Quotient.inductionOn₂ u₁ u₂ fun x y => by
        obtain ⟨x₁, hx₁, y₁, hy₁, hδ₁, hδ₂, m, hm⟩ := hfull_inter x.val x.property y.val y.property
        have h1 : (⟦x⟧ : Quotient hδB.setoid) = qδ ⟨x₁, hx₁⟩ := Quotient.sound hδ₁
        have h2 : (⟦y⟧ : Quotient hδB.setoid) = qδ ⟨y₁, hy₁⟩ := Quotient.sound hδ₂
        exact ⟨m, h1.symm ▸ h2.symm ▸ hpow_map m hx₁ hy₁ hm⟩
    obtain ⟨hRCne, hRCba, _⟩ := isBinAbs_central_rightCenter_of_linked hQ_taylor hBAFδ hCFδ
      (isSubalg_quotPair hBs hδB hS) hsdS₀ hlinkS₀
    have hRCeq := by_contra fun hneU' => hBAFδ _ hRCne hneU' hRCba
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨x₁, y₁, hq₁, hq₂, hxS⟩ :=
      Set.eq_univ_iff_forall.mp hRCeq (qδ ⟨y, hy⟩) (qδ ⟨x, hx⟩)
    exact hSs x₁.val y₁.val x y hxS
      (Quotient.exact (s := hδB.setoid) hq₁) (Quotient.exact (s := hδB.setoid) hq₂)
  refine ⟨δ, hσδ, ⟨hδ, hneU, fun S T hS hT hSs hTs heq => by_contra fun h => ?_⟩,
    fun _ hp S ⟨hS, hSs, hδS⟩ => hcov_S S hS hSs hδS hp,
    ⟨a₁, ha₁, b₁, hb₁, hab₁⟩, hBs, hδB, hBAFδ, hCFδ⟩
  push Not at h
  exact hnot fun p hp => heq.symm ▸
    ⟨hcov_S S hS hSs (Set.ssubset_iff_subset_ne.mpr ⟨heq ▸ Set.inter_subset_left, h.1⟩) hp,
     hcov_S T hT hTs (Set.ssubset_iff_subset_ne.mpr ⟨heq ▸ Set.inter_subset_right, h.2⟩) hp⟩

/-- Pushing forward a dividing congruence `δ''` containing `ker f` along a surjective homomorphism
`f : A → A'` produces a dividing congruence on `f '' B`. -/
theorem isDividingCong_pushforward_of_ker {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    {A : IdemAlg sig α} {A' : IdemAlg sig β} (f : α → β)
    (hf : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → α),
      f (A.op g x) = A'.op g (f ∘ x))
    (hsurj : Function.Surjective f) {δ'' : SetRel α α} {B : Set α}
    (hker : ∀ a₁ a₂ : α, f a₁ = f a₂ → (a₁, a₂) ∈ δ'')
    (hdiv : A.IsDividingCong δ'' B) :
    A'.IsDividingCong
      {q : β × β | ∃ a₁ a₂ : α, f a₁ = q.1 ∧ f a₂ = q.2 ∧ (a₁, a₂) ∈ δ''} (f '' B) := by
  let σ' : SetRel β β := {q | ∃ a₁ a₂ : α, f a₁ = q.1 ∧ f a₂ = q.2 ∧ (a₁, a₂) ∈ δ''}
  obtain ⟨⟨hδ, hneU, hirr⟩, hcov, ⟨a₁, ha₁, a₂, ha₂, hsep⟩, hB, hδB, hBAF, hCF⟩ := hdiv
  let f2 : α × α → β × β := Prod.map f f
  have hf2 : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → α × α),
      f2 ((A.prod A).op g x) = (A'.prod A').op g (f2 ∘ x) :=
    fun g x => Prod.ext (hf g (Prod.fst ∘ x)) (hf g (Prod.snd ∘ x))
  have hmem : ∀ x₁ x₂ : α, (f x₁, f x₂) ∈ σ' ↔ (x₁, x₂) ∈ δ'' := fun x₁ x₂ =>
    ⟨fun ⟨y₁, y₂, h₁, h₂, hy⟩ =>
      hδ.1.trans (hker x₁ y₁ h₁.symm) (hδ.1.trans hy (hker y₂ x₂ h₂)),
     fun hx => ⟨x₁, x₂, rfl, rfl, hx⟩⟩
  have hσ' : A'.IsCong σ' :=
    ⟨⟨fun b =>
        let ⟨x, hx⟩ := hsurj b
        ⟨x, x, hx, hx, hδ.1.refl x⟩,
      fun ⟨x₁, x₂, h₁, h₂, hx⟩ => ⟨x₂, x₁, h₂, h₁, hδ.1.symm hx⟩,
      fun ⟨x₁, x₂, h₁, h₂, h₁₂⟩ ⟨y₂, y₃, h₂', h₃, h₂₃⟩ =>
        ⟨x₁, y₃, h₁, h₃, hδ.1.trans h₁₂ (hδ.1.trans (hker x₂ y₂ (h₂.trans h₂'.symm)) h₂₃)⟩⟩,
     (show σ' = f2 '' δ'' from Set.ext fun ⟨_, _⟩ =>
       ⟨fun ⟨x₁, x₂, h₁, h₂, hx⟩ => ⟨(x₁, x₂), hx, Prod.ext h₁ h₂⟩,
        fun ⟨⟨x₁, x₂⟩, hx, hq⟩ => ⟨x₁, x₂, congrArg Prod.fst hq, congrArg Prod.snd hq, hx⟩⟩) ▸
       hδ.2.image f2 hf2⟩
  have hstab_pre {S' : SetRel β β} (hs : IsStableRel σ' S') : IsStableRel δ'' (f2 ⁻¹' S') :=
    fun x y x' y' hxy hx hy =>
      hs (f x) (f y) (f x') (f y') hxy ((hmem x x').mpr hx) ((hmem y y').mpr hy)
  have heq_of_pre {S' : SetRel β β} (h : δ'' = f2 ⁻¹' S') : σ' = S' := Set.ext fun ⟨b₁, b₂⟩ => by
    obtain ⟨x₁, rfl⟩ := hsurj b₁
    obtain ⟨x₂, rfl⟩ := hsurj b₂
    exact (hmem x₁ x₂).trans (Set.ext_iff.mp h (x₁, x₂))
  have hirr' : A'.IsIrredCong σ' :=
    ⟨hσ',
     fun hU => hneU (Set.eq_univ_of_forall fun ⟨x₁, x₂⟩ =>
       (hmem x₁ x₂).mp (Set.eq_univ_iff_forall.mp hU (f x₁, f x₂))),
     fun S' T' hS' hT' hsS' hsT' hST =>
       (hirr (f2 ⁻¹' S') (f2 ⁻¹' T') (hS'.preimage f2 hf2) (hT'.preimage f2 hf2)
         (hstab_pre hsS') (hstab_pre hsT')
         (Set.ext fun ⟨x₁, x₂⟩ => (hmem x₁ x₂).symm.trans (Set.ext_iff.mp hST (f x₁, f x₂)))).imp
         heq_of_pre heq_of_pre⟩
  have hcov' : (f '' B) ×ˢ (f '' B) ⊆ A'.irredCongCover σ' := by
    intro ⟨b₁, b₂⟩ ⟨⟨x₁, hx₁, hfx₁⟩, ⟨x₂, hx₂, hfx₂⟩⟩ S' ⟨hS', hsS', hss⟩
    subst hfx₁ hfx₂
    have hδss : δ'' ⊂ f2 ⁻¹' S' := Set.ssubset_iff_subset_ne.mpr
      ⟨fun ⟨y₁, y₂⟩ hy => hss.subset ((hmem y₁ y₂).mpr hy), fun heq => hss.ne (heq_of_pre heq)⟩
    exact hcov (show (x₁, x₂) ∈ B ×ˢ B from ⟨hx₁, hx₂⟩)
      (f2 ⁻¹' S') ⟨hS'.preimage f2 hf2, hstab_pre hsS', hδss⟩
  have hfB : A'.IsSubalg (f '' B) := hB.image f hf
  have hσ'B := hσ'.restrict hfB
  let π : Quotient hδB.setoid → Quotient hσ'B.setoid :=
    Quotient.lift (fun x : B => Quotient.mk hσ'B.setoid ⟨f x.val, x.val, x.property, rfl⟩)
      fun x y hxy => Quotient.sound ((hmem x.val y.val).mpr hxy)
  have hπ : ∀ {n} (g : sig.toLanguage.Functions n) (x : Fin n → Quotient hδB.setoid),
      π (hδB.quotAlg.op g x) = hσ'B.quotAlg.op g (π ∘ x) :=
    fun g x => hδB.quotAlg_lift_hom hσ'B (fun x : B => (⟨f x.val, x.val, x.property, rfl⟩ : _))
      (fun g' u => Subtype.ext (hf g' fun i => (u i).val)) (fun x y h => (hmem x.val y.val).mpr h)
      g x
  have hπ_surj : Function.Surjective π := Quotient.ind fun ⟨_, x, hx, hfx⟩ =>
    ⟨Quotient.mk hδB.setoid ⟨x, hx⟩, congrArg (Quotient.mk hσ'B.setoid) (Subtype.ext hfx)⟩
  exact ⟨hirr', hcov',
    ⟨f a₁, ⟨a₁, ha₁, rfl⟩, f a₂, ⟨a₂, ha₂, rfl⟩, fun h => hsep ((hmem a₁ a₂).mp h)⟩,
    hfB, hσ'B, hBAF.of_surjHom π hπ hπ_surj, hCF.of_surjHom π hπ hπ_surj⟩

public section

/-- Every global strong subalgebra `B` of cardinality at least `2` in a finite Taylor algebra `A`
admits a proper nonempty binary absorbing, central, or dividing step. -/
theorem exists_globalStrongStep_of_two_le_card {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) {B : Set α}
    (hB : A.IsGlobalStrongSubalg Set.univ B) (hcard : 2 ≤ B.ncard) :
    ∃ (hBsub : A.IsSubalg B) (C : Set α), C.Nonempty ∧ C ⊂ B ∧
      (hBsub.subtypeAlg.IsBinAbsorbing (Subtype.val ⁻¹' C) ∨
       hBsub.subtypeAlg.IsCentralSubalg (Subtype.val ⁻¹' C) ∨
       ∃ σ : SetRel α α, A.IsDividingStep σ B C) := by
  have hBsub : A.IsSubalg B := hB.isSubalg_right
  have hss_of_ne_univ : ∀ {V : Set B}, V ≠ Set.univ → Subtype.val '' V ⊂ B := fun hneU =>
    Set.ssubset_iff_subset_ne.mpr
      ⟨fun _ ⟨b, _, hb⟩ => hb ▸ b.property, fun heq =>
        hneU (Set.eq_univ_of_forall fun b => by
          obtain ⟨b', hb', hval⟩ := (Set.ext_iff.mp heq b.val).mpr b.property
          exact Subtype.ext hval ▸ hb')⟩
  by_cases hBAF : hBsub.subtypeAlg.IsBinAbsFree
  · by_cases hCF : hBsub.subtypeAlg.IsCentralFree
    · obtain ⟨a, ha, b, hb, hab⟩ :=
        Set.one_lt_ncard_iff_nontrivial.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hcard)
      let hσB := (isCong_id A).restrict hBsub
      obtain ⟨δ, _, hδdiv⟩ := exists_dividingCong_of_isCong_ge ht hB (isCong_id A)
        ⟨a, ha, b, hb, hab⟩
        (hBAF.of_surjHom (Quotient.mk hσB.setoid) (fun g x => (hσB.quotAlg_op_mk g x).symm)
          Quotient.mk_surjective)
        (hCF.of_surjHom (Quotient.mk hσB.setoid) (fun g x => (hσB.quotAlg_op_mk g x).symm)
          Quotient.mk_surjective)
      obtain ⟨a₀, ha₀, _, _, _⟩ := hδdiv.2.2.1
      let C : Set α := {x ∈ B | (a₀, x) ∈ δ}
      have hstep : A.IsDividingStep δ B C := ⟨hδdiv, a₀, ha₀, rfl⟩
      exact ⟨hBsub, C, hstep.toGlobalStrongStep.2.1, hstep.toGlobalStrongStep.2.2.1,
        Or.inr (Or.inr ⟨δ, hstep⟩)⟩
    · unfold IsCentralFree at hCF
      push Not at hCF
      obtain ⟨V, hVne, hVnu, hVc⟩ := hCF
      refine ⟨hBsub, Subtype.val '' V, hVne.image Subtype.val, hss_of_ne_univ hVnu,
        Or.inr (Or.inl ?_)⟩
      rwa [Set.preimage_image_eq V Subtype.val_injective]
  · unfold IsBinAbsFree at hBAF
    push Not at hBAF
    obtain ⟨V, hVne, hVnu, hVba⟩ := hBAF
    refine ⟨hBsub, Subtype.val '' V, hVne.image Subtype.val, hss_of_ne_univ hVnu, Or.inl ?_⟩
    rwa [Set.preimage_image_eq V Subtype.val_injective]

/-- Forward image of a dividing step under a surjective homomorphism: it collapses to `f '' B`,
becomes an S-step, or yields a dividing step along the pushforward of a congruence `δ''` bridged
to `σ` with `ker f ∩ (B ×ˢ B) ⊆ σ`. -/
theorem isDividingStep_image_of_surjHom_or_bridge {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    [Finite α] {A : IdemAlg sig α} {A' : IdemAlg sig β} (ht : A.HasTaylorTerm)
    (f : α → β)
    (hf : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → α),
      f (A.op g x) = A'.op g (f ∘ x))
    (hsurj : Function.Surjective f)
    {σ : SetRel α α} {B C : Set α}
    (hB : A.IsGlobalStrongSubalg Set.univ B) (hstep : A.IsDividingStep σ B C) :
    f '' C = f '' B ∨
    (∃ (hfB : A'.IsSubalg (f '' B)) (D : Set (f '' B)),
      f '' C ⊂ f '' B ∧ D.Nonempty ∧ D ⊆ Subtype.val ⁻¹' (f '' C) ∧
        hfB.subtypeAlg.IsBinAbsorbing D ∧ hfB.subtypeAlg.IsCentralSubalg D) ∨
    ∃ (δ'' : SetRel α α) (σ' : SetRel β β),
      A.IsCong δ'' ∧
      (∀ a₁ a₂ : α, f a₁ = f a₂ → (a₁, a₂) ∈ δ'') ∧
      (∀ a₁ ∈ B, ∀ a₂ ∈ B, f a₁ = f a₂ → (a₁, a₂) ∈ σ) ∧
      (∀ q : β × β, q ∈ σ' ↔ ∃ a₁ a₂ : α, f a₁ = q.1 ∧ f a₂ = q.2 ∧ (a₁, a₂) ∈ δ'') ∧
      A'.IsDividingStep σ' (f '' B) (f '' C) ∧
      ∃ η : SetRel (α × α) (α × α), IsCongBridge A A δ'' σ η := by
  have ⟨hirr, _, ⟨s₁, hs₁, s₂, hs₂, hsep⟩, hBsub, hσB, hBAF, hCF⟩ := hstep.1
  have ⟨a₀, ha₀, hC⟩ := hstep.2
  have hσc := hirr.1
  by_cases hcoll : f '' C = f '' B
  · exact Or.inl hcoll
  let δ : SetRel α α := {p | f p.1 = f p.2}
  by_cases hcov : ∀ a₁ ∈ B, ∀ a₂ ∈ B, ∃ x₁ ∈ B, ∃ x₂ ∈ B,
      (a₁, x₁) ∈ σ ∧ (a₂, x₂) ∈ σ ∧ (x₁, x₂) ∈ δ
  · have hfB : A'.IsSubalg (f '' B) := hBsub.image f hf
    let q : B → Quotient hσB.setoid := Quotient.mk hσB.setoid
    have : Nonempty (Quotient hσB.setoid) := ⟨q ⟨a₀, ha₀⟩⟩
    let R : SetRel (Quotient hσB.setoid) (f '' B) :=
      {p | ∃ a : B, q a = p.1 ∧ (a.val, p.2) ∈ {r : α × (f '' B) | f r.1 = r.2.val}}
    have hR : (hσB.quotAlg.prod hfB.subtypeAlg).IsSubalg R := isSubalg_quotLeft hBsub hσB
      fun _ g x hx => (hf g (Prod.fst ∘ x)).trans (congrArg (A'.op g) (funext hx))
    have hsd : IsSubdirect R :=
      ⟨Quotient.ind fun a => ⟨⟨f a.val, a.val, a.property, rfl⟩, a, rfl, rfl⟩,
       fun ⟨_, a, ha, hfa⟩ => ⟨q ⟨a, ha⟩, ⟨a, ha⟩, rfl, hfa⟩⟩
    have hlink : linkedRel R = Set.univ := Set.eq_univ_of_forall fun ⟨u₁, u₂⟩ =>
      Quotient.inductionOn₂ u₁ u₂ fun a₁ a₂ =>
        let ⟨x₁, hx₁, x₂, hx₂, h1, h2, hfx⟩ := hcov a₁.val a₁.property a₂.val a₂.property
        ⟨1, q a₁, rfl, ⟨f x₁, x₁, hx₁, rfl⟩,
          ⟨⟨x₁, hx₁⟩, Quotient.sound (hσc.1.symm h1), rfl⟩,
          ⟨⟨x₂, hx₂⟩, Quotient.sound (hσc.1.symm h2), hfx.symm⟩⟩
    obtain ⟨hDne, hDba, hDc⟩ := isBinAbs_central_rightCenter_of_linked
      (hasTaylorTerm_quotient (ht.subtype hBsub) hσB) hBAF hCF hR hsd hlink
    exact Or.inr (Or.inl ⟨hfB, {d | ∀ u, (u, d) ∈ R},
      Set.ssubset_iff_subset_ne.mpr ⟨Set.image_mono (hC ▸ fun _ h => h.1), hcoll⟩, hDne,
      fun d hd => let ⟨a, hq, hfa⟩ := hd (q ⟨a₀, ha₀⟩)
        ⟨a.val, hC ▸ ⟨a.property, hσc.1.symm (Quotient.exact (s := hσB.setoid) hq)⟩, hfa⟩,
      hDba, hDc⟩)
  obtain ⟨_, ω, hchain⟩ := hB.exists_chain
  have hω := hchain.isCong_omega
  have hδ : A.IsCong δ :=
    ⟨⟨fun _ => rfl, Eq.symm, Eq.trans⟩,
     fun _ g x hx => (hf g (Prod.fst ∘ x)).trans
       ((congrArg (A'.op g) (funext hx)).trans (hf g (Prod.snd ∘ x)).symm)⟩
  obtain ⟨hδω, hjoin_eq⟩ := cong_join_inter_omega_of_not_quot_univ ht hchain hstep.1 hδ hcov
  let R : SetRel α α := δ.comp (σ ∩ ω)
  let δ' : SetRel α α := linkedRel R
  have hRrefl : ∀ a : α, (a, a) ∈ R := fun a => ⟨a, rfl, hσc.1.refl a, hω.1.refl a⟩
  have hδ' : A.IsCong δ' :=
    isCong_linkedRel (isSubalg_comp hδ.2 (hσc.2.inter hω.2)) fun a => ⟨a, hRrefl a⟩
  have hδ_sub : δ ⊆ δ' := fun ⟨a, b⟩ hab =>
    ⟨1, a, rfl, b, ⟨b, hab, hσc.1.refl b, hω.1.refl b⟩, hRrefl b⟩
  have hσω_sub : σ ∩ ω ⊆ δ' := fun ⟨a, b⟩ h => ⟨1, a, rfl, b, ⟨a, rfl, h⟩, hRrefl b⟩
  have hσδ'_B : ∀ a₁ ∈ B, ∀ a₂ ∈ B, (a₁, a₂) ∈ σ ↔ (a₁, a₂) ∈ δ' := fun a₁ h1 a₂ h2 =>
    ⟨fun h => hσω_sub ⟨h, hchain.rel_of_mem h1 h2⟩,
     fun h => ((Set.ext_iff.mp hjoin_eq (a₁, a₂)).mp ⟨h, hchain.rel_of_mem h1 h2⟩).1⟩
  have hτeq : {p : B × B | (p.1.val, p.2.val) ∈ σ} = {p : B × B | (p.1.val, p.2.val) ∈ δ'} :=
    Set.ext fun ⟨a, b⟩ => hσδ'_B a.val a.property b.val b.property
  obtain ⟨hBAF', hCF'⟩ :=
    (show ∀ {τ₁ τ₂} (h1 : hBsub.subtypeAlg.IsCong τ₁) (h2 : hBsub.subtypeAlg.IsCong τ₂), τ₁ = τ₂ →
        h1.quotAlg.IsBinAbsFree ∧ h1.quotAlg.IsCentralFree →
        h2.quotAlg.IsBinAbsFree ∧ h2.quotAlg.IsCentralFree from by rintro _ _ _ _ rfl h; exact h)
      hσB (hδ'.restrict hBsub) hτeq ⟨hBAF, hCF⟩
  obtain ⟨δ'', hδ'δ'', hdiv''⟩ := exists_dividingCong_of_isCong_ge ht hB hδ'
    ⟨s₁, hs₁, s₂, hs₂, fun h => hsep ((hσδ'_B s₁ hs₁ s₂ hs₂).mpr h)⟩ hBAF' hCF'
  have hδ'' := hdiv''.1.1
  have hker : ∀ a₁ a₂ : α, f a₁ = f a₂ → (a₁, a₂) ∈ δ'' := fun _ _ h => hδ'δ'' (hδ_sub h)
  have hσω_δ'' : σ ∩ ω ⊆ δ'' := hσω_sub.trans hδ'δ''
  obtain ⟨aₛ, haₛ, bₛ, hbₛ, hnab⟩ := hdiv''.2.2.1
  have hδ''ω : δ'' ∩ ω ⊆ σ :=
    (cong_join_inter_omega_of_not_quot_univ ht hchain hstep.1 hδ'' fun h => by
      obtain ⟨x₁, hx₁, x₂, hx₂, h1, h2, h12⟩ := h aₛ haₛ bₛ hbₛ
      exact hnab (hδ''.1.trans (hσω_δ'' ⟨h1, hchain.rel_of_mem haₛ hx₁⟩)
        (hδ''.1.trans h12 (hδ''.1.symm (hσω_δ'' ⟨h2, hchain.rel_of_mem hbₛ hx₂⟩))))).1
  have hω_eq : ω ∩ δ'' = ω ∩ σ := Set.ext fun p =>
    ⟨fun ⟨hw, hd⟩ => ⟨hw, hδ''ω ⟨hd, hw⟩⟩, fun ⟨hw, hs⟩ => ⟨hw, hσω_δ'' ⟨hs, hw⟩⟩⟩
  obtain ⟨η, hη, _⟩ := exists_bridge_of_cong_inter_eq hω hδ'' hσc hω_eq
    ⟨aₛ, bₛ, hchain.rel_of_mem haₛ hbₛ, hnab⟩
  refine Or.inr (Or.inr ⟨δ'',
    {q | ∃ a₁ a₂ : α, f a₁ = q.1 ∧ f a₂ = q.2 ∧ (a₁, a₂) ∈ δ''},
    hδ'', hker, fun _ h1 _ h2 hfe => hδω ⟨hfe, hchain.rel_of_mem h1 h2⟩, fun _ => Iff.rfl,
    ⟨isDividingCong_pushforward_of_ker f hf hsurj hker hdiv'', f a₀, ⟨a₀, ha₀, rfl⟩,
      Set.ext fun _ =>
        ⟨fun ⟨a, haC, hfa⟩ =>
          ⟨⟨a, (hC ▸ haC).1, hfa⟩, a₀, a, rfl, hfa,
            hσω_δ'' ⟨(hC ▸ haC).2, hchain.rel_of_mem ha₀ (hC ▸ haC).1⟩⟩,
         fun ⟨⟨a, haB, hfa⟩, x₁, x₂, hx₁, hx₂, hx12⟩ =>
          ⟨a, hC ▸ ⟨haB, hδ''ω ⟨hδ''.1.trans (hker a₀ x₁ hx₁.symm)
            (hδ''.1.trans hx12 (hker x₂ a (hx₂.trans hfa.symm))),
            hchain.rel_of_mem ha₀ haB⟩⟩, hfa⟩⟩⟩,
    η, hη⟩)

/-- Forward image of a global strong chain `C ≪^A B` (with `B ≪^A Set.univ`) under a surjective
homomorphism. -/
theorem isGlobalStrongSubalg_image_of_surjHom {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    [Finite α] {A : IdemAlg sig α} {A' : IdemAlg sig β} (ht : A.HasTaylorTerm)
    (f : α → β)
    (hf : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → α),
      f (A.op g x) = A'.op g (f ∘ x))
    (hsurj : Function.Surjective f)
    {B C : Set α}
    (hB : A.IsGlobalStrongSubalg Set.univ B) (hBC : A.IsGlobalStrongSubalg B C) :
    A'.IsGlobalStrongSubalg (f '' B) (f '' C) := by
  induction hBC with
  | refl hne hBsub =>
    exact .refl (hne.image f) (hBsub.image f hf)
  | @step B B₁ C hstep hrest ih =>
    have hB₁_gs : A.IsGlobalStrongSubalg Set.univ B₁ :=
      hB.trans (.step hstep (.refl hstep.2.1 hstep.2.2.2.1))
    have hB₁C' : A'.IsGlobalStrongSubalg (f '' B₁) (f '' C) := ih hB₁_gs
    by_cases hcoll : f '' B₁ = f '' B
    · exact hcoll ▸ hB₁C'
    obtain ⟨hBsub, hB₁ne, hB₁ss, hB₁sub, hkind⟩ := hstep
    have hfB : A'.IsSubalg (f '' B) := hBsub.image f hf
    have hfB₁ : A'.IsSubalg (f '' B₁) := hB₁sub.image f hf
    have hss' : f '' B₁ ⊂ f '' B :=
      Set.ssubset_iff_subset_ne.mpr ⟨Set.image_mono hB₁ss.subset, hcoll⟩
    let fB : B → f '' B := fun x => ⟨f x.val, x.val, x.property, rfl⟩
    have hfB_hom : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → B),
        fB (hBsub.subtypeAlg.op g x) = hfB.subtypeAlg.op g (fB ∘ x) :=
      fun g x => Subtype.ext (hf g (Subtype.val ∘ x))
    have hfB_surj : Function.Surjective fB :=
      fun ⟨_, x, hx, hfx⟩ => ⟨⟨x, hx⟩, Subtype.ext hfx⟩
    have hpre_eq : fB '' (Subtype.val ⁻¹' B₁) = Subtype.val ⁻¹' (f '' B₁) :=
      Set.ext fun ⟨_, _⟩ =>
        ⟨fun ⟨x, hx, hfx⟩ => ⟨x.val, hx, congrArg Subtype.val hfx⟩,
         fun ⟨x, hx, hfx⟩ => ⟨⟨x, hB₁ss.subset hx⟩, hx, Subtype.ext hfx⟩⟩
    have hstep' : A'.IsGlobalStrongStep (f '' B) (f '' B₁) := by
      rcases hkind with hba | hc | ⟨D, hDne, hDsub, hDba, hDc⟩ | ⟨σ, hdiv⟩
      · refine ⟨hfB, hB₁ne.image f, hss', hfB₁, Or.inl ?_⟩
        rw [← hpre_eq]
        exact isBinAbsorbing_image_of_surjHom fB hfB_hom hfB_surj hba
      · refine ⟨hfB, hB₁ne.image f, hss', hfB₁, Or.inr (Or.inl ?_)⟩
        rw [← hpre_eq]
        exact isCentralSubalg_image_of_surjHom fB hfB_hom hfB_surj hc
      · refine ⟨hfB, hB₁ne.image f, hss', hfB₁, Or.inr (Or.inr (Or.inl ⟨fB '' D, hDne.image fB, ?_,
          isBinAbsorbing_image_of_surjHom fB hfB_hom hfB_surj hDba,
          isCentralSubalg_image_of_surjHom fB hfB_hom hfB_surj hDc⟩))⟩
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x.val, hDsub hx, rfl⟩
      · rcases isDividingStep_image_of_surjHom_or_bridge ht f hf hsurj hB hdiv with
          hc' | ⟨hfB', D, hss'', hDne, hDsub, hDba, hDc⟩ | ⟨_, σ', _, _, _, _, hdiv', _⟩
        · exact (hcoll hc').elim
        · exact ⟨hfB', hB₁ne.image f, hss'', hfB₁,
            Or.inr (Or.inr (Or.inl ⟨D, hDne, hDsub, hDba, hDc⟩))⟩
        · exact hdiv'.toGlobalStrongStep
    exact .step hstep' hB₁C'

end

/-! ### Multi-dividing reductions -/

/-- Induction principle over a multi-dividing reduction `C` of a global strong subalgebra `B`,
stepping one dividing step at a time via `isDividingStep_inter_strong`. -/
theorem isMultiDividing_induction {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) {P : SetRel α α → Prop} {B C : Set α}
    (hB : A.IsGlobalStrongSubalg Set.univ B) (hBC : A.IsMultiDividing P B C)
    {Q : Set α → Prop} (hbase : Q B)
    (hstep : ∀ {D E : Set α} {σ : SetRel α α},
      A.IsGlobalStrongSubalg B D → Q D → A.IsDividingStep σ D E → Q E) :
    Q C := by
  classical
  obtain ⟨hBsub, c₀, hc₀, s, hs, rfl⟩ := hBC
  suffices h : ∀ t : Finset (SetRel α α), (∀ σ ∈ t, A.IsDividingCong σ B) →
      let D : Set α := {a ∈ B | ∀ σ ∈ t, (c₀, a) ∈ σ}
      A.IsGlobalStrongSubalg B D ∧ Q D from
    (h s fun σ hσ => (hs σ hσ).2).2
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _
    have heq : {a ∈ B | ∀ σ ∈ (∅ : Finset (SetRel α α)), (c₀, a) ∈ σ} = B :=
      Set.ext fun a => by
        simp only [Set.mem_ofPred_eq, Finset.notMem_empty, IsEmpty.forall_iff,
          implies_true, and_true]
    rw [heq]
    exact ⟨.refl ⟨c₀, hc₀⟩ hBsub, hbase⟩
  | @insert σ t _ ih =>
    intro ht'
    have hσdiv : A.IsDividingCong σ B := ht' σ (Finset.mem_insert_self σ t)
    obtain ⟨hBt, hQt⟩ := ih fun τ hτ => ht' τ (Finset.mem_insert_of_mem hτ)
    let D : Set α := {a ∈ B | ∀ τ ∈ t, (c₀, a) ∈ τ}
    let E : Set α := {a ∈ B | (c₀, a) ∈ σ}
    have hED_eq : {a ∈ B | ∀ τ ∈ insert σ t, (c₀, a) ∈ τ} = E ∩ D :=
      Set.ext fun a => by
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_insert, forall_eq_or_imp, D, E]
        exact ⟨fun ⟨hb, hσ, hdt⟩ => ⟨⟨hb, hσ⟩, hb, hdt⟩,
          fun ⟨⟨hb, hσ⟩, _, hdt⟩ => ⟨hb, hσ, hdt⟩⟩
    have hBD_eq : B ∩ D = D := Set.inter_eq_right.mpr fun _ ha => ha.1
    have hED_ne : (E ∩ D).Nonempty :=
      ⟨c₀, ⟨hc₀, hσdiv.1.1.1.refl c₀⟩, hc₀,
        fun τ hτ => (ht' τ (Finset.mem_insert_of_mem hτ)).1.1.1.refl c₀⟩
    rw [hED_eq]
    rcases isDividingStep_inter_strong ht hB (hB.trans hBt) ⟨hσdiv, c₀, hc₀, rfl⟩ hED_ne with
      heq | hdiv
    · rw [heq, hBD_eq]
      exact ⟨hBt, hQt⟩
    · rw [hBD_eq] at hdiv
      exact ⟨hBt.trans hdiv.toGlobalStrongStep.toGlobalStrongSubalg, hstep hBt hQt hdiv⟩

/-- Non-collapsing case of forward multi-dividing propagation: when none of the dividing
congruences in `s` collapses under `f`, their pushforwards define a multi-dividing reduction from
`f '' B` to `f '' C`. -/
private theorem isMultiDividing_image_of_no_collapse {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    [Finite α] {A : IdemAlg sig α} {A' : IdemAlg sig β} (ht : A.HasTaylorTerm)
    (f : α → β)
    (hf : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → α),
      f (A.op g x) = A'.op g (f ∘ x))
    (hsurj : Function.Surjective f)
    {P : SetRel α α → Prop} {P' : SetRel β β → Prop}
    (hP : ∀ {σ δ'' : SetRel α α},
      A.IsIrredCong σ → P σ → A.IsIrredCong δ'' →
      (∀ a₁ a₂ : α, f a₁ = f a₂ → (a₁, a₂) ∈ δ'') →
      (∃ η : SetRel (α × α) (α × α), IsCongBridge A A δ'' σ η) →
      P' {q : β × β | ∃ a₁ a₂ : α, f a₁ = q.1 ∧ f a₂ = q.2 ∧ (a₁, a₂) ∈ δ''})
    {B : Set α} (hB : A.IsGlobalStrongSubalg Set.univ B)
    (hfB : A'.IsSubalg (f '' B)) (hSFree : hfB.subtypeAlg.IsSFree)
    {c₀ : α} (hc₀ : c₀ ∈ B) {s : Finset (SetRel α α)}
    (hs : ∀ σ ∈ s, P σ ∧ A.IsDividingCong σ B)
    (hnocoll : ∀ σ ∈ s, f '' {a ∈ B | (c₀, a) ∈ σ} ≠ f '' B) :
    A'.IsMultiDividing P' (f '' B) (f '' {a ∈ B | ∀ σ ∈ s, (c₀, a) ∈ σ}) := by
  classical
  have hpush : ∀ σ ∈ s, ∃ σ' : SetRel β β,
      P' σ' ∧ A'.IsDividingCong σ' (f '' B) ∧
      (∀ a₁ ∈ B, ∀ a₂ ∈ B, f a₁ = f a₂ → (a₁, a₂) ∈ σ) ∧
      f '' {a ∈ B | (c₀, a) ∈ σ} = {b ∈ f '' B | (f c₀, b) ∈ σ'} := by
    intro σ hσ
    obtain ⟨hPσ, hdiv⟩ := hs σ hσ
    rcases isDividingStep_image_of_surjHom_or_bridge ht f hf hsurj hB ⟨hdiv, c₀, hc₀, rfl⟩ with
      hcoll | ⟨_, D, hss, hDne, hDsub, hDba, hDc⟩ |
      ⟨δ'', σ', hδ'', hker, hkerσ, hσ'iff, hstep', hbridge⟩
    · exact absurd hcoll (hnocoll σ hσ)
    · obtain ⟨b, hbB, hbC⟩ := Set.exists_of_ssubset hss
      exact (hSFree D hDne (fun hU => hbC (hDsub (Set.eq_univ_iff_forall.mp hU ⟨b, hbB⟩)))
        ⟨hDba, hDc⟩).elim
    · have hδ''eq : δ'' = {p : α × α | (f p.1, f p.2) ∈ σ'} := Set.ext fun ⟨a₁, a₂⟩ =>
        ⟨fun h => (hσ'iff (f a₁, f a₂)).mpr ⟨a₁, a₂, rfl, rfl, h⟩, fun h =>
          let ⟨x₁, x₂, hx₁, hx₂, hx⟩ := (hσ'iff (f a₁, f a₂)).mp h
          hδ''.1.trans (hker a₁ x₁ hx₁.symm) (hδ''.1.trans hx (hker x₂ a₂ hx₂))⟩
      have hδ''irr : A.IsIrredCong δ'' := hδ''eq ▸ hstep'.1.1.preimage_of_surjHom f hf hsurj
      have hσ'eq : σ' = {q : β × β | ∃ a₁ a₂ : α, f a₁ = q.1 ∧ f a₂ = q.2 ∧ (a₁, a₂) ∈ δ''} :=
        Set.ext hσ'iff
      have hP'σ' : P' σ' := hσ'eq ▸ hP hdiv.1 hPσ hδ''irr hker hbridge
      obtain ⟨hdiv', b₀, _, hC'eq⟩ := hstep'
      have hb₀c₀ : (b₀, f c₀) ∈ σ' :=
        ((Set.ext_iff.mp hC'eq (f c₀)).mp ⟨c₀, ⟨hc₀, hdiv.1.1.1.refl c₀⟩, rfl⟩).2
      refine ⟨σ', hP'σ', hdiv', hkerσ, hC'eq.trans (Set.ext fun b =>
        ⟨fun ⟨hb, h⟩ => ⟨hb, hdiv'.1.1.1.trans (hdiv'.1.1.1.symm hb₀c₀) h⟩,
         fun ⟨hb, h⟩ => ⟨hb, hdiv'.1.1.1.trans hb₀c₀ h⟩⟩)⟩
  let g : SetRel α α → SetRel β β := fun σ =>
    if h : σ ∈ s then (hpush σ h).choose else SetRel.id
  have hg (σ : SetRel α α) (h : σ ∈ s) := (dite_eq_left h : g σ = _) ▸ (hpush σ h).choose_spec
  refine ⟨hfB, f c₀, ⟨c₀, hc₀, rfl⟩, s.image g, fun σ' hσ' => ?_, Set.ext fun b => ⟨?_, ?_⟩⟩
  · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hσ'
    exact ⟨(hg σ hσ).1, (hg σ hσ).2.1⟩
  · rintro ⟨a, ⟨haB, haσ⟩, rfl⟩
    refine ⟨⟨a, haB, rfl⟩, fun σ' hσ' => ?_⟩
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hσ'
    exact ((Set.ext_iff.mp (hg σ hσ).2.2.2 (f a)).mp ⟨a, ⟨haB, haσ σ hσ⟩, rfl⟩).2
  · rintro ⟨⟨a, haB, rfl⟩, hbσ'⟩
    refine ⟨a, ⟨haB, fun σ hσ => ?_⟩, rfl⟩
    have hmem : f a ∈ {b ∈ f '' B | (f c₀, b) ∈ g σ} :=
      ⟨⟨a, haB, rfl⟩, hbσ' (g σ) (Finset.mem_image_of_mem g hσ)⟩
    obtain ⟨x, ⟨hxB, hc₀x⟩, hfxa⟩ := (Set.ext_iff.mp (hg σ hσ).2.2.2 (f a)).mpr hmem
    exact (hs σ hσ).2.1.1.1.trans hc₀x ((hg σ hσ).2.2.1 x hxB a haB hfxa)

public section

/-- Every multi-dividing reduction `C ≤_MT B` of a global strong subalgebra `B` is a global strong
subalgebra of `B`. -/
theorem isMultiDividing_isGlobalStrongSubalg {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) {P : SetRel α α → Prop} {B C : Set α}
    (hB : A.IsGlobalStrongSubalg Set.univ B) (hBC : A.IsMultiDividing P B C) :
    A.IsGlobalStrongSubalg B C :=
  isMultiDividing_induction ht hB hBC (.refl hB.nonempty_right hB.isSubalg_right)
    fun hBD _ hdiv => hBD.trans hdiv.toGlobalStrongStep.toGlobalStrongSubalg

/-- Forward image of a multi-dividing reduction under a surjective homomorphism onto an S-free
image `f '' B`, for any congruence predicate pair `(P, P')` preserved across bridges and
pushforward. -/
theorem isMultiDividing_image_of_surjHom {sig : AlgSig.{w}} {α : Type u} {β : Type v} [Finite α]
    {A : IdemAlg sig α} {A' : IdemAlg sig β} (ht : A.HasTaylorTerm)
    (f : α → β)
    (hf : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → α),
      f (A.op g x) = A'.op g (f ∘ x))
    (hsurj : Function.Surjective f)
    {P : SetRel α α → Prop} {P' : SetRel β β → Prop}
    (hP : ∀ {σ δ'' : SetRel α α},
      A.IsIrredCong σ → P σ → A.IsIrredCong δ'' →
      (∀ a₁ a₂ : α, f a₁ = f a₂ → (a₁, a₂) ∈ δ'') →
      (∃ η : SetRel (α × α) (α × α), IsCongBridge A A δ'' σ η) →
      P' {q : β × β | ∃ a₁ a₂ : α, f a₁ = q.1 ∧ f a₂ = q.2 ∧ (a₁, a₂) ∈ δ''})
    {B C : Set α} (hB : A.IsGlobalStrongSubalg Set.univ B)
    (hfB : A'.IsSubalg (f '' B)) (hSFree : hfB.subtypeAlg.IsSFree)
    (hBC : A.IsMultiDividing P B C) :
    A'.IsMultiDividing P' (f '' B) (f '' C) := by
  classical
  obtain ⟨_, c₀, hc₀, s, hs, rfl⟩ := hBC
  induction hn : s.card using Nat.strong_induction_on generalizing B hfB c₀ s with
  | _ n ih =>
    by_cases hnocoll : ∀ σ ∈ s, f '' {a ∈ B | (c₀, a) ∈ σ} ≠ f '' B
    · exact isMultiDividing_image_of_no_collapse ht f hf hsurj hP hB hfB hSFree hc₀ hs hnocoll
    push Not at hnocoll
    obtain ⟨σ, hσs, hcoll⟩ := hnocoll
    let B₁ : Set α := {a ∈ B | (c₀, a) ∈ σ}
    have hσdiv : A.IsDividingCong σ B := (hs σ hσs).2
    have hB₁ := hB.trans
      (IsDividingStep.toGlobalStrongStep ⟨hσdiv, c₀, hc₀, rfl⟩).toGlobalStrongSubalg
    have hc₀B₁ : c₀ ∈ B₁ := ⟨hc₀, hσdiv.1.1.1.refl c₀⟩
    have hBB₁ : B ∩ B₁ = B₁ := Set.inter_eq_right.mpr fun _ ha => ha.1
    let s' : Finset (SetRel α α) :=
      (s.erase σ).filter fun τ => {a ∈ B | (c₀, a) ∈ τ} ∩ B₁ ≠ B₁
    have hs'lt : s'.card < n := hn ▸
      (Finset.card_filter_le _ _).trans_lt (Finset.card_erase_lt_of_mem hσs)
    have hs' : ∀ τ ∈ s', P τ ∧ A.IsDividingCong τ B₁ := fun τ hτ => by
      obtain ⟨hτe, hneq⟩ := Finset.mem_filter.mp hτ
      obtain ⟨hPτ, hτdiv⟩ := hs τ (Finset.mem_of_mem_erase hτe)
      rcases isDividingStep_inter_strong ht hB hB₁ ⟨hτdiv, c₀, hc₀, rfl⟩
          ⟨c₀, ⟨hc₀, hτdiv.1.1.1.refl c₀⟩, hc₀B₁⟩ with heq | hstepτ
      · exact (hneq (heq.trans hBB₁)).elim
      · exact ⟨hPτ, hBB₁ ▸ hstepτ.1⟩
    have hset : {a ∈ B₁ | ∀ τ ∈ s', (c₀, a) ∈ τ} = {a ∈ B | ∀ τ ∈ s, (c₀, a) ∈ τ} :=
      Set.ext fun a =>
      ⟨fun ⟨haB₁, hτs'⟩ => ⟨haB₁.1, fun τ hτs => by
          by_cases hτσ : τ = σ
          · exact hτσ ▸ haB₁.2
          by_cases hcov : {x ∈ B | (c₀, x) ∈ τ} ∩ B₁ = B₁
          · exact ((Set.ext_iff.mp hcov a).mpr haB₁).1.2
          exact hτs' τ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hτσ, hτs⟩, hcov⟩)⟩,
       fun ⟨haB, hτs⟩ => ⟨⟨haB, hτs σ hσs⟩, fun τ hτ =>
          hτs τ (Finset.mem_of_mem_erase (Finset.mem_filter.mp hτ).1)⟩⟩
    have hres : ∀ {K : Set β}, f '' B₁ = K → ∀ (hK : A'.IsSubalg K), hK.subtypeAlg.IsSFree →
        A'.IsMultiDividing P' K (f '' {a ∈ B₁ | ∀ τ ∈ s', (c₀, a) ∈ τ}) := by
      rintro _ rfl hK hSK
      exact ih _ hs'lt hB₁ hK hSK hB₁.isSubalg_right c₀ hc₀B₁ s' hs' rfl
    exact hset ▸ hres hcoll hfB hSFree

end

/-! ### Subdirect-product propagation and projected absorption/centrality -/

/-- A nonempty box of globally strong coordinate subalgebras intersected with a subdirect product
relation `R` is globally strong in `R`. -/
theorem isGlobalStrongSubalg_box_subdirectPi {sig : AlgSig.{w}} {ι : Type u} [Finite ι]
    {α : ι → Type v} [∀ i, Finite (α i)]
    (A : ∀ i, IdemAlg sig (α i)) (ht : ∀ i, (A i).HasTaylorTerm)
    {R : Set (∀ i, α i)} (hR : (IdemAlg.pi A).IsSubalg R) (hsd : IsSubdirectPi R)
    {B : ∀ i, Set (α i)} (hB : ∀ i, (A i).IsGlobalStrongSubalg Set.univ (B i))
    (hne : ({t : R | ∀ i, t.val i ∈ B i} : Set R).Nonempty) :
    hR.subtypeAlg.IsGlobalStrongSubalg Set.univ {t : R | ∀ i, t.val i ∈ B i} := by
  have htR : hR.subtypeAlg.HasTaylorTerm := (hasTaylorTerm_pi_of_finite A ht).subtype hR
  obtain ⟨t₀, ht₀⟩ := hne
  have heq : (Set.univ : Set R) ∩ ⋂₀ Set.range (fun i => {t : R | t.val i ∈ B i}) =
      {t : R | ∀ i, t.val i ∈ B i} :=
    Set.ext fun _ => ⟨fun ⟨_, h⟩ i => h _ ⟨i, rfl⟩,
      fun h => ⟨trivial, fun _ ⟨i, hi⟩ => hi ▸ h i⟩⟩
  exact heq ▸ isGlobalStrongSubalg_inter_sInter htR (.refl ⟨t₀, trivial⟩ (isSubalg_univ _)) _
    (Set.forall_mem_range.mpr fun i => isGlobalStrongSubalg_preimage_of_surjHom
      (fun t : R => t.val i) (fun _ _ => rfl)
      (fun a => let ⟨t, htR', hti⟩ := hsd i a; ⟨⟨t, htR'⟩, hti⟩) (hB i))
    (heq.symm ▸ ⟨t₀, ht₀⟩)

public section

/-- Propagation of global strong subalgebras into a subdirect product relation `R`. -/
theorem isGlobalStrongSubalg_inter_subdirectPi {sig : AlgSig.{w}} {ι : Type u} [Finite ι]
    {α : ι → Type v} [∀ i, Finite (α i)]
    (A : ∀ i, IdemAlg sig (α i)) (ht : ∀ i, (A i).HasTaylorTerm)
    {R : Set (∀ i, α i)} (hR : (IdemAlg.pi A).IsSubalg R) (hsd : IsSubdirectPi R)
    {B C : ∀ i, Set (α i)}
    (hB : ∀ i, (A i).IsGlobalStrongSubalg Set.univ (B i))
    (hBC : ∀ i, (A i).IsGlobalStrongSubalg (B i) (C i))
    (hne : ({t : R | ∀ i, t.val i ∈ C i} : Set R).Nonempty) :
    hR.subtypeAlg.IsGlobalStrongSubalg
      {t : R | ∀ i, t.val i ∈ B i} {t : R | ∀ i, t.val i ∈ C i} := by
  have hCB : {t : R | ∀ i, t.val i ∈ C i} ⊆ {t : R | ∀ i, t.val i ∈ B i} :=
    fun _ h i => (hBC i).subset (h i)
  have hinter : {t : R | ∀ i, t.val i ∈ C i} ∩ {t : R | ∀ i, t.val i ∈ B i} =
      {t : R | ∀ i, t.val i ∈ C i} :=
    Set.inter_eq_left.mpr hCB
  have hCR := isGlobalStrongSubalg_box_subdirectPi A ht hR hsd (fun i => (hB i).trans (hBC i)) hne
  have hBR := isGlobalStrongSubalg_box_subdirectPi A ht hR hsd hB (hne.mono hCB)
  exact hinter ▸ isGlobalStrongSubalg_inter_right
    ((hasTaylorTerm_pi_of_finite A ht).subtype hR) hCR hBR (hinter.symm ▸ hne)

/-- Propagation of multi-dividing reductions into a subdirect product relation `R`. -/
theorem isMultiDividing_inter_subdirectPi {sig : AlgSig.{w}} {ι : Type u} [Finite ι]
    {α : ι → Type v} [∀ i, Finite (α i)]
    (A : ∀ i, IdemAlg sig (α i)) (ht : ∀ i, (A i).HasTaylorTerm)
    {R : Set (∀ i, α i)} (hR : (IdemAlg.pi A).IsSubalg R) (hsd : IsSubdirectPi R)
    {P : ∀ i, SetRel (α i) (α i) → Prop} {PR : SetRel R R → Prop}
    (hP : ∀ (i : ι) (σ : SetRel (α i) (α i)), P i σ →
      PR {q : R × R | (q.1.val i, q.2.val i) ∈ σ})
    {B C : ∀ i, Set (α i)}
    (hB : ∀ i, (A i).IsGlobalStrongSubalg Set.univ (B i))
    (hBC : ∀ i, (A i).IsMultiDividing (P i) (B i) (C i))
    (hne : ({t : R | ∀ i, t.val i ∈ C i} : Set R).Nonempty) :
    hR.subtypeAlg.IsMultiDividing PR
      {t : R | ∀ i, t.val i ∈ B i} {t : R | ∀ i, t.val i ∈ C i} := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  choose hBsub c_rep _ s hs hCeq using hBC
  obtain ⟨c₀, hc₀⟩ := hne
  have hc₀_mem (i : ι) : c₀.val i ∈ B i ∧ ∀ σ ∈ s i, (c_rep i, c₀.val i) ∈ σ :=
    (Set.ext_iff.mp (hCeq i) (c₀.val i)).mp (hc₀ i)
  let BR : Set R := {t : R | ∀ i, t.val i ∈ B i}
  have hc₀B : c₀ ∈ BR := fun i => (hc₀_mem i).1
  have hBRsub : hR.subtypeAlg.IsSubalg BR := fun _ f x hx i =>
    (hBsub i).op_mem f (fun k => (x k).val i) fun k => hx k i
  have htR : hR.subtypeAlg.HasTaylorTerm := (hasTaylorTerm_pi_of_finite A ht).subtype hR
  have hBRgs : hR.subtypeAlg.IsGlobalStrongSubalg Set.univ BR :=
    isGlobalStrongSubalg_box_subdirectPi A ht hR hsd hB ⟨c₀, hc₀B⟩
  let pull (i : ι) (σ : SetRel (α i) (α i)) : SetRel R R :=
    {q : R × R | (q.1.val i, q.2.val i) ∈ σ}
  let allPairs : Finset (SetRel R R) := Finset.univ.biUnion fun i => (s i).image (pull i)
  let S : Finset (SetRel R R) := allPairs.filter fun τ => hR.subtypeAlg.IsDividingCong τ BR
  refine ⟨hBRsub, c₀, hc₀B, S, ?_, Set.ext fun t => ?_⟩
  · intro τ hτ
    obtain ⟨hmem, hdiv⟩ := Finset.mem_filter.mp hτ
    obtain ⟨i, _, hτi⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hτi
    exact ⟨hP i σ (hs i σ hσ).1, hdiv⟩
  · refine ⟨fun htC => ⟨fun i => ((Set.ext_iff.mp (hCeq i) (t.val i)).mp (htC i)).1, ?_⟩,
      fun ⟨htB, htS⟩ i => (Set.ext_iff.mp (hCeq i) (t.val i)).mpr ⟨htB i, ?_⟩⟩
    · intro τ hτ
      obtain ⟨i, _, hτi⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hτ).1
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hτi
      have heq := (hs i σ hσ).2.1.1.1
      have hct := ((Set.ext_iff.mp (hCeq i) (t.val i)).mp (htC i)).2 σ hσ
      exact heq.trans (heq.symm ((hc₀_mem i).2 σ hσ)) hct
    · intro σ hσ
      have hσ_spec := hs i σ hσ
      have hsurj : Function.Surjective (fun r : R => r.val i) := fun a =>
        let ⟨r, hrR, hri⟩ := hsd i a
        ⟨⟨r, hrR⟩, hri⟩
      have hBᵢgs : hR.subtypeAlg.IsGlobalStrongSubalg Set.univ {r : R | r.val i ∈ B i} :=
        isGlobalStrongSubalg_preimage_of_surjHom (fun r : R => r.val i)
          (fun _ _ => rfl) hsurj (hB i)
      have hdivᵢ := isDividingCong_preimage_of_surjHom (A := hR.subtypeAlg) (A' := A i)
        (fun r : R => r.val i) (fun _ _ => rfl) hsurj hσ_spec.2
      let E : Set R := {r ∈ {r : R | r.val i ∈ B i} | (c₀, r) ∈ pull i σ}
      have hE_ne : (E ∩ BR).Nonempty :=
        ⟨c₀, ⟨(hc₀_mem i).1, hσ_spec.2.1.1.1.refl (c₀.val i)⟩, hc₀B⟩
      have hpull_mem : (c₀, t) ∈ pull i σ := by
        rcases isDividingStep_inter_strong htR hBᵢgs hBRgs
            ⟨hdivᵢ, c₀, (hc₀_mem i).1, rfl⟩ hE_ne with heq | hstep
        · have htE : t ∈ E ∩ BR := heq.symm ▸ ⟨htB i, htB⟩
          exact htE.1.2
        · have hBᵢ_inter : {r : R | r.val i ∈ B i} ∩ BR = BR :=
            Set.inter_eq_right.mpr fun _ hr => hr i
          have hmemS : pull i σ ∈ S :=
            Finset.mem_filter.mpr
              ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
                  Finset.mem_image.mpr ⟨σ, hσ, rfl⟩⟩,
               hBᵢ_inter ▸ hstep.1⟩
          exact htS (pull i σ) hmemS
      exact hσ_spec.2.1.1.1.trans ((hc₀_mem i).2 σ hσ) hpull_mem

/-- Projection of a box intersection of subalgebras sharing a single `k`-ary absorbing term `t`
remains absorbing by `t` (in particular binary absorbing for `k = 2`). -/
theorem proj_inter_isAbsorbingInBy {sig : AlgSig.{w}} {ι : Type u} {α : ι → Type v}
    (A : ∀ i, IdemAlg sig (α i)) {R : Set (∀ i, α i)} (hR : (IdemAlg.pi A).IsSubalg R)
    (i₀ : ι) (hsur : ∀ a : α i₀, ∃ p ∈ R, p i₀ = a)
    {k : ℕ} {t : sig.toLanguage.Term (Fin k)} {C : ∀ i, Set (α i)}
    (hC : ∀ i, (A i).IsAbsorbingInBy t (C i) Set.univ) :
    (A i₀).IsAbsorbingInBy t {a : α i₀ | ∃ p ∈ R, p i₀ = a ∧ ∀ i, p i ∈ C i} Set.univ := by
  refine ⟨fun _ f xs hxs => ?_, isSubalg_univ _, Set.subset_univ _, fun xs j _ hxs => ?_⟩
  · choose p hpR hpi hpC using hxs
    exact ⟨(IdemAlg.pi A).op f p, hR.op_mem f p hpR, by simp only [pi_op, hpi],
      fun i => (hC i).1.op_mem f (fun r => p r i) fun r => hpC r i⟩
  · have hex : ∀ r : Fin k, ∃ p ∈ R, p i₀ = xs r ∧ (r ≠ j → ∀ i, p i ∈ C i) := fun r =>
      if hr : r = j then let ⟨p, hpR, hpi⟩ := hsur (xs r); ⟨p, hpR, hpi, fun h => (h hr).elim⟩
      else let ⟨p, hpR, hpi, hpC⟩ := hxs r hr; ⟨p, hpR, hpi, fun _ => hpC⟩
    choose p hpR hpi hpC using hex
    refine ⟨(IdemAlg.pi A).eval t p, hR.eval_mem t hpR, by simp only [eval_pi, hpi], fun i => ?_⟩
    rw [eval_pi]
    exact (hC i).2.2.2 (fun r => p r i) j (fun _ => trivial) fun r hr => hpC r hr i

/-- Projection of a finite-index box intersection of absorbing subalgebras (with possibly distinct
absorbing terms per coordinate) remains absorbing. -/
theorem proj_inter_isAbsorbing {sig : AlgSig.{w}} {ι : Type u} [Finite ι] {α : ι → Type v}
    (A : ∀ i, IdemAlg sig (α i)) {R : Set (∀ i, α i)} (hR : (IdemAlg.pi A).IsSubalg R)
    (i₀ : ι) (hsur : ∀ a : α i₀, ∃ p ∈ R, p i₀ = a)
    {C : ∀ i, Set (α i)} (hC : ∀ i, (A i).IsAbsorbing (C i)) :
    (A i₀).IsAbsorbing {a : α i₀ | ∃ p ∈ R, p i₀ = a ∧ ∀ i, p i ∈ C i} := by
  classical
  have hfin : ∀ s : Finset ι, (IdemAlg.pi A).IsAbsorbing {p : ∀ i, α i | ∀ i ∈ s, p i ∈ C i} := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨1, .var 0, fun _ _ _ _ _ h => (Finset.notMem_empty _ h).elim, isSubalg_univ _,
        Set.subset_univ _, fun _ _ _ _ _ h => (Finset.notMem_empty _ h).elim⟩
    | insert a s _ ih =>
      obtain ⟨k, t, ht⟩ := hC a
      have ha : (IdemAlg.pi A).IsAbsorbing ((fun p : ∀ i, α i => p a) ⁻¹' C a) :=
        ⟨k, t, ht.preimage (fun p : ∀ i, α i => p a) fun _ _ => rfl⟩
      have heq : {p : ∀ i, α i | ∀ i ∈ insert a s, p i ∈ C i} =
          ((fun p : ∀ i, α i => p a) ⁻¹' C a) ∩ {p | ∀ i ∈ s, p i ∈ C i} := by
        ext p; simp only [Set.mem_ofPred_eq, Finset.mem_insert, Set.mem_inter_iff, Set.mem_preimage]
        exact ⟨fun h => ⟨h a (Or.inl rfl), fun i hi => h i (Or.inr hi)⟩,
          fun ⟨h1, h2⟩ i hi => hi.elim (fun e => e ▸ h1) (h2 i)⟩
      rw [heq]; exact isAbsorbingIn_inter ha ih
  let _ : Fintype ι := Fintype.ofFinite ι
  have hbox : (IdemAlg.pi A).IsAbsorbing {p : ∀ i, α i | ∀ i, p i ∈ C i} := by
    simpa only [Finset.mem_univ, forall_const] using hfin Finset.univ
  have hS : ((IdemAlg.pi A).prod (A i₀)).IsSubalg {q | q.1 ∈ R ∧ q.1 i₀ = q.2} := fun _ f x hx =>
    ⟨hR.op_mem f (fun r => (x r).1) fun r => (hx r).1,
      congrArg ((A i₀).op f) (funext fun r => (hx r).2)⟩
  convert isAbsorbing_image_right hS hsur hbox using 1
  ext a
  exact ⟨fun ⟨p, hpR, hpi, hpC⟩ => ⟨p, hpC, hpR, hpi⟩, fun ⟨p, hpC, hpR, hpi⟩ => ⟨p, hpR, hpi, hpC⟩⟩

/-- Projection of a finite-index box intersection of central subalgebras remains central. -/
theorem proj_inter_isCentralSubalg {sig : AlgSig.{w}} {ι : Type u} [Finite ι] {α : ι → Type v}
    [∀ i, Finite (α i)] (A : ∀ i, IdemAlg sig (α i)) {R : Set (∀ i, α i)}
    (hR : (IdemAlg.pi A).IsSubalg R) (i₀ : ι) (hsur : ∀ a : α i₀, ∃ p ∈ R, p i₀ = a)
    {C : ∀ i, Set (α i)} (hC : ∀ i, (A i).IsCentralSubalg (C i)) :
    (A i₀).IsCentralSubalg {a : α i₀ | ∃ p ∈ R, p i₀ = a ∧ ∀ i, p i ∈ C i} := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hbox : (IdemAlg.pi A).IsCentralSubalg {p : ∀ i, α i | ∀ i, p i ∈ C i} := by
    convert central_biInter (A := IdemAlg.pi A) Finset.univ (fun i _ =>
      (hC i).preimage (fun p : ∀ j, α j => p i) fun _ _ => rfl) using 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_univ, Set.mem_preimage, forall_const]
  have hS : ((IdemAlg.pi A).prod (A i₀)).IsSubalg {q | q.1 ∈ R ∧ q.1 i₀ = q.2} := fun _ f x hx =>
    ⟨hR.op_mem f (fun r => (x r).1) fun r => (hx r).1,
      congrArg ((A i₀).op f) (funext fun r => (hx r).2)⟩
  convert central_image hS hsur hbox using 1
  ext a
  exact ⟨fun ⟨p, hpR, hpi, hpC⟩ => ⟨p, hpC, hpR, hpi⟩, fun ⟨p, hpC, hpR, hpi⟩ => ⟨p, hpR, hpi, hpC⟩⟩

end

/-! ### Rectangular-closure linkedness preservation -/

/-- A dividing step `C` of `B` is neither binary absorbing nor central in `B`, because the
restricted quotient `B / σ` is binary-absorption-free and central-free. -/
public theorem not_binAbs_or_central_of_isDividingStep {sig : AlgSig.{w}} {α : Type u}
    {A : IdemAlg sig α} {σ : SetRel α α} {B C : Set α} [Finite B]
    (hstep : A.IsDividingStep σ B C) (hB : A.IsSubalg B) :
    ¬ hB.subtypeAlg.IsBinAbsorbing (Subtype.val ⁻¹' C) ∧
    ¬ hB.subtypeAlg.IsCentralSubalg (Subtype.val ⁻¹' C) := by
  obtain ⟨⟨hirr, _, ⟨a₁, ha₁, a₂, ha₂, hne⟩, _, hσB, hBAF, hCF⟩, a₀, ha₀, rfl⟩ := hstep
  let q : B → Quotient hσB.setoid := Quotient.mk hσB.setoid
  have hq : ∀ {n} (g : sig.toLanguage.Functions n) (x : Fin n → B),
      q (hB.subtypeAlg.op g x) = hσB.quotAlg.op g (q ∘ x) :=
    fun g x => (hσB.quotAlg_op_mk g x).symm
  have hq_ne : (q '' (Subtype.val ⁻¹' {a ∈ B | (a₀, a) ∈ σ})).Nonempty :=
    ⟨q ⟨a₀, ha₀⟩, ⟨a₀, ha₀⟩, ⟨ha₀, hirr.1.1.refl a₀⟩, rfl⟩
  have hq_nu : q '' (Subtype.val ⁻¹' {a ∈ B | (a₀, a) ∈ σ}) ≠ Set.univ := fun hu => by
    obtain ⟨_, ⟨_, h₁⟩, hx₁⟩ := Set.eq_univ_iff_forall.mp hu (q ⟨a₁, ha₁⟩)
    obtain ⟨_, ⟨_, h₂⟩, hx₂⟩ := Set.eq_univ_iff_forall.mp hu (q ⟨a₂, ha₂⟩)
    exact hne (hirr.1.1.trans
      (hirr.1.1.symm (hirr.1.1.trans h₁ (Quotient.exact (s := hσB.setoid) hx₁)))
      (hirr.1.1.trans h₂ (Quotient.exact (s := hσB.setoid) hx₂)))
  exact ⟨fun hba => hBAF _ hq_ne hq_nu
      (isBinAbsorbing_image_of_surjHom q hq Quotient.mk_surjective hba),
    fun hc => hCF _ hq_ne hq_nu
      (isCentralSubalg_image_of_surjHom q hq Quotient.mk_surjective hc)⟩

/-- Saturating a global strong subalgebra `B ≪ A` by a congruence `δ` preserves global strength. -/
public theorem isGlobalStrongSubalg_comp_cong {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) {B : Set α} {δ : SetRel α α}
    (hB : A.IsGlobalStrongSubalg Set.univ B) (hδ : A.IsCong δ) :
    A.IsGlobalStrongSubalg Set.univ {x | ∃ b ∈ B, (b, x) ∈ δ} := by
  let q : α → Quotient hδ.setoid := Quotient.mk hδ.setoid
  have hq : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → α),
      q (A.op g x) = hδ.quotAlg.op g (q ∘ x) :=
    fun g x => (hδ.quotAlg_op_mk g x).symm
  have hq_surj : Function.Surjective q := Quotient.mk_surjective
  have h1 : hδ.quotAlg.IsGlobalStrongSubalg Set.univ (q '' B) := by
    rw [← Set.image_univ.trans hq_surj.range_eq]
    exact isGlobalStrongSubalg_image_of_surjHom ht q hq hq_surj
      (.refl hB.nonempty_left (isSubalg_univ A)) hB
  have heq : q ⁻¹' (q '' B) = {x | ∃ b ∈ B, (b, x) ∈ δ} :=
    Set.ext fun _ =>
      ⟨fun ⟨b, hb, hqeq⟩ => ⟨b, hb, Quotient.exact (s := hδ.setoid) hqeq⟩,
       fun ⟨b, hb, hbx⟩ => ⟨b, hb, Quotient.sound hbx⟩⟩
  rw [← heq]
  exact isGlobalStrongSubalg_preimage_of_surjHom q hq hq_surj h1

/-- A dividing step `Y₁` of `X₁ ⊆ W` cannot be cross-intersecting and disjoint from the
`W`-restricted pullback of a non-dividing global strong step `E → F` along a surjective
homomorphism `π`. -/
theorem false_of_dividingStep_disjoint_nonDiv {sig : AlgSig.{w}} {α : Type u} {γ : Type v}
    [Finite γ] {A : IdemAlg sig α} {C : IdemAlg sig γ} (htC : C.HasTaylorTerm)
    (π : γ → α) (hπ : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → γ),
      π (C.op g x) = A.op g (π ∘ x)) (hπs : Function.Surjective π)
    {E F : Set α} {W X₁ Y₁ : Set γ} {τ₁ : SetRel γ γ}
    (hUE : A.IsGlobalStrongSubalg Set.univ E) (hEF : A.IsGlobalStrongStep E F)
    (hW : C.IsSubalg W) (hX₁W : X₁ ⊆ W)
    (hX₁s : C.IsGlobalStrongSubalg Set.univ X₁)
    (hX₂s : C.IsGlobalStrongSubalg Set.univ (π ⁻¹' E ∩ W))
    (hdiv₁ : C.IsDividingStep τ₁ X₁ Y₁)
    (h12 : (Y₁ ∩ (π ⁻¹' E ∩ W)).Nonempty) (h21 : (X₁ ∩ (π ⁻¹' F ∩ W)).Nonempty)
    (hdisj : ¬ (Y₁ ∩ (π ⁻¹' F ∩ W)).Nonempty) {hEsub : A.IsSubalg E}
    (hkind : hEsub.subtypeAlg.IsBinAbsorbing (Subtype.val ⁻¹' F) ∨
      hEsub.subtypeAlg.IsCentralSubalg (Subtype.val ⁻¹' F) ∨
      ∃ G : Set E, G.Nonempty ∧ G ⊆ Subtype.val ⁻¹' F ∧
        hEsub.subtypeAlg.IsBinAbsorbing G ∧ hEsub.subtypeAlg.IsCentralSubalg G) : False := by
  let X₂ : Set γ := π ⁻¹' E ∩ W
  let Y₂ : Set γ := π ⁻¹' F ∩ W
  have hX₂sub : C.IsSubalg X₂ := hX₂s.isSubalg_right
  have hcontra {Z : Set γ} (hZY₂ : Z ⊆ Y₂) (hX₁Z : (X₁ ∩ Z).Nonempty)
      (hZsub : C.IsSubalg Z)
      (hZbc : hX₂sub.subtypeAlg.IsBinAbsorbing (Subtype.val ⁻¹' Z) ∨
        hX₂sub.subtypeAlg.IsCentralSubalg (Subtype.val ⁻¹' Z)) : False := by
    have hdisjZ : Y₁ ∩ Z = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun p hp =>
      hdisj ⟨p, hp.1, hZY₂ hp.2⟩
    have hZss : Z ⊂ X₂ := Set.ssubset_iff_subset_ne.mpr
      ⟨hZY₂.trans (Set.inter_subset_inter_left _ (Set.preimage_mono hEF.2.2.1.subset)),
        fun heq => h12.elim fun p hp =>
          Set.eq_empty_iff_forall_notMem.mp hdisjZ p ⟨hp.1, heq.symm ▸ hp.2⟩⟩
    have ⟨hnba₁, hnc₁⟩ := not_binAbs_or_central_of_isDividingStep hdiv₁ hX₁s.isSubalg_right
    rcases (disjoint_globalStrongStep_dichotomy htC hX₁s hX₂s hdiv₁.toGlobalStrongStep
        ⟨hX₂sub, hX₁Z.mono Set.inter_subset_right, hZss, hZsub, hZbc.imp id Or.inl⟩
        h12 hX₁Z hdisjZ).1 with
      ⟨⟨_, hba₁⟩, _⟩ | ⟨⟨_, hc₁⟩, _⟩ | ⟨_, ⟨_, hdiv₂⟩⟩
    · exact hnba₁ hba₁
    · exact hnc₁ hc₁
    · exact (not_binAbs_or_central_of_isDividingStep hdiv₂ hX₂sub).elim fun h1 h2 => hZbc.elim h1 h2
  let ι : X₂ → E := fun x => ⟨π x.val, x.property.1⟩
  have hι : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → X₂),
      ι (hX₂sub.subtypeAlg.op g x) = hEsub.subtypeAlg.op g (ι ∘ x) :=
    fun g x => Subtype.ext (hπ g (Subtype.val ∘ x))
  have hY₂sub : C.IsSubalg Y₂ := (hEF.2.2.2.1.preimage π hπ).inter hW
  have hιF : ι ⁻¹' (Subtype.val ⁻¹' F) = Subtype.val ⁻¹' Y₂ :=
    Set.ext fun x => ⟨fun hx => ⟨hx, x.property.2⟩, And.left⟩
  rcases hkind with hba | hc | ⟨G, hGne, hGsub, hGba, hGc⟩
  · exact hcontra .rfl h21 hY₂sub (Or.inl (hιF ▸ hba.preimage ι hι))
  · exact hcontra .rfl h21 hY₂sub (Or.inr (hιF ▸ hc.preimage ι hι))
  · have hpreE := isGlobalStrongSubalg_preimage_of_surjHom π hπ hπs hUE
    let πE : ↥(π ⁻¹' E) → E := fun x => ⟨π x.val, x.property⟩
    have hπE : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → ↥(π ⁻¹' E)),
        πE (hpreE.isSubalg_right.subtypeAlg.op g x) = hEsub.subtypeAlg.op g (πE ∘ x) :=
      fun g x => Subtype.ext (hπ g (Subtype.val ∘ x))
    obtain ⟨g, hg⟩ := hGne
    obtain ⟨gC, hgC⟩ := hπs g.val
    have hgE : gC ∈ π ⁻¹' E := Set.mem_preimage.mpr (hgC.symm ▸ g.property)
    obtain ⟨p₁, hp₁Y₁, hp₁X₂⟩ := h12
    obtain ⟨p, hpG, hpX₁⟩ := nonempty_inter_of_binAbs_central htC hpreE hX₁s
      ⟨p₁, hp₁X₂.1, hdiv₁.toGlobalStrongStep.2.2.1.subset hp₁Y₁⟩ hpreE.isSubalg_right
      ⟨⟨gC, hgE⟩, Set.mem_preimage.mpr ((Subtype.ext hgC : πE ⟨gC, hgE⟩ = g).symm ▸ hg)⟩
      (hGba.preimage πE hπE) (hGc.preimage πE hπE)
    have hG₂ba := hGba.preimage ι hι
    exact hcontra (Z := Subtype.val '' (ι ⁻¹' G))
      (fun _ ⟨x, hx, heq⟩ => heq ▸ ⟨hGsub hx, x.property.2⟩)
      ⟨p.val, hpX₁, ⟨p.val, p.property, hX₁W hpX₁⟩, hpG, rfl⟩
      (hG₂ba.choose_spec.1.image Subtype.val fun _ _ => rfl)
      (Or.inl (by rwa [Set.preimage_image_eq _ Subtype.val_injective]))

/-- Shrinking the left factor `E` from `Set.univ` down to `B₁` preserves nonemptiness of
`R ∩ ((C₁' ∩ E) ×ˢ Y)` when `C₁'` is the `δ₁`-saturation of a `σ₁`-dividing step `C₁` of `B₁`,
`δ₁` is the accumulated dividing-congruence intersection of `C₁ ≪ A`, and `R` meets
`B₁ ×ˢ Y`. -/
theorem inter_sat_dividing_shrink_left {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    [Finite α] [Finite β] {A : IdemAlg sig α} {B : IdemAlg sig β}
    (htA : A.HasTaylorTerm) (htB : B.HasTaylorTerm)
    {R : SetRel α β} (hR : (A.prod B).IsSubalg R) (hsd : IsSubdirect R)
    {k : ℕ} {ω₁ σ₁ : SetRel α α} {B₁ C₁ B₁' C₁' : Set α} {Y : Set β}
    (hB₁ : IsGlobalStrongChain A k ω₁ Set.univ B₁)
    (hB₁' : A.IsGlobalStrongSubalg Set.univ B₁')
    (hstep₁' : A.IsDividingStep σ₁ B₁' C₁')
    (hB₁sub : B₁ ⊆ B₁') (hC₁ne : C₁.Nonempty) (hC₁sub : C₁ ⊆ B₁)
    (hC₁'sat : ∀ x ∈ C₁', ∀ c ∈ C₁, (c, x) ∈ ω₁)
    (hY : B.IsGlobalStrongSubalg Set.univ Y)
    (hRY : (R ∩ (B₁ ×ˢ Y)).Nonempty)
    (hRC' : (R ∩ (C₁' ×ˢ Y)).Nonempty) :
    (R ∩ ((C₁' ∩ B₁) ×ˢ Y)).Nonempty := by
  by_contra habs
  obtain ⟨E, F, hUE, hFB₁, hEF, hPE, hPF, hkind⟩ :=
    hB₁.exists_first_fail (P := fun E => (R ∩ ((C₁' ∩ E) ×ˢ Y)).Nonempty)
      (by rwa [Set.inter_univ]) habs
  rcases hkind with ⟨σ, hω₁σ, ⟨hdiv, _, _, hFeq⟩⟩ | ⟨_, hkind⟩
  · obtain ⟨c, hc⟩ := hC₁ne
    obtain ⟨p, hpR, ⟨hpC₁', hpE⟩, hpY⟩ := hPE
    have hcF := (Set.ext_iff.mp hFeq c).mp (hFB₁.subset (hC₁sub hc))
    exact hPF ⟨p, hpR, ⟨hpC₁', (Set.ext_iff.mp hFeq p.1).mpr
      ⟨hpE, hdiv.1.1.1.trans hcF.2 (hω₁σ (hC₁'sat p.1 hpC₁' c hc))⟩⟩, hpY⟩
  · let π₁ : R → α := fun p => p.val.1
    let π₂ : R → β := fun p => p.val.2
    have hπ₁ : Function.Surjective π₁ := fun a => (hsd.1 a).elim fun b hb => ⟨⟨(a, b), hb⟩, rfl⟩
    have hπ₂ : Function.Surjective π₂ := fun b => (hsd.2 b).elim fun a ha => ⟨⟨(a, b), ha⟩, rfl⟩
    have hpre₁ {S : Set α} (hS : A.IsGlobalStrongSubalg Set.univ S) :=
      isGlobalStrongSubalg_preimage_of_surjHom (A := hR.subtypeAlg) π₁ (fun _ _ => rfl) hπ₁ hS
    have hpre₂ :=
      isGlobalStrongSubalg_preimage_of_surjHom (A := hR.subtypeAlg) π₂ (fun _ _ => rfl) hπ₂ hY
    have htR : hR.subtypeAlg.HasTaylorTerm := (htA.prod htB).subtype hR
    have hX_s {S : Set α} (hS : A.IsGlobalStrongSubalg Set.univ S)
        (hne : (π₁ ⁻¹' S ∩ π₂ ⁻¹' Y).Nonempty) :=
      hpre₂.trans (isGlobalStrongSubalg_inter_right htR (hpre₁ hS) hpre₂ hne)
    obtain ⟨p₀, hp₀R, hp₀B₁, hp₀Y⟩ := hRY
    obtain ⟨p₁, hp₁R, ⟨hp₁C₁', hp₁E⟩, hp₁Y⟩ := hPE
    let p₀R : R := ⟨p₀, hp₀R⟩
    let p₁R : R := ⟨p₁, hp₁R⟩
    have hdiv₁R := (isDividingStep_inter_strong htR (hpre₁ hB₁') hpre₂
      (isDividingStep_preimage_of_surjHom (A := hR.subtypeAlg) π₁ (fun _ _ => rfl) hπ₁ hstep₁')
      ⟨p₁R, hp₁C₁', hp₁Y⟩).resolve_left fun heq =>
      habs ⟨p₀, hp₀R, ⟨((Set.ext_iff.mp heq p₀R).mpr ⟨hB₁sub hp₀B₁, hp₀Y⟩).1, hp₀B₁⟩, hp₀Y⟩
    exact false_of_dividingStep_disjoint_nonDiv htR π₁ (fun _ _ => rfl) hπ₁ hUE hEF
      hpre₂.isSubalg_right Set.inter_subset_right
      (hX_s hB₁' ⟨p₀R, hB₁sub hp₀B₁, hp₀Y⟩) (hX_s hUE ⟨p₁R, hp₁E, hp₁Y⟩) hdiv₁R
      ⟨p₁R, ⟨hp₁C₁', hp₁Y⟩, hp₁E, hp₁Y⟩
      ⟨p₀R, ⟨hB₁sub hp₀B₁, hp₀Y⟩, hFB₁.subset hp₀B₁, hp₀Y⟩
      (fun ⟨p, hp⟩ => hPF ⟨p.val, p.property, ⟨hp.1.1, hp.2.1⟩, hp.1.2⟩) hkind

/-- Two-sided single dividing step: if `R` meets `B₁ ×ˢ C₂` and `C₁ ×ˢ B₂`, and its rectangular
closure meets `C₁ ×ˢ C₂`, then `R` meets `C₁ ×ˢ C₂`. -/
theorem inter_dividing_nonempty_of_rectClosure_pair {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    [Finite α] [Finite β] {A : IdemAlg sig α} {B : IdemAlg sig β}
    (htA : A.HasTaylorTerm) (htB : B.HasTaylorTerm)
    {R : SetRel α β} (hR : (A.prod B).IsSubalg R) (hsd : IsSubdirect R)
    {σ₁ : SetRel α α} {σ₂ : SetRel β β} {B₁ C₁ : Set α} {B₂ C₂ : Set β}
    (hB₁ : A.IsGlobalStrongSubalg Set.univ B₁) (hB₂ : B.IsGlobalStrongSubalg Set.univ B₂)
    (hstep₁ : A.IsDividingStep σ₁ B₁ C₁) (hstep₂ : B.IsDividingStep σ₂ B₂ C₂)
    (h12 : (R ∩ (B₁ ×ˢ C₂)).Nonempty) (h21 : (R ∩ (C₁ ×ˢ B₂)).Nonempty)
    (hSC : ((linkedRel R).comp R ∩ (C₁ ×ˢ C₂)).Nonempty) :
    (R ∩ (C₁ ×ˢ C₂)).Nonempty := by
  have ⟨hdiv₁, a₀, _, hC₁eq⟩ := hstep₁
  have ⟨hdiv₂, b₀, _, hC₂eq⟩ := hstep₂
  have hσ₁ := hdiv₁.1.1
  have hσ₂ := hdiv₂.1.1
  have ⟨_, _, _, _, _, hBAF₁, hCF₁⟩ := hdiv₁
  have hC₁mem : ∀ {x}, x ∈ C₁ ↔ x ∈ B₁ ∧ (a₀, x) ∈ σ₁ := fun {x} => Set.ext_iff.mp hC₁eq x
  have hC₂mem : ∀ {y}, y ∈ C₂ ↔ y ∈ B₂ ∧ (b₀, y) ∈ σ₂ := fun {y} => Set.ext_iff.mp hC₂eq y
  obtain ⟨k₁, ω₁, hc₁⟩ := hB₁.exists_chain
  obtain ⟨k₂, ω₂, hc₂⟩ := hB₂.exists_chain
  have hω₂ := hc₂.isCong_omega
  have hη₂ : B.IsCong (σ₂ ∩ ω₂) := hσ₂.inter hω₂
  obtain ⟨⟨a₁, c₂₀⟩, h12R, ha₁B₁, hc₂₀C₂⟩ := h12
  obtain ⟨⟨c₁₀, b₂⟩, h21R, hc₁₀C₁, hb₂B₂⟩ := h21
  obtain ⟨⟨c₁, c₂⟩, ⟨a, hc₁a, hac₂⟩, hc₁C₁, hc₂C₂⟩ := hSC
  let R₂ : SetRel α β := R.comp (σ₂ ∩ ω₂)
  have hRsub : R ⊆ R₂ := fun ⟨_, y⟩ h => ⟨y, h, hη₂.1.refl y⟩
  have hR₂ : (A.prod B).IsSubalg R₂ := isSubalg_comp hR hη₂.2
  have hsd₂ : IsSubdirect R₂ :=
    ⟨fun x => (hsd.1 x).elim fun y hy => ⟨y, hRsub hy⟩,
     fun y => (hsd.2 y).elim fun x hx => ⟨x, hRsub hx⟩⟩
  let δ₁ : SetRel α α := linkedRel R₂
  have hδ₁ : A.IsCong δ₁ := isCong_linkedRel hR₂ hsd₂.1
  have hlink_sub : ∀ {x y}, (x, y) ∈ linkedRel R → (x, y) ∈ linkedRel R₂ := by
    rintro x y ⟨m, hm⟩
    refine ⟨m, ?_⟩
    induction m generalizing y with
    | zero => exact hm
    | succ m ih => exact let ⟨z, hxz, w, hzw, hwy⟩ := hm; ⟨z, ih hxz, w, hRsub hzw, hRsub hwy⟩
  have hc₂₀₂ : (c₂₀, c₂) ∈ σ₂ ∩ ω₂ :=
    ⟨hσ₂.1.trans (hσ₂.1.symm (hC₂mem.mp hc₂₀C₂).2) (hC₂mem.mp hc₂C₂).2,
     hc₂.rel_of_mem (hC₂mem.mp hc₂₀C₂).1 (hC₂mem.mp hc₂C₂).1⟩
  have ha₁c₁_δ₁ : (a₁, c₁) ∈ δ₁ :=
    linkedRel_trans ⟨1, a₁, rfl, c₂, ⟨c₂₀, h12R, hc₂₀₂⟩, hRsub hac₂⟩
      (linkedRel_symm (hlink_sub hc₁a))
  by_cases hfull : ∀ x₁ ∈ B₁, ∀ x₂ ∈ B₁, ∃ y₁ ∈ B₁, ∃ y₂ ∈ B₁,
      (x₁, y₁) ∈ σ₁ ∧ (x₂, y₂) ∈ σ₁ ∧ (y₁, y₂) ∈ δ₁
  · let B₂' : Set β := {y | ∃ b ∈ B₂, (b, y) ∈ σ₂ ∩ ω₂}
    let C₂' : Set β := {y | ∃ c ∈ C₂, (c, y) ∈ σ₂ ∩ ω₂}
    have hB₂' := isGlobalStrongSubalg_comp_cong htB hB₂ hη₂
    have hstep₂' := hstep₂.comp_cong hη₂ Set.inter_subset_left
    have hC₂'gs := hB₂'.trans hstep₂'.toGlobalStrongStep.toGlobalStrongSubalg
    have hC₁gs := hB₁.trans hstep₁.toGlobalStrongStep.toGlobalStrongSubalg
    obtain ⟨y₁, _, y₂, hy₂B₁, ha₁y₁, hc₁y₂, m, hm⟩ :=
      linkedRel_inter_quot_univ htA htB hR₂ hsd₂ hB₁ hC₂'gs
        ⟨(a₁, c₂₀), hRsub h12R, ha₁B₁, c₂₀, hc₂₀C₂, hη₂.1.refl c₂₀⟩
        hσ₁ hBAF₁ hCF₁ hfull a₁ ha₁B₁ c₁ (hC₁mem.mp hc₁C₁).1
    have hRC₂' : (R ∩ (C₁ ×ˢ C₂')).Nonempty := match m, hm with
      | 0, hm =>
        ⟨(a₁, c₂₀), h12R, hC₁mem.mpr ⟨ha₁B₁, hσ₁.1.trans (hC₁mem.mp hc₁C₁).2
          (hσ₁.1.trans hc₁y₂ (hσ₁.1.symm ((SetRel.mem_id.mp hm) ▸ ha₁y₁)))⟩,
          c₂₀, hc₂₀C₂, hη₂.1.refl c₂₀⟩
      | _ + 1, ⟨_, _, _, _, ⟨w, hy₂wR, hwc₂'⟩, _, c, hcC₂, hcc₂'⟩ =>
        ⟨(y₂, w), hy₂wR, hC₁mem.mpr ⟨hy₂B₁, hσ₁.1.trans (hC₁mem.mp hc₁C₁).2 hc₁y₂⟩,
          c, hcC₂, hη₂.1.trans hcc₂' (hη₂.1.symm hwc₂')⟩
    obtain ⟨⟨y, x⟩, hyxR, ⟨⟨c, hcC₂, hcy⟩, hyB₂⟩, hxC₁⟩ :=
      inter_sat_dividing_shrink_left htB htA (isSubalg_inv hR) ⟨hsd.2, hsd.1⟩
        hc₂ hB₂' hstep₂' (fun b hb => ⟨b, hb, hη₂.1.refl b⟩)
        ⟨c₂₀, hc₂₀C₂⟩ (fun _ hy => (hC₂mem.mp hy).1)
        (fun _ ⟨c', hc'C₂, hc'y⟩ c hcC₂ =>
          hω₂.1.trans (hc₂.rel_of_mem (hC₂mem.mp hcC₂).1 (hC₂mem.mp hc'C₂).1) hc'y.2)
        hC₁gs ⟨(b₂, c₁₀), h21R, hb₂B₂, hc₁₀C₁⟩
        (hRC₂'.elim fun ⟨x, y⟩ h => ⟨(y, x), h.1, h.2.2, h.2.1⟩)
    exact ⟨(x, y), hyxR, hxC₁, hC₂mem.mpr ⟨hyB₂, hσ₂.1.trans (hC₂mem.mp hcC₂).2 hcy.1⟩⟩
  · have ha₁c₁_σ₁ : (a₁, c₁) ∈ σ₁ :=
      (cong_join_inter_omega_of_not_quot_univ htA hc₁ hdiv₁ hδ₁ hfull).1
        ⟨ha₁c₁_δ₁, hc₁.rel_of_mem ha₁B₁ (hC₁mem.mp hc₁C₁).1⟩
    exact ⟨(a₁, c₂₀), h12R,
      hC₁mem.mpr ⟨ha₁B₁, hσ₁.1.trans (hC₁mem.mp hc₁C₁).2 (hσ₁.1.symm ha₁c₁_σ₁)⟩, hc₂₀C₂⟩

/-- One-sided single dividing step: if `R` meets `B₁ ×ˢ B₂`, `C₁` is a dividing step of `B₁`, and
`(linkedRel R).comp R` meets `C₁ ×ˢ B₂`, then `R` meets `C₁ ×ˢ B₂`. -/
theorem inter_dividing_nonempty_of_rectClosure_one {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    [Finite α] [Finite β] {A : IdemAlg sig α} {B : IdemAlg sig β}
    (htA : A.HasTaylorTerm) (htB : B.HasTaylorTerm)
    {R : SetRel α β} (hR : (A.prod B).IsSubalg R) (hsd : IsSubdirect R)
    {σ₁ : SetRel α α} {B₁ C₁ : Set α} {B₂ : Set β}
    (hB₁ : A.IsGlobalStrongSubalg Set.univ B₁) (hB₂ : B.IsGlobalStrongSubalg Set.univ B₂)
    (hstep₁ : A.IsDividingStep σ₁ B₁ C₁)
    (hRB : (R ∩ (B₁ ×ˢ B₂)).Nonempty)
    (hSC : ((linkedRel R).comp R ∩ (C₁ ×ˢ B₂)).Nonempty) :
    (R ∩ (C₁ ×ˢ B₂)).Nonempty := by
  by_contra habs
  obtain ⟨k, ω₂, hc₂⟩ := hB₂.exists_chain
  obtain ⟨⟨c₁, b₂⟩, ⟨a, ha_link, hac₂⟩, hc₁C₁, hb₂B₂⟩ := hSC
  have hPuniv : (R ∩ (C₁ ×ˢ (Set.univ : Set β))).Nonempty :=
    (hsd.1 c₁).elim fun y hy => ⟨(c₁, y), hy, hc₁C₁, trivial⟩
  obtain ⟨E, F, hUE, hFB₂, hEF, hPE, hPF, hkind⟩ :=
    hc₂.exists_first_fail (P := fun E => (R ∩ (C₁ ×ˢ E)).Nonempty) hPuniv habs
  rcases hkind with ⟨σ₂, _, hstep₂⟩ | ⟨_, hkind⟩
  · exact hPF (inter_dividing_nonempty_of_rectClosure_pair htA htB hR hsd hB₁ hUE hstep₁ hstep₂
      (hRB.mono (Set.inter_subset_inter_right R (Set.prod_mono_right hFB₂.subset))) hPE
      ⟨(c₁, b₂), ⟨a, ha_link, hac₂⟩, hc₁C₁, hFB₂.subset hb₂B₂⟩)
  · let π₁ : R → α := fun p => p.val.1
    let π₂ : R → β := fun p => p.val.2
    have hπ₁ : Function.Surjective π₁ := fun x => (hsd.1 x).elim fun y hy => ⟨⟨(x, y), hy⟩, rfl⟩
    have hπ₂ : Function.Surjective π₂ := fun y => (hsd.2 y).elim fun x hx => ⟨⟨(x, y), hx⟩, rfl⟩
    obtain ⟨p₀, hp₀R, hp₀B₁, hp₀B₂⟩ := hRB
    obtain ⟨p₁, hp₁R, hp₁C₁, hp₁E⟩ := hPE
    exact false_of_dividingStep_disjoint_nonDiv ((htA.prod htB).subtype hR) π₂ (fun _ _ => rfl) hπ₂
      hUE hEF (isSubalg_univ _) (Set.subset_univ _)
      (isGlobalStrongSubalg_preimage_of_surjHom π₁ (fun _ _ => rfl) hπ₁ hB₁)
      (by
        rw [Set.inter_univ]
        exact isGlobalStrongSubalg_preimage_of_surjHom π₂ (fun _ _ => rfl) hπ₂ hUE)
      (isDividingStep_preimage_of_surjHom π₁ (fun _ _ => rfl) hπ₁ hstep₁)
      ⟨⟨p₁, hp₁R⟩, hp₁C₁, hp₁E, trivial⟩
      ⟨⟨p₀, hp₀R⟩, hp₀B₁, hFB₂.subset hp₀B₂, trivial⟩
      (fun ⟨p, hp⟩ => hPF ⟨p.val, p.property, hp.1, hp.2.1⟩) hkind

/-- One-sided multi-dividing linkedness preservation, obtained by induction over dividing steps
via `isMultiDividing_induction`. -/
theorem inter_multiDividing_left_of_rectClosure {sig : AlgSig.{w}}
    {α : Type u} {β : Type v} [Finite α] [Finite β]
    {A : IdemAlg sig α} {B : IdemAlg sig β}
    (htA : A.HasTaylorTerm) (htB : B.HasTaylorTerm)
    {R : SetRel α β} (hR : (A.prod B).IsSubalg R) (hsd : IsSubdirect R)
    {B₁ C₁ : Set α} {B₂ : Set β}
    (hB₁ : A.IsGlobalStrongSubalg Set.univ B₁) (hB₂ : B.IsGlobalStrongSubalg Set.univ B₂)
    {P₁ : SetRel α α → Prop} (hC₁ : A.IsMultiDividing P₁ B₁ C₁)
    (hRB : (R ∩ (B₁ ×ˢ B₂)).Nonempty)
    (hSC : ((linkedRel R).comp R ∩ (C₁ ×ˢ B₂)).Nonempty) :
    (R ∩ (C₁ ×ˢ B₂)).Nonempty :=
  isMultiDividing_induction htA hB₁ hC₁
    (Q := fun D => ((linkedRel R).comp R ∩ (D ×ˢ B₂)).Nonempty → (R ∩ (D ×ˢ B₂)).Nonempty)
    (fun _ => hRB)
    (fun hBD hrec hdiv hSC' => inter_dividing_nonempty_of_rectClosure_one htA htB hR hsd
      (hB₁.trans hBD) hB₂ hdiv
      (hrec (hSC'.mono (Set.inter_subset_inter_right _
        (Set.prod_mono_left hdiv.toGlobalStrongStep.2.2.1.subset))))
      hSC')
    hSC

public section

/-- Linkedness preservation under multi-dividing reductions: if a subdirect binary relation `R`
meets `B₁ ×ˢ B₂` and its rectangular closure `(linkedRel R).comp R` meets `C₁ ×ˢ C₂`, then `R`
already meets `C₁ ×ˢ C₂`. -/
theorem inter_multiDividing_nonempty_of_rectClosure {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    [Finite α] [Finite β] {A : IdemAlg sig α} {B : IdemAlg sig β}
    (htA : A.HasTaylorTerm) (htB : B.HasTaylorTerm)
    {R : SetRel α β} (hR : (A.prod B).IsSubalg R) (hsd : IsSubdirect R)
    {B₁ C₁ : Set α} {B₂ C₂ : Set β}
    (hB₁ : A.IsGlobalStrongSubalg Set.univ B₁) (hB₂ : B.IsGlobalStrongSubalg Set.univ B₂)
    {P₁ : SetRel α α → Prop} (hC₁ : A.IsMultiDividing P₁ B₁ C₁)
    {P₂ : SetRel β β → Prop} (hC₂ : B.IsMultiDividing P₂ B₂ C₂)
    (hRB : (R ∩ (B₁ ×ˢ B₂)).Nonempty)
    (hSC : ((linkedRel R).comp R ∩ (C₁ ×ˢ C₂)).Nonempty) :
    (R ∩ (C₁ ×ˢ C₂)).Nonempty := by
  have hC₁gs : A.IsGlobalStrongSubalg Set.univ C₁ :=
    hB₁.trans (isMultiDividing_isGlobalStrongSubalg htA hB₁ hC₁)
  have hC₂sub : C₂ ⊆ B₂ := (isMultiDividing_isGlobalStrongSubalg htB hB₂ hC₂).subset
  have hCB : (R ∩ (C₁ ×ˢ B₂)).Nonempty :=
    inter_multiDividing_left_of_rectClosure htA htB hR hsd hB₁ hB₂ hC₁ hRB
      (hSC.mono (Set.inter_subset_inter_right _ (Set.prod_mono_right hC₂sub)))
  have hinv_rect : ∀ {c₁ c₂}, (c₁, c₂) ∈ (linkedRel R).comp R →
      (c₂, c₁) ∈ (linkedRel R.inv).comp R.inv := by
    rintro c₁ c₂ ⟨a, ⟨m, hm⟩, hac₂⟩
    have hstep : ∀ n {x y z}, (x, y) ∈ relPow (R.comp R.inv) n → (y, z) ∈ R →
        (z, x) ∈ (linkedRel R.inv).comp R.inv := fun n => by
      induction n with
      | zero =>
        intro x y z hxy hyz
        have h : x = y := SetRel.mem_id.mp hxy
        exact ⟨z, linkedRel_refl R.inv z, h ▸ hyz⟩
      | succ n ih =>
        intro x y z ⟨u, hxu, w, huw, hyw⟩ hyz
        obtain ⟨b, hwb, hbx⟩ := ih hxu huw
        exact ⟨b, linkedRel_trans ⟨1, z, rfl, y, hyz, hyw⟩ hwb, hbx⟩
    exact hstep m hm hac₂
  have hres := inter_multiDividing_left_of_rectClosure htB htA
    (isSubalg_inv hR) ⟨hsd.2, hsd.1⟩ hB₂ hC₁gs hC₂
    (hCB.elim fun ⟨a, b⟩ h => ⟨(b, a), h.1, h.2.2, h.2.1⟩)
    (hSC.elim fun ⟨a, b⟩ h => ⟨(b, a), hinv_rect h.1, h.2.2, h.2.1⟩)
  exact hres.elim fun ⟨b, a⟩ h => ⟨(a, b), h.1, h.2.2, h.2.1⟩

end

end Cslib.Logic.Polymorphism.IdemAlg
