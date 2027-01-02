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

/-!
# Global Strong Subalgebras: Internal Chains and Pullback/Bridge Helpers

Internal submodule (`public import`ed by `StrongSubalg.Intersection` and imported privately into
`CslibFrontier.Logics.Polymorphism.StrongSubalg`, never re-exported) defining the right-snoc chain
predicate `IsGlobalStrongChain A k ω B C`—recording both step count `k` and the accumulated
intersection `ω` of all dividing congruences along the chain—together with shared homomorphism
pullback and bridge construction helpers consumed by `StrongSubalg.Intersection` and `StrongSubalg`.

## Main definitions

* `Cslib.Logic.Polymorphism.IdemAlg.IsGlobalStrongChain`: right-snoc global strong chain tracking
  step count `k` and accumulated dividing-congruence intersection `ω`.

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.IsGlobalStrongChain.isCong_omega`
* `Cslib.Logic.Polymorphism.IdemAlg.IsGlobalStrongChain.toGlobalStrongSubalg`
* `Cslib.Logic.Polymorphism.IdemAlg.IsGlobalStrongChain.rel_of_mem`
* `Cslib.Logic.Polymorphism.IdemAlg.IsGlobalStrongSubalg.exists_chain`
* `Cslib.Logic.Polymorphism.IdemAlg.IsGlobalStrongChain.exists_first_fail`
* `Cslib.Logic.Polymorphism.IdemAlg.isDividingCong_preimage_of_surjHom`
* `Cslib.Logic.Polymorphism.IdemAlg.exists_bridge_of_cong_inter_eq`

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

/-! ### Internal chain predicate (not re-exported by `StrongSubalg`) -/

public section

/-- Right-snoc global strong chain from `B` to `C` of length `k`, accumulating in `ω` the
intersection of all dividing congruences used along the chain (`Set.univ` when none occur). -/
inductive IsGlobalStrongChain {sig : AlgSig.{w}} {α : Type u}
    (A : IdemAlg sig α) : ℕ → SetRel α α → Set α → Set α → Prop
  | refl {B : Set α} (hB_ne : B.Nonempty) (hB : A.IsSubalg B) :
      IsGlobalStrongChain A 0 Set.univ B B
  | stepBinAbs {k : ℕ} {ω : SetRel α α} {B B₁ C : Set α}
      (hprev : IsGlobalStrongChain A k ω B B₁)
      (hB₁ : A.IsSubalg B₁) (hCne : C.Nonempty) (hCss : C ⊂ B₁)
      (hba : hB₁.subtypeAlg.IsBinAbsorbing (Subtype.val ⁻¹' C)) :
      IsGlobalStrongChain A (k + 1) ω B C
  | stepCentral {k : ℕ} {ω : SetRel α α} {B B₁ C : Set α}
      (hprev : IsGlobalStrongChain A k ω B B₁)
      (hB₁ : A.IsSubalg B₁) (hCne : C.Nonempty) (hCss : C ⊂ B₁)
      (hc : hB₁.subtypeAlg.IsCentralSubalg (Subtype.val ⁻¹' C)) :
      IsGlobalStrongChain A (k + 1) ω B C
  | stepBoth {k : ℕ} {ω : SetRel α α} {B B₁ C : Set α}
      (hprev : IsGlobalStrongChain A k ω B B₁)
      (hB₁ : A.IsSubalg B₁) (hCne : C.Nonempty) (hCss : C ⊂ B₁) (hC : A.IsSubalg C)
      {G : Set B₁} (hGne : G.Nonempty) (hGsub : G ⊆ Subtype.val ⁻¹' C)
      (hGba : hB₁.subtypeAlg.IsBinAbsorbing G) (hGc : hB₁.subtypeAlg.IsCentralSubalg G) :
      IsGlobalStrongChain A (k + 1) ω B C
  | stepDiv {k : ℕ} {ω σ : SetRel α α} {B B₁ C : Set α}
      (hprev : IsGlobalStrongChain A k ω B B₁)
      (hdiv : A.IsDividingStep σ B₁ C) :
      IsGlobalStrongChain A (k + 1) (ω ∩ σ) B C

/-- The accumulated dividing-congruence intersection `ω` of a chain is a congruence on `A`. -/
theorem IsGlobalStrongChain.isCong_omega {sig : AlgSig.{w}} {α : Type u}
    {A : IdemAlg sig α} {k : ℕ} {ω : SetRel α α} {B C : Set α}
    (hc : IsGlobalStrongChain A k ω B C) : A.IsCong ω := by
  induction hc with
  | refl _ _ => exact isCong_univ A
  | stepBinAbs _ _ _ _ _ ih => exact ih
  | stepCentral _ _ _ _ _ ih => exact ih
  | stepBoth _ _ _ _ _ _ _ _ _ ih => exact ih
  | stepDiv _ hdiv ih => exact ih.inter hdiv.1.1.1

/-- A single global strong step yields a one-step global strong chain. -/
theorem IsGlobalStrongStep.toGlobalStrongSubalg {sig : AlgSig.{w}} {α : Type u}
    {A : IdemAlg sig α} {B C : Set α} (h : A.IsGlobalStrongStep B C) :
    A.IsGlobalStrongSubalg B C :=
  .step h (.refl h.2.1 h.2.2.2.1)

/-- Every `IsGlobalStrongChain` forgets to `IsGlobalStrongSubalg`. -/
theorem IsGlobalStrongChain.toGlobalStrongSubalg {sig : AlgSig.{w}} {α : Type u}
    {A : IdemAlg sig α} {k : ℕ} {ω : SetRel α α} {B C : Set α}
    (hc : IsGlobalStrongChain A k ω B C) : A.IsGlobalStrongSubalg B C := by
  induction hc with
  | refl hB_ne hB =>
    exact .refl hB_ne hB
  | stepBinAbs _ hB₁ hCne hCss hba ih =>
    have hC : A.IsSubalg _ := fun n f x hx =>
      hba.choose_spec.1 n f (fun i => ⟨x i, hCss.subset (hx i)⟩) hx
    exact ih.trans (.step ⟨hB₁, hCne, hCss, hC, Or.inl hba⟩ (.refl hCne hC))
  | stepCentral _ hB₁ hCne hCss hc ih =>
    have hC : A.IsSubalg _ := fun n f x hx =>
      hc.1.choose_spec.choose_spec.1 n f (fun i => ⟨x i, hCss.subset (hx i)⟩) hx
    exact ih.trans (.step ⟨hB₁, hCne, hCss, hC, Or.inr (Or.inl hc)⟩ (.refl hCne hC))
  | stepBoth _ hB₁ hCne hCss hC hGne hGsub hGba hGc ih =>
    exact ih.trans
      (.step ⟨hB₁, hCne, hCss, hC, Or.inr (Or.inr (Or.inl ⟨_, hGne, hGsub, hGba, hGc⟩))⟩
        (.refl hCne hC))
  | stepDiv _ hdiv ih =>
    have hs := hdiv.toGlobalStrongStep
    exact ih.trans (.step hs (.refl hs.2.1 hs.2.2.2.1))

/-- Every pair of elements in the terminal set `C` of a chain is related by `ω`. -/
theorem IsGlobalStrongChain.rel_of_mem {sig : AlgSig.{w}} {α : Type u}
    {A : IdemAlg sig α} {k : ℕ} {ω : SetRel α α} {B C : Set α}
    (hc : IsGlobalStrongChain A k ω B C) {c₁ c₂ : α} (h₁ : c₁ ∈ C) (h₂ : c₂ ∈ C) :
    (c₁, c₂) ∈ ω := by
  induction hc with
  | refl _ _ => trivial
  | stepBinAbs _ _ _ hCss _ ih => exact ih (hCss.subset h₁) (hCss.subset h₂)
  | stepCentral _ _ _ hCss _ ih => exact ih (hCss.subset h₁) (hCss.subset h₂)
  | stepBoth _ _ _ hCss _ _ _ _ _ ih => exact ih (hCss.subset h₁) (hCss.subset h₂)
  | stepDiv _ hdiv ih =>
    obtain ⟨⟨hirr, _⟩, _, _, rfl⟩ := hdiv
    exact ⟨ih h₁.1 h₂.1, hirr.1.1.trans (hirr.1.1.symm h₁.2) h₂.2⟩

/-- Every global strong chain admits an explicit right-snoc witness tracking its dividing
congruences. -/
theorem IsGlobalStrongSubalg.exists_chain {sig : AlgSig.{w}} {α : Type u}
    {A : IdemAlg sig α} {B C : Set α} (h : A.IsGlobalStrongSubalg B C) :
    ∃ k ω, IsGlobalStrongChain A k ω B C := by
  have hcons : ∀ {B₁ C : Set α} {k : ℕ} {ω : SetRel α α},
      IsGlobalStrongChain A k ω B₁ C →
      ∀ {B : Set α}, A.IsGlobalStrongStep B B₁ →
      ∃ ω', IsGlobalStrongChain A (k + 1) ω' B C := by
    intro B₁ C k ω hc
    induction hc with
    | refl _ _ =>
      intro B hstep
      obtain ⟨hB, hne, hss, hC, hkind⟩ := hstep
      have h0 : IsGlobalStrongChain A 0 Set.univ B B := .refl (hne.mono hss.subset) hB
      rcases hkind with hba | hc' | ⟨G, hGne, hGsub, hGba, hGc⟩ | ⟨σ, hdiv⟩
      · exact ⟨Set.univ, .stepBinAbs h0 hB hne hss hba⟩
      · exact ⟨Set.univ, .stepCentral h0 hB hne hss hc'⟩
      · exact ⟨Set.univ, .stepBoth h0 hB hne hss hC hGne hGsub hGba hGc⟩
      · exact ⟨Set.univ ∩ σ, .stepDiv h0 hdiv⟩
    | stepBinAbs _ hB₁ hCne hCss hba ih =>
      intro B hstep
      obtain ⟨ω', h'⟩ := ih hstep
      exact ⟨ω', .stepBinAbs h' hB₁ hCne hCss hba⟩
    | stepCentral _ hB₁ hCne hCss hc' ih =>
      intro B hstep
      obtain ⟨ω', h'⟩ := ih hstep
      exact ⟨ω', .stepCentral h' hB₁ hCne hCss hc'⟩
    | stepBoth _ hB₁ hCne hCss hC hGne hGsub hGba hGc ih =>
      intro B hstep
      obtain ⟨ω', h'⟩ := ih hstep
      exact ⟨ω', .stepBoth h' hB₁ hCne hCss hC hGne hGsub hGba hGc⟩
    | @stepDiv _ _ σ _ _ _ _ hdiv ih =>
      intro B hstep
      obtain ⟨ω', h'⟩ := ih hstep
      exact ⟨ω' ∩ σ, .stepDiv h' hdiv⟩
  induction h with
  | refl hne hB => exact ⟨0, Set.univ, .refl hne hB⟩
  | step hs _ ih =>
    obtain ⟨k, ω, hc⟩ := ih
    obtain ⟨ω', hc'⟩ := hcons hc hs
    exact ⟨k + 1, ω', hc'⟩

/-- Along a chain from `B` to `C`, if a predicate `P` holds on `B` and fails on `C`, some single
step `E → F` witnesses the transition from `P` to `¬ P`, either as a dividing step along some
congruence `σ ⊇ ω` or as a binary-absorbing, central, or S-type step. -/
theorem IsGlobalStrongChain.exists_first_fail {sig : AlgSig.{w}} {α : Type u}
    {A : IdemAlg sig α} {k : ℕ} {ω : SetRel α α} {B C : Set α}
    (hc : IsGlobalStrongChain A k ω B C) {P : Set α → Prop} (hPB : P B) (hPC : ¬ P C) :
    ∃ E F : Set α, A.IsGlobalStrongSubalg B E ∧ A.IsGlobalStrongSubalg F C ∧
      A.IsGlobalStrongStep E F ∧ P E ∧ ¬ P F ∧
      ((∃ σ : SetRel α α, ω ⊆ σ ∧ A.IsDividingStep σ E F) ∨
       ∃ hE : A.IsSubalg E, hE.subtypeAlg.IsBinAbsorbing (Subtype.val ⁻¹' F) ∨
         hE.subtypeAlg.IsCentralSubalg (Subtype.val ⁻¹' F) ∨
         ∃ G : Set E, G.Nonempty ∧ G ⊆ Subtype.val ⁻¹' F ∧
           hE.subtypeAlg.IsBinAbsorbing G ∧ hE.subtypeAlg.IsCentralSubalg G) := by
  induction hc with
  | refl _ _ => exact (hPC hPB).elim
  | @stepBinAbs _ _ _ B₁ C hprev hB₁ hCne hCss hba ih =>
    have hC : A.IsSubalg C := fun n f x hx =>
      hba.choose_spec.1 n f (fun i => ⟨x i, hCss.subset (hx i)⟩) hx
    have hs : A.IsGlobalStrongStep B₁ C := ⟨hB₁, hCne, hCss, hC, Or.inl hba⟩
    by_cases hPB₁ : P B₁
    · exact ⟨B₁, C, hprev.toGlobalStrongSubalg, .refl hCne hC, hs, hPB₁, hPC,
        Or.inr ⟨hB₁, Or.inl hba⟩⟩
    · obtain ⟨E, F, hBE, hFB₁, hEF, hPE, hPF, hkind⟩ := ih hPB hPB₁
      exact ⟨E, F, hBE, hFB₁.trans (.step hs (.refl hCne hC)), hEF, hPE, hPF, hkind⟩
  | @stepCentral _ _ _ B₁ C hprev hB₁ hCne hCss hc' ih =>
    have hC : A.IsSubalg C := fun n f x hx =>
      hc'.1.choose_spec.choose_spec.1 n f (fun i => ⟨x i, hCss.subset (hx i)⟩) hx
    have hs : A.IsGlobalStrongStep B₁ C := ⟨hB₁, hCne, hCss, hC, Or.inr (Or.inl hc')⟩
    by_cases hPB₁ : P B₁
    · exact ⟨B₁, C, hprev.toGlobalStrongSubalg, .refl hCne hC, hs, hPB₁, hPC,
        Or.inr ⟨hB₁, Or.inr (Or.inl hc')⟩⟩
    · obtain ⟨E, F, hBE, hFB₁, hEF, hPE, hPF, hkind⟩ := ih hPB hPB₁
      exact ⟨E, F, hBE, hFB₁.trans (.step hs (.refl hCne hC)), hEF, hPE, hPF, hkind⟩
  | @stepBoth _ _ _ B₁ C hprev hB₁ hCne hCss hC G hGne hGsub hGba hGc ih =>
    have hs : A.IsGlobalStrongStep B₁ C :=
      ⟨hB₁, hCne, hCss, hC, Or.inr (Or.inr (Or.inl ⟨G, hGne, hGsub, hGba, hGc⟩))⟩
    by_cases hPB₁ : P B₁
    · exact ⟨B₁, C, hprev.toGlobalStrongSubalg, .refl hCne hC, hs, hPB₁, hPC,
        Or.inr ⟨hB₁, Or.inr (Or.inr ⟨G, hGne, hGsub, hGba, hGc⟩)⟩⟩
    · obtain ⟨E, F, hBE, hFB₁, hEF, hPE, hPF, hkind⟩ := ih hPB hPB₁
      exact ⟨E, F, hBE, hFB₁.trans (.step hs (.refl hCne hC)), hEF, hPE, hPF, hkind⟩
  | @stepDiv _ _ σ _ B₁ C hprev hdiv ih =>
    have hs := hdiv.toGlobalStrongStep
    by_cases hPB₁ : P B₁
    · exact ⟨B₁, C, hprev.toGlobalStrongSubalg, .refl hs.2.1 hs.2.2.2.1, hs, hPB₁, hPC,
        Or.inl ⟨σ, Set.inter_subset_right, hdiv⟩⟩
    · obtain ⟨E, F, hBE, hFB₁, hEF, hPE, hPF, hkind⟩ := ih hPB hPB₁
      exact ⟨E, F, hBE, hFB₁.trans (.step hs (.refl hs.2.1 hs.2.2.2.1)), hEF, hPE, hPF,
        hkind.imp (fun ⟨σ', hsub, hd⟩ => ⟨σ', Set.inter_subset_left.trans hsub, hd⟩) id⟩

/-! ### Shared pullback and bridge helpers -/

/-- Pulling back a dividing congruence along a surjective homomorphism preserves dividingness. -/
theorem isDividingCong_preimage_of_surjHom {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    {A : IdemAlg sig α} {A' : IdemAlg sig β} (f : α → β)
    (hf : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → α),
      f (A.op g x) = A'.op g (f ∘ x))
    (hsurj : Function.Surjective f) {σ' : SetRel β β} {B' : Set β}
    (hdiv : A'.IsDividingCong σ' B') :
    A.IsDividingCong {p : α × α | (f p.1, f p.2) ∈ σ'} (f ⁻¹' B') := by
  obtain ⟨hirr', hcov', ⟨b₁, hb₁, b₂, hb₂, hne'⟩, hB', hσB', hBAF', hCF'⟩ := hdiv
  have hirr := hirr'.preimage_of_surjHom f hf hsurj
  have hB : A.IsSubalg (f ⁻¹' B') := hB'.preimage f hf
  have hσB := hirr.1.restrict hB
  let ff : α × α → β × β := Prod.map f f
  have hff : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → α × α),
      ff ((A.prod A).op g x) = (A'.prod A').op g (ff ∘ x) :=
    fun g x => Prod.ext (hf g (Prod.fst ∘ x)) (hf g (Prod.snd ∘ x))
  let e : Quotient hσB.setoid ≃ Quotient hσB'.setoid :=
    Equiv.ofBijective
      (Quotient.lift (fun x : f ⁻¹' B' => Quotient.mk hσB'.setoid ⟨f x.val, x.property⟩)
        fun _ _ h => Quotient.sound h)
      ⟨fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun _ _ h =>
          Quotient.sound (Quotient.exact (s := hσB'.setoid) h),
       fun q => Quotient.inductionOn q fun ⟨b, hb⟩ => by
          obtain ⟨a, rfl⟩ := hsurj b
          exact ⟨Quotient.mk hσB.setoid ⟨a, hb⟩, rfl⟩⟩
  have he : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → Quotient hσB.setoid),
      e (hσB.quotAlg.op g x) = hσB'.quotAlg.op g (e ∘ x) :=
    fun g x => hσB.quotAlg_lift_hom hσB' (fun x : f ⁻¹' B' => (⟨f x.val, x.property⟩ : B'))
      (fun g' u => Subtype.ext (hf g' (Subtype.val ∘ u))) (fun _ _ h => h) g x
  have hBAF := hBAF'.of_surjHom e.symm (equiv_symm_hom e he) e.symm.surjective
  have hCF := hCF'.of_surjHom e.symm (equiv_symm_hom e he) e.symm.surjective
  refine ⟨hirr, ?_, ?_, hB, hσB, hBAF, hCF⟩
  · rintro ⟨a₁, a₂⟩ ⟨ha₁, ha₂⟩ S ⟨hSsub, hSstab, hSss⟩
    have hS'stab : IsStableRel σ' (ff '' S) := by
      rintro c₁ c₂ c₁' c₂' ⟨⟨x₁, x₂⟩, hx, hfx⟩ hc₁ hc₂
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfx
      obtain ⟨x₁', rfl⟩ := hsurj c₁'
      obtain ⟨x₂', rfl⟩ := hsurj c₂'
      exact ⟨(x₁', x₂'), hSstab x₁ x₂ x₁' x₂' hx hc₁ hc₂, rfl⟩
    have hS'ss : σ' ⊂ ff '' S := Set.ssubset_iff_subset_ne.mpr
      ⟨fun ⟨c₁, c₂⟩ hc => by
          obtain ⟨x₁, rfl⟩ := hsurj c₁
          obtain ⟨x₂, rfl⟩ := hsurj c₂
          exact ⟨(x₁, x₂), hSss.subset hc, rfl⟩,
       fun heq => let ⟨p, hpS, hpnot⟩ := Set.exists_of_ssubset hSss
          hpnot (heq.symm ▸ ⟨p, hpS, rfl⟩)⟩
    obtain ⟨⟨x₁, x₂⟩, hxS, hfx⟩ :=
      (hcov' (show (f a₁, f a₂) ∈ B' ×ˢ B' from ⟨ha₁, ha₂⟩)) (ff '' S)
        ⟨hSsub.image ff hff, hS'stab, hS'ss⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj hfx
    exact hSstab x₁ x₂ a₁ a₂ hxS
      (show (f x₁, f a₁) ∈ σ' from h1 ▸ hirr'.1.1.refl _)
      (show (f x₂, f a₂) ∈ σ' from h2 ▸ hirr'.1.1.refl _)
  · obtain ⟨a₁, rfl⟩ := hsurj b₁
    obtain ⟨a₂, rfl⟩ := hsurj b₂
    exact ⟨a₁, hb₁, a₂, hb₂, hne'⟩

/-- Two congruences `σ₁, σ₂` sharing the same intersection with a congruence `ω ⊈ σ₁` admit a
congruence bridge `δ` whose diagonal trace equals `σ₁.comp σ₂`. -/
theorem exists_bridge_of_cong_inter_eq {sig : AlgSig.{w}} {α : Type u} {A : IdemAlg sig α}
    {ω σ₁ σ₂ : SetRel α α} (hω : A.IsCong ω) (hσ₁ : A.IsCong σ₁) (hσ₂ : A.IsCong σ₂)
    (heq : ω ∩ σ₁ = ω ∩ σ₂) (hne : ∃ a b : α, (a, b) ∈ ω ∧ (a, b) ∉ σ₁) :
    ∃ δ : SetRel (α × α) (α × α), IsCongBridge A A σ₁ σ₂ δ ∧ bridgeDiag δ = σ₁.comp σ₂ := by
  let δ : SetRel (α × α) (α × α) :=
    {p | ∃ u₁ u₂ : α,
      (p.1.1, u₁) ∈ σ₁ ∧ (u₁, p.2.1) ∈ σ₂ ∧
      (p.1.2, u₂) ∈ σ₁ ∧ (u₂, p.2.2) ∈ σ₂ ∧
      (u₁, u₂) ∈ ω}
  refine ⟨δ,
    { isSubalg := fun _ f _ hx => by
        choose u₁ u₂ h1 h2 h3 h4 h5 using hx
        exact ⟨A.op f u₁, A.op f u₂,
          hσ₁.2.op_mem f _ h1, hσ₂.2.op_mem f _ h2,
          hσ₁.2.op_mem f _ h3, hσ₂.2.op_mem f _ h4,
          hω.2.op_mem f _ h5⟩
      saturated := fun _ _ _ _ _ _ _ _ ⟨u₁, u₂, h1, h2, h3, h4, h5⟩ ha₁ ha₂ hb₁ hb₂ =>
        ⟨u₁, u₂,
          hσ₁.1.trans (hσ₁.1.symm ha₁) h1, hσ₂.1.trans h2 hb₁,
          hσ₁.1.trans (hσ₁.1.symm ha₂) h3, hσ₂.1.trans h4 hb₂, h5⟩
      mem_iff := fun a₁ a₂ b₁ b₂ ⟨u₁, u₂, h1, h2, h3, h4, h5⟩ => by
        have hmid : (u₁, u₂) ∈ σ₁ ↔ (u₁, u₂) ∈ σ₂ :=
          ⟨fun h => (heq ▸ ⟨h5, h⟩ : (u₁, u₂) ∈ ω ∩ σ₂).2,
           fun h => (heq.symm ▸ ⟨h5, h⟩ : (u₁, u₂) ∈ ω ∩ σ₁).2⟩
        exact ⟨fun ha => hσ₂.1.trans (hσ₂.1.symm h2)
            (hσ₂.1.trans (hmid.mp (hσ₁.1.trans (hσ₁.1.symm h1) (hσ₁.1.trans ha h3))) h4),
          fun hb => hσ₁.1.trans h1
            (hσ₁.1.trans (hmid.mpr (hσ₂.1.trans h2 (hσ₂.1.trans hb (hσ₂.1.symm h4))))
              (hσ₁.1.symm h3))⟩
      diag_left := fun a =>
        ⟨a, a, a, hσ₁.1.refl a, hσ₂.1.refl a, hσ₁.1.refl a, hσ₂.1.refl a, hω.1.refl a⟩
      diag_right := fun b =>
        ⟨b, b, b, hσ₁.1.refl b, hσ₂.1.refl b, hσ₁.1.refl b, hσ₂.1.refl b, hω.1.refl b⟩
      swap := fun _ _ _ _ ⟨u₁, u₂, h1, h2, h3, h4, h5⟩ =>
        ⟨u₂, u₁, h3, h4, h1, h2, hω.1.symm h5⟩
      nontrivial := let ⟨a, b, hab, hnot⟩ := hne
        ⟨a, b, a, b,
          ⟨a, b, hσ₁.1.refl a, hσ₂.1.refl a, hσ₁.1.refl b, hσ₂.1.refl b, hab⟩, hnot⟩ },
    Set.ext fun ⟨a, b⟩ =>
      ⟨fun ⟨u₁, _, h1, h2, _, _, _⟩ => ⟨u₁, h1, h2⟩,
       fun ⟨u, h1, h2⟩ => ⟨u, u, h1, h2, h1, h2, hω.1.refl u⟩⟩⟩

end

end Cslib.Logic.Polymorphism.IdemAlg
