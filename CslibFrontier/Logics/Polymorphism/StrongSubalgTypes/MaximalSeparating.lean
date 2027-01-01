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

import CslibFrontier.Logics.Polymorphism.StrongSubalg

/-!
# Typed Global Strong Subalgebras: Maximal Separating Congruences

Internal submodule (imported privately by `CslibFrontier.Logics.Polymorphism.StrongSubalgTypes`,
never re-exported) establishing the unified maximal separating congruence characterization
`maximal_separating_of_bridgeClosed` for any congruence-bridge-closed predicate `P` on irreducible
congruences.

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.maximal_separating_of_bridgeClosed`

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

/-! ### Pinning congruences and bridge-closed separation (file-local) -/

/-- A congruence `ω` pins `B` above if `P ω` holds and `ω` divides some global strong subalgebra
`E ⊇ B`. -/
def AbovePin {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) (P : SetRel α α → Prop)
    (B : Set α) (ω : SetRel α α) : Prop :=
  P ω ∧ ∃ E, A.IsGlobalStrongSubalg Set.univ E ∧ B ⊆ E ∧ A.IsDividingCong ω E

/-- Backward closure of a predicate `P` on irreducible congruences along congruence bridges. -/
def FollowsBridges {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α)
    (P : SetRel α α → Prop) : Prop :=
  ∀ {θ ω : SetRel α α}, A.IsIrredCong θ → A.IsIrredCong ω → P ω →
    ∀ δ, IsCongBridge A A θ ω δ → P θ

/-- Intersection of all `P`-pinning congruences above `B`. -/
def pinCongRel {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) (P : SetRel α α → Prop)
    (B : Set α) : SetRel α α :=
  {q | ∀ ω, AbovePin A P B ω → q ∈ ω}

/-- `pinCongRel A P B` is a congruence of `A`. -/
theorem isCong_pinCongRel {sig : AlgSig.{w}} {α : Type u} {A : IdemAlg sig α}
    {P : SetRel α α → Prop} (B : Set α) : A.IsCong (pinCongRel A P B) := by
  have con : ∀ ω, AbovePin A P B ω → A.IsCong ω := fun _ ⟨_, _, _, _, h⟩ => h.1.1
  exact ⟨⟨fun _ ω h => (con ω h).1.refl _, fun h ω hw => (con ω hw).1.symm (h ω hw),
      fun h h' ω hw => (con ω hw).1.trans (h ω hw) (h' ω hw)⟩,
    fun _ g x hx ω hw => (con ω hw).2.op_mem g x (fun j => hx j ω hw)⟩

/-- Any homomorphic image of a global strong subalgebra `B` whose kernel on `B` contains
`pinCongRel A P B` is S-free. -/
theorem isSFree_image_of_pinCongRel {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) {B : Set α}
    (hB : A.IsGlobalStrongSubalg Set.univ B) {P : SetRel α α → Prop}
    {β : Type v} {Q : IdemAlg sig β} (f : α → β)
    (hf : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → α),
      f (A.op g x) = Q.op g (f ∘ x)) (hI : Q.IsSubalg (f '' B))
    (hker : ∀ b ∈ B, ∀ x ∈ B, (∀ ω, AbovePin A P B ω → (b, x) ∈ ω) → f b = f x) :
    hI.subtypeAlg.IsSFree := by
  rintro G ⟨⟨_, b, hb, rfl⟩, hg⟩ hne ⟨hba, hc⟩
  let π : B → ↥(f '' B) := fun x => ⟨f x.val, x.val, x.property, rfl⟩
  have hom : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → B),
      π (hB.isSubalg_right.subtypeAlg.op g x) = hI.subtypeAlg.op g (π ∘ x) :=
    fun g x => Subtype.ext (hf g (Subtype.val ∘ x))
  apply hne
  apply Set.eq_univ_of_forall
  rintro ⟨_, a, ha, rfl⟩
  let S : Set (Set α) := {D | ∃ ω E, P ω ∧ A.IsGlobalStrongSubalg Set.univ E ∧
    B ⊆ E ∧ A.IsDividingCong ω E ∧ D = {x ∈ E | (a, x) ∈ ω}}
  have hs : ∀ D ∈ S, A.IsGlobalStrongSubalg Set.univ D := by
    rintro _ ⟨ω, E, _, hE, he, hd, rfl⟩
    have h := IsDividingStep.toGlobalStrongStep (σ := ω) (B := E)
      (C := {x ∈ E | (a, x) ∈ ω}) (A := A) ⟨hd, a, he ha, rfl⟩
    exact hE.trans (.step h (.refl h.2.1 h.2.2.2.1))
  have haS : a ∈ ⋂₀ S := by
    rintro _ ⟨ω, E, _, _, he, hd, rfl⟩; exact ⟨he ha, hd.1.1.1.refl _⟩
  have hD := isGlobalStrongSubalg_inter_sInter ht hB S hs ⟨a, ha, haS⟩
  obtain ⟨x, hx, hxD⟩ := nonempty_inter_of_binAbs_central ht hB hD ⟨a, ha, ha, haS⟩
    hB.isSubalg_right (G := π ⁻¹' G) ⟨⟨b, hb⟩, hg⟩ (hba.preimage π hom) (hc.preimage π hom)
  have heq : π x = ⟨f a, a, ha, rfl⟩ := Subtype.ext (hker a ha x.val x.property fun ω hω =>
    let ⟨hp, E, hE, he, hd⟩ := hω
    (show x.val ∈ {z ∈ E | (a, z) ∈ ω} from hxD.2 _ ⟨ω, E, hp, hE, he, hd, rfl⟩).2).symm
  exact heq ▸ hx

/-- If a global strong step `F < E` meets `Y` and `E` meets `Y ∩ ⋂₀ S` while `F` misses
`Y ∩ ⋂₀ S`, where `S` consists of `P`-dividing steps from global strong supersets of `Y`, then
`F < E` is itself a `P`-dividing step. -/
theorem exists_dividingStep_of_disjoint_sInter {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} {P : SetRel α α → Prop} (ht : A.HasTaylorTerm)
    (hp : FollowsBridges A P) {E F Y : Set α}
    (hE : A.IsGlobalStrongSubalg Set.univ E) (hs : A.IsGlobalStrongStep E F)
    (hY : A.IsGlobalStrongSubalg Set.univ Y) (hFY : (F ∩ Y).Nonempty)
    (S : Set (Set α))
    (hS : ∀ D ∈ S, ∃ ω T, P ω ∧ A.IsGlobalStrongSubalg Set.univ T ∧ Y ⊆ T ∧
      A.IsDividingStep ω T D)
    (hex : (E ∩ (Y ∩ ⋂₀ S)).Nonempty) (hno : ¬ (F ∩ (Y ∩ ⋂₀ S)).Nonempty) :
    ∃ θ, P θ ∧ A.IsDividingStep θ E F := by
  induction S, Set.toFinite S using Set.Finite.induction_on with
  | empty => rw [Set.sInter_empty, Set.inter_univ] at hno; exact (hno hFY).elim
  | @insert D S _ _ ih =>
    rw [Set.sInter_insert, Set.inter_left_comm Y D] at hex hno
    have hrest := fun U (hu : U ∈ S) => hS U (Set.mem_insert_of_mem _ hu)
    obtain ⟨x, hx, hxD, hxZ⟩ := hex
    by_cases hF : (F ∩ (Y ∩ ⋂₀ S)).Nonempty
    · have hZ := isGlobalStrongSubalg_inter_sInter ht hY S (fun U hu => by
        obtain ⟨_, _, _, ht', _, hd⟩ := hrest U hu
        have st := hd.toGlobalStrongStep
        exact ht'.trans (.step st (.refl st.2.1 st.2.2.2.1))) ⟨x, hxZ⟩
      obtain ⟨ω, T, hw, hT, hy, hd⟩ := hS D (Set.mem_insert_self _ _)
      rcases isDividingStep_inter_strong ht hT hZ hd ⟨x, hxD, hxZ⟩ with heq | hdiv
      · obtain ⟨z, hz, hzZ⟩ := hF
        exact (hno ⟨z, hz, heq.symm ▸ (⟨hy hzZ.1, hzZ⟩ : z ∈ T ∩ (Y ∩ ⋂₀ S))⟩).elim
      have hTZ := hZ.trans (isGlobalStrongSubalg_inter_right ht hT hZ ⟨x, hy hxZ.1, hxZ⟩)
      obtain ⟨z₀, hz₀, hz₀Z⟩ := hF
      have hFT : (F ∩ (T ∩ (Y ∩ ⋂₀ S))).Nonempty := ⟨z₀, hz₀, hy hz₀Z.1, hz₀Z⟩
      have dich := disjoint_globalStrongStep_dichotomy ht hE hTZ hs hdiv.toGlobalStrongStep
        hFT ⟨x, hx, hxD, hxZ⟩ (Set.not_nonempty_iff_eq_empty.mp hno)
      obtain ⟨hnba, hnc⟩ := not_binAbs_or_central_of_isDividingStep hdiv hTZ.isSubalg_right
      rcases dich.1 with ⟨_, _, hba⟩ | ⟨_, _, hc⟩ | ⟨⟨θ, hθ⟩, _⟩
      · exact (hnba hba).elim
      · exact (hnc hc).elim
      · obtain ⟨δ, hδ, _⟩ := dich.2 θ ω hθ hdiv
        exact ⟨θ, hp hθ.1.1 hd.1.1 hw δ hδ, hθ⟩
    · exact ih hrest ⟨x, hx, hxZ⟩ hF

/-- If `c ∈ B` and `y ∈ Y` agree on all `P`-pinning congruences above `B` and `B ∩ Y` is nonempty,
then some point in `B ∩ Y` also agrees with `c` on all `P`-pinning congruences above `B`. -/
theorem exists_mem_inter_pinCongRel {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} {P : SetRel α α → Prop} (ht : A.HasTaylorTerm)
    (hp : FollowsBridges A P) {B Y : Set α}
    (hB : A.IsGlobalStrongSubalg Set.univ B) (hY : A.IsGlobalStrongSubalg Set.univ Y)
    (hmeet : (B ∩ Y).Nonempty) {c : α} (hc : c ∈ B) {y : α} (hy : y ∈ Y)
    (hcy : ∀ ω, AbovePin A P B ω → (c, y) ∈ ω) :
    ∃ x ∈ B ∩ Y, ∀ ω, AbovePin A P B ω → (c, x) ∈ ω := by
  let T : Set (Set α) := {U | ∃ ω E, P ω ∧ A.IsGlobalStrongSubalg Set.univ E ∧
    B ⊆ E ∧ A.IsDividingCong ω E ∧ U = {x | ∃ e ∈ E, (e, x) ∈ ω}}
  let S : Set (Set α) := {D | ∃ ω, AbovePin A P B ω ∧ D = {x | (c, x) ∈ ω}}
  let Z := Y ∩ ⋂₀ T
  have hBZ : (B ∩ Z).Nonempty := by
    obtain ⟨a, ha, haY⟩ := hmeet
    refine ⟨a, ha, haY, ?_⟩
    rintro _ ⟨_, _, _, _, hbe, hd, rfl⟩
    exact ⟨a, hbe ha, hd.1.1.1.refl _⟩
  have hZ : A.IsGlobalStrongSubalg Set.univ Z := by
    apply isGlobalStrongSubalg_inter_sInter ht hY T _ (hBZ.mono Set.inter_subset_right)
    rintro _ ⟨_, _, _, hE, _, hd, rfl⟩
    exact isGlobalStrongSubalg_comp_cong ht hE hd.1.1
  have hS : ∀ D ∈ S, ∃ ω U, P ω ∧ A.IsGlobalStrongSubalg Set.univ U ∧ Z ⊆ U ∧
      A.IsDividingStep ω U D := by
    rintro _ ⟨ω, ⟨hw, E, hE, hbe, hd⟩, rfl⟩
    refine ⟨ω, {x | ∃ e ∈ E, (e, x) ∈ ω}, hw, isGlobalStrongSubalg_comp_cong ht hE hd.1.1,
      fun _ hz => hz.2 _ ⟨ω, E, hw, hE, hbe, hd, rfl⟩, ?_⟩
    have hs : A.IsDividingStep ω E {x ∈ E | (c, x) ∈ ω} := ⟨hd, c, hbe hc, rfl⟩
    have eq : {x | ∃ e ∈ {a ∈ E | (c, a) ∈ ω}, (e, x) ∈ ω} = {x | (c, x) ∈ ω} :=
      Set.ext fun _ => ⟨fun ⟨_, he, hx⟩ => hd.1.1.1.trans he.2 hx,
        fun hx => ⟨c, ⟨hbe hc, hd.1.1.1.refl _⟩, hx⟩⟩
    rw [← eq]
    exact hs.comp_cong hd.1.1 Set.Subset.rfl
  have hyZ : y ∈ Z ∩ ⋂₀ S := by
    refine ⟨⟨hy, ?_⟩, ?_⟩
    · rintro _ ⟨ω, E, hw, hE, hbe, hd, rfl⟩
      exact ⟨c, hbe hc, hcy ω ⟨hw, E, hE, hbe, hd⟩⟩
    · rintro _ ⟨ω, hw, rfl⟩
      exact hcy ω hw
  have go : ∀ E, A.IsGlobalStrongSubalg E B → A.IsGlobalStrongSubalg Set.univ E →
      (E ∩ (Z ∩ ⋂₀ S)).Nonempty → (B ∩ (Z ∩ ⋂₀ S)).Nonempty := fun E h => by
    induction h with
    | refl => exact fun _ he => he
    | @step E F B' st rest ih =>
      intro hE he
      refine ih hB hmeet hc hcy hBZ hZ hS hyZ (hE.trans (.step st (.refl st.2.1 st.2.2.2.1))) ?_
      by_contra hn
      obtain ⟨b, hb, hz⟩ := hBZ
      obtain ⟨θ, hθ, hd⟩ := exists_dividingStep_of_disjoint_sInter ht hp hE st hZ
        ⟨b, rest.subset hb, hz⟩ S hS he hn
      obtain ⟨x, hx, hxZ, hxS⟩ := he
      have hv : (c, x) ∈ θ := hxS _ ⟨θ, ⟨hθ, E, hE, rest.subset.trans st.2.2.1.subset, hd.1⟩, rfl⟩
      obtain ⟨a, _, ha⟩ := hd.2
      have hcf := rest.subset hc
      rw [ha] at hcf
      refine hn ⟨x, ?_, hxZ, hxS⟩
      rw [ha]
      exact ⟨hx, hd.1.1.1.1.trans hcf.2 hv⟩
  obtain ⟨x, hx, hxZ, hxS⟩ := go _ hB (.refl hB.nonempty_left (isSubalg_univ _)) ⟨y, trivial, hyZ⟩
  exact ⟨x, ⟨hx, hxZ.1⟩, fun ω hw => hxS _ ⟨ω, hw, rfl⟩⟩

/-- `pinCongRel A P B` separates a disjoint `P`-multi-dividing reduction `C` of `B` from any
global strong subalgebra `Y` meeting `B`. -/
theorem pinCongRel_separates {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} {P : SetRel α α → Prop} (ht : A.HasTaylorTerm)
    (hp : FollowsBridges A P) {B C Y : Set α}
    (hB : A.IsGlobalStrongSubalg Set.univ B) (hY : A.IsGlobalStrongSubalg Set.univ Y)
    (hC : A.IsMultiDividing P B C) (hmeet : (B ∩ Y).Nonempty) (hdis : ∀ c ∈ C, c ∉ Y) :
    ∀ c ∈ C, ∀ y ∈ Y, (c, y) ∉ pinCongRel A P B := by
  obtain ⟨_, a, _, s, hs, rfl⟩ := hC
  intro c hc y hy h
  obtain ⟨x, ⟨hx, hxy⟩, hall⟩ := exists_mem_inter_pinCongRel ht hp hB hY hmeet hc.1 hy h
  exact hdis x ⟨hx, fun ω hw => (hs ω hw).2.1.1.1.trans (hc.2 ω hw)
    (hall ω ⟨(hs ω hw).1, B, hB, Set.Subset.rfl, (hs ω hw).2⟩)⟩ hxy

/-- Bridge closure descends along a surjective homomorphism `f : A → Q` to the predicate on `Q`
testing `P` on congruence preimages. -/
theorem followsBridges_preimage {sig : AlgSig.{w}} {α : Type u} {A : IdemAlg sig α}
    {P : SetRel α α → Prop} (hp : FollowsBridges A P) {β : Type v} {Q : IdemAlg sig β}
    (f : α → β) (hf : ∀ {n} (g : sig.toLanguage.Functions n) (x : Fin n → α),
      f (A.op g x) = Q.op g (f ∘ x)) (sur : Function.Surjective f) :
    FollowsBridges Q (fun θ => P {p | (f p.1, f p.2) ∈ θ}) := by
  intro θ ω hθ hω hw δ hd
  let ff := Prod.map f f
  have hh : ∀ {n} (g : sig.toLanguage.Functions n) (x : Fin n → α × α),
      ff ((A.prod A).op g x) = (Q.prod Q).op g (ff ∘ x) :=
    fun g x => Prod.ext (hf g (Prod.fst ∘ x)) (hf g (Prod.snd ∘ x))
  apply hp (hθ.preimage_of_surjHom f hf sur) (hω.preimage_of_surjHom f hf sur) hw
    (Prod.map ff ff ⁻¹' δ)
  refine ⟨hd.isSubalg.preimage _ (fun g x => Prod.ext (hh g (Prod.fst ∘ x))
      (hh g (Prod.snd ∘ x))),
    fun a b a' b' c d c' d' => hd.saturated (f a) (f b) (f a') (f b') (f c) (f d) (f c') (f d'),
    fun a b c d => hd.mem_iff (f a) (f b) (f c) (f d), ?_, ?_,
    fun a b c d => hd.swap (f a) (f b) (f c) (f d), ?_⟩
  · intro a; obtain ⟨b, h⟩ := hd.diag_left (f a); obtain ⟨x, rfl⟩ := sur b; exact ⟨x, h⟩
  · intro b; obtain ⟨a, h⟩ := hd.diag_right (f b); obtain ⟨x, rfl⟩ := sur a; exact ⟨x, h⟩
  · obtain ⟨a, b, c, d, h, hne⟩ := hd.nontrivial
    obtain ⟨x, rfl⟩ := sur a; obtain ⟨y, rfl⟩ := sur b
    obtain ⟨z, rfl⟩ := sur c; obtain ⟨t, rfl⟩ := sur d
    exact ⟨x, y, z, t, h, hne⟩

/-- Any maximal congruence `σ` separating `C` from `Y` contains `pinCongRel A P B`. -/
theorem pinCongRel_subset_of_maximal {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} {P : SetRel α α → Prop} (ht : A.HasTaylorTerm)
    (hp : FollowsBridges A P) {B C Y : Set α}
    (hB : A.IsGlobalStrongSubalg Set.univ B) (hY : A.IsGlobalStrongSubalg Set.univ Y)
    (hC : A.IsMultiDividing P B C) (hmeet : (B ∩ Y).Nonempty) {σ : SetRel α α} (hσ : A.IsCong σ)
    (hsep : ∀ c ∈ C, ∀ b ∈ Y, (c, b) ∉ σ)
    (hmax : ∀ θ : SetRel α α, A.IsCong θ → σ ⊆ θ →
      (∀ c ∈ C, ∀ b ∈ Y, (c, b) ∉ θ) → θ = σ) : pinCongRel A P B ⊆ σ := by
  let Ω := pinCongRel A P B
  let R := Ω.comp σ
  have hΩ : A.IsCong Ω := isCong_pinCongRel B
  have hr : ∀ a, (a, a) ∈ R := fun a => ⟨a, hΩ.1.refl a, hσ.1.refl a⟩
  have hs : IsSubdirect R := ⟨fun a => ⟨a, hr a⟩, fun a => ⟨a, hr a⟩⟩
  have sub : (A.prod A).IsSubalg R := isSubalg_comp hΩ.2 hσ.2
  have hL : A.IsCong (linkedRel R) := isCong_linkedRel sub hs.1
  have hRL : R ⊆ linkedRel R := fun ⟨a, b⟩ h => ⟨1, a, rfl, b, h, hr b⟩
  obtain ⟨d, hd, hdY⟩ := hmeet
  have hsep' := pinCongRel_separates ht hp hB (isGlobalStrongSubalg_comp_cong ht hY hσ)
    hC ⟨d, hd, d, hdY, hσ.1.refl d⟩ (fun c hc ⟨b, hb, h⟩ => hsep c hc b hb (hσ.1.symm h))
  have hY' : A.IsMultiDividing (fun _ => True) Y Y :=
    ⟨hY.isSubalg_right, d, hdY, ∅, by simp, by ext; simp⟩
  have hC' : A.IsMultiDividing (fun _ => True) B C :=
    let ⟨h, a, ha, s, hp', he⟩ := hC; ⟨h, a, ha, s, fun w hw => ⟨trivial, (hp' w hw).2⟩, he⟩
  have eq := hmax (linkedRel R) hL (fun ⟨x, _⟩ h => hRL ⟨x, hΩ.1.refl x, h⟩) (fun c hc y hy h => by
    obtain ⟨⟨a, b⟩, ⟨z, haz, hzb⟩, ha, hb⟩ := inter_multiDividing_nonempty_of_rectClosure
      ht ht sub hs hB hY hC' hY' ⟨(d, d), hr d, hd, hdY⟩ ⟨(c, y), ⟨y, h, hr y⟩, hc, hy⟩
    exact hsep' a ha z ⟨b, hb, hσ.1.symm hzb⟩ haz)
  exact fun ⟨_, b⟩ h => eq ▸ hRL ⟨b, h, hσ.1.refl b⟩

/-- Once `pinCongRel A P B ⊆ σ`, passing to `A / σ` builds a separating congruence `Ω ⊇ σ`
containing the intersection of all `P`-pinning congruences above `B` that also contain `σ`. -/
theorem exists_quotientPinCong {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} {P : SetRel α α → Prop} (ht : A.HasTaylorTerm)
    (hp : FollowsBridges A P) {B C Y : Set α}
    (hB : A.IsGlobalStrongSubalg Set.univ B) (hY : A.IsGlobalStrongSubalg Set.univ Y)
    (hC : A.IsMultiDividing P B C) (hmeet : (B ∩ Y).Nonempty) {σ : SetRel α α} (hσ : A.IsCong σ)
    (hsep : ∀ c ∈ C, ∀ b ∈ Y, (c, b) ∉ σ) (hle : pinCongRel A P B ⊆ σ) :
    ∃ Ω : SetRel α α, A.IsCong Ω ∧ σ ⊆ Ω ∧ (∀ c ∈ C, ∀ b ∈ Y, (c, b) ∉ Ω) ∧
      ∀ a b, (∀ ω, AbovePin A P B ω → σ ⊆ ω → (a, b) ∈ ω) → (a, b) ∈ Ω := by
  let f : α → Quotient hσ.setoid := Quotient.mk hσ.setoid
  let Q := hσ.quotAlg
  let P' := fun θ : SetRel (Quotient hσ.setoid) (Quotient hσ.setoid) => P {p | (f p.1, f p.2) ∈ θ}
  have sur : Function.Surjective f := Quotient.mk_surjective
  have hf : ∀ {n} (g : sig.toLanguage.Functions n) (x : Fin n → α),
      f (A.op g x) = Q.op g (f ∘ x) := fun g x => (hσ.quotAlg_op_mk g x).symm
  have glob : ∀ U, A.IsGlobalStrongSubalg Set.univ U →
      Q.IsGlobalStrongSubalg Set.univ (f '' U) := fun _ hU => by
    simpa only [Set.image_univ, sur.range_eq] using isGlobalStrongSubalg_image_of_surjHom ht f hf
      sur (.refl hU.nonempty_left (isSubalg_univ _)) hU
  have hfree := isSFree_image_of_pinCongRel (P := P) ht hB f hf (glob B hB).isSubalg_right
    (fun _ _ _ _ h => Quotient.sound (s := hσ.setoid) (hle h))
  have hC' : Q.IsMultiDividing P' (f '' B) (f '' C) := by
    apply isMultiDividing_image_of_surjHom ht f hf sur _ hB (glob B hB).isSubalg_right hfree hC
    rintro θ ω hθ hP hω hk ⟨δ, hδ⟩
    have he : {q : α × α | ∃ a b, f a = f q.1 ∧ f b = f q.2 ∧ (a, b) ∈ ω} = ω := Set.ext fun _ =>
      ⟨fun ⟨_, _, hx, hy, hxy⟩ => hω.1.1.trans (hω.1.1.symm (hk _ _ hx))
        (hω.1.1.trans hxy (hk _ _ hy)), fun h => ⟨_, _, rfl, rfl, h⟩⟩
    exact (congrArg P he).mpr (hp hω hθ hP δ hδ)
  obtain ⟨d, hd, hdY⟩ := hmeet
  have sep := pinCongRel_separates (hasTaylorTerm_quotient ht hσ)
    (followsBridges_preimage hp f hf sur) (glob B hB) (glob Y hY) hC'
    ⟨f d, ⟨d, hd, rfl⟩, d, hdY, rfl⟩ (fun _ ⟨c, hc, hce⟩ ⟨y, hy, hyc⟩ =>
      hsep c hc y hy (Quotient.exact (s := hσ.setoid) (hce.trans hyc.symm)))
  let L := pinCongRel Q P' (f '' B)
  have hL : Q.IsCong L := isCong_pinCongRel _
  refine ⟨{p | (f p.1, f p.2) ∈ L}, ⟨⟨fun _ => hL.1.refl _, fun h => hL.1.symm h,
      fun h h' => hL.1.trans h h'⟩, hL.2.preimage (A := A.prod A) (B := Q.prod Q) (Prod.map f f)
      (fun g x => Prod.ext (hf g (Prod.fst ∘ x)) (hf g (Prod.snd ∘ x)))⟩, ?_,
    fun c hc y hy => sep _ ⟨c, hc, rfl⟩ _ ⟨y, hy, rfl⟩, ?_⟩
  · rintro ⟨a, b⟩ h
    change (f a, f b) ∈ L
    rw [show f a = f b from Quotient.sound h]
    exact hL.1.refl _
  · rintro a b h ω ⟨hw, E, hE, hbe, hd⟩
    obtain ⟨e, he⟩ := hE.nonempty_right
    have step : Q.IsDividingStep ω E {x ∈ E | (e, x) ∈ ω} := ⟨hd, e, he, rfl⟩
    have div := (isDividingStep_preimage_of_surjHom f hf sur step).1
    apply h _ ⟨hw, f ⁻¹' E, isGlobalStrongSubalg_preimage_of_surjHom f hf sur hE,
      fun x hx => hbe ⟨x, hx, rfl⟩, div⟩
    rintro ⟨x, y⟩ hxy
    change (f x, f y) ∈ ω
    rw [show f x = f y from Quotient.sound hxy]
    exact hd.1.1.1.refl _

public section

/-- General form of maximal separating congruence decomposition: for any predicate `P` closed
backward along congruence bridges, a maximal congruence `σ` separating a `P`-multi-dividing
reduction `C` of `B` from an intersecting global strong subalgebra `Y` is a nonempty finite
intersection of irreducible `P`-congruences whose covers contain `B ×ˢ B`. -/
theorem maximal_separating_of_bridgeClosed {sig : AlgSig.{w}} {α : Type u}
    [Finite α] {A : IdemAlg sig α} {P : SetRel α α → Prop} (ht : A.HasTaylorTerm)
    (hp : ∀ {θ ω : SetRel α α}, A.IsIrredCong θ → A.IsIrredCong ω → P ω →
      ∀ δ, IsCongBridge A A θ ω δ → P θ)
    {B C Y : Set α} (hB : A.IsGlobalStrongSubalg Set.univ B)
    (hY : A.IsGlobalStrongSubalg Set.univ Y) (hC : A.IsMultiDividing P B C)
    (hmeet : (B ∩ Y).Nonempty) {σ : SetRel α α} (hσ : A.IsCong σ)
    (hsep : ∀ c ∈ C, ∀ b ∈ Y, (c, b) ∉ σ)
    (hmax : ∀ θ : SetRel α α, A.IsCong θ → σ ⊆ θ →
      (∀ c ∈ C, ∀ b ∈ Y, (c, b) ∉ θ) → θ = σ) :
    ∃ s : Finset (SetRel α α), s.Nonempty ∧
      (∀ ω ∈ s, IsIrredCong A ω ∧ P ω ∧ B ×ˢ B ⊆ irredCongCover A ω) ∧
      σ = ⋂ ω ∈ s, ω := by
  classical
  have hle := pinCongRel_subset_of_maximal ht hp hB hY hC hmeet hσ hsep hmax
  obtain ⟨Ω, hΩ, hs, hsep', hmem⟩ := exists_quotientPinCong ht hp hB hY hC hmeet hσ hsep hle
  have he := hmax Ω hΩ hs hsep'
  let S : Set (SetRel α α) := {ω | AbovePin A P B ω ∧ σ ⊆ ω}
  let s := (Set.toFinite S).toFinset
  have mem : ∀ ω, ω ∈ s ↔ AbovePin A P B ω ∧ σ ⊆ ω := fun _ => (Set.toFinite S).mem_toFinset
  have back : ∀ a b, (∀ ω ∈ s, (a, b) ∈ ω) → (a, b) ∈ σ := fun a b h =>
    he ▸ hmem a b (fun ω hw hl => h ω ((mem ω).mpr ⟨hw, hl⟩))
  refine ⟨s, ?_, fun ω hw => ?_, Set.ext fun ⟨a, b⟩ => ?_⟩
  · by_contra hn
    obtain ⟨a, ha⟩ := (isMultiDividing_isGlobalStrongSubalg ht hB hC).nonempty_right
    obtain ⟨y, hy⟩ := hY.nonempty_right
    exact hsep a ha y hy (back a y (fun ω hw => (hn ⟨ω, hw⟩).elim))
  · obtain ⟨⟨hp', E, _, hbe, hd⟩, _⟩ := (mem ω).mp hw
    exact ⟨hd.1, hp', fun _ h => hd.2.1 ⟨hbe h.1, hbe h.2⟩⟩
  · simp only [Set.mem_iInter]
    exact ⟨fun h ω hw => ((mem ω).mp hw).2 h, back a b⟩

end

end Cslib.Logic.Polymorphism.IdemAlg
