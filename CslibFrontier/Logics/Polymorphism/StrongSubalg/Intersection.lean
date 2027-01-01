/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.Absorption
public import CslibFrontier.Logics.Polymorphism.StrongSubalg.Basic
public import CslibFrontier.Logics.Polymorphism.StrongSubalg.Chain

import CslibFrontier.Logics.Polymorphism.FourTypes

/-!
# Global Strong Subalgebras: Intersection and Dichotomy

Internal submodule (imported privately by `CslibFrontier.Logics.Polymorphism.StrongSubalg`)
establishing the core quotient-power chain-descent dichotomies for global strong subalgebras in
finite Taylor idempotent algebras on top of `StrongSubalg.Chain`:

* A factored `r`-ary quotient power relation `powerCongQuot` and shared chain-descent helper
  `powerCongQuot_chain` collapsing the binary-absorbing, central, S-type, and dividing descent
  steps shared by the self-intersection dichotomy (`selfInter_dividing_dichotomy`) and the main
  simultaneous intersection dichotomy (`inter_chain_binAbs_central_and_dividing`).

Declarations in `public section` here are imported strictly via private `import` by
`CslibFrontier.Logics.Polymorphism.StrongSubalg` and are not re-exported.

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.selfInter_dividing_dichotomy`
* `Cslib.Logic.Polymorphism.IdemAlg.inter_chain_binAbs_central_and_dividing`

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

/-! ### Internal power-relation and symmetric-relation lemmas (file-local DAG) -/

/-- A nonempty subalgebra of `B` that is both binary absorbing and central in `B` meets every
global strong subalgebra `C ≪^A B` (no global-strength assumption on `B` needed). -/
theorem inter_binAbs_central_of_strong {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} {B C : Set α} (hBC : A.IsGlobalStrongSubalg B C)
    (hBsub : A.IsSubalg B) {G : Set B} (hGne : G.Nonempty)
    (hGba : hBsub.subtypeAlg.IsBinAbsorbing G) (hGc : hBsub.subtypeAlg.IsCentralSubalg G) :
    ∃ b ∈ G, b.val ∈ C := by
  induction hBC with
  | refl _ _ =>
    obtain ⟨b, hb⟩ := hGne
    exact ⟨b, hb, b.property⟩
  | @step B B₁ C hstep _ ih =>
    have hhit : ∃ b ∈ G, b.val ∈ B₁ := by
      obtain ⟨_, ⟨b₁, hb₁⟩, hss, _, hkind⟩ := hstep
      have hCBne : (Subtype.val ⁻¹' B₁ : Set B).Nonempty := ⟨⟨b₁, hss.subset hb₁⟩, hb₁⟩
      rcases hkind with hba | hc | ⟨D, hDne, hDsub, _, hDc⟩ | ⟨σ, hdiv⟩
      · obtain ⟨b, hb1, hbG⟩ := bin_meets_central hba hCBne hGc hGne
        exact ⟨b, hbG, hb1⟩
      · obtain ⟨b, hbG, hb1⟩ := bin_meets_central hGba hGne hc hCBne
        exact ⟨b, hbG, hb1⟩
      · obtain ⟨b, hbG, hbD⟩ := bin_meets_central hGba hGne hDc hDne
        exact ⟨b, hbG, hDsub hbD⟩
      · obtain ⟨⟨hirr, _, _, _, hσB, hBAF, _⟩, a₀, ha₀, hB₁eq⟩ := hdiv
        have himg_ba : hσB.quotAlg.IsBinAbsorbing (Quotient.mk hσB.setoid '' G) :=
          isBinAbsorbing_image_of_surjHom (Quotient.mk hσB.setoid)
            (fun g x => (hσB.quotAlg_op_mk g x).symm) Quotient.mk_surjective hGba
        have himg_univ : Quotient.mk hσB.setoid '' G = Set.univ :=
          by_contra fun hneU => hBAF _ (hGne.image _) hneU himg_ba
        obtain ⟨b, hbG, hbq⟩ :=
          Set.eq_univ_iff_forall.mp himg_univ (Quotient.mk hσB.setoid ⟨a₀, ha₀⟩)
        have hrel : (a₀, b.val) ∈ σ :=
          hirr.1.1.symm (Quotient.exact (s := hσB.setoid) hbq)
        exact ⟨b, hbG, hB₁eq.symm ▸ ⟨b.property, hrel⟩⟩
    obtain ⟨b₀, hb₀G, hb₀B₁⟩ := hhit
    have hss := hstep.2.2.1.subset
    have hB₁sub := hstep.2.2.2.1
    let ι : B₁ → B := fun x => ⟨x.val, hss x.property⟩
    obtain ⟨b₁, hb₁G, hb₁C⟩ := ih hB₁sub ⟨⟨b₀.val, hb₀B₁⟩, hb₀G⟩
      (hGba.preimage ι fun _ _ => rfl) (hGc.preimage ι fun _ _ => rfl)
    exact ⟨ι b₁, hb₁G, hb₁C⟩

/-- A reflexive, symmetric, duplication-closed subalgebra of `(A/σ)^n` (`2 ≤ n`) for a dividing
congruence `σ` of `B` either contains `(B/σ)^n` or consists purely of constant tuples. -/
theorem pow_subset_or_eq_diag_of_isDividingCong {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) {σ : SetRel α α} {B : Set α}
    (hdiv : A.IsDividingCong σ B) {n : ℕ} (hn : 2 ≤ n)
    {R : Set (Fin n → Quotient hdiv.1.1.setoid)}
    (hR : (hdiv.1.1.quotAlg.pow n).IsSubalg R)
    (hrefl : ∀ q : Quotient hdiv.1.1.setoid, (fun _ => q) ∈ R)
    (hsymm : ∀ x ∈ R, ∀ e : Equiv.Perm (Fin n), x ∘ e ∈ R)
    (hdup : ∀ x ∈ R, (fun i : Fin n => if i.val = 0 then x ⟨0, by omega⟩
      else x ⟨i.val - 1, by omega⟩) ∈ R) :
    (∀ x : Fin n → B, (fun i => Quotient.mk hdiv.1.1.setoid (x i).val) ∈ R) ∨
    (∀ x ∈ R, ∀ i j : Fin n, x i = x j) := by
  have ⟨hirr, hcov, _, hB, hσB, hBAF, hCF⟩ := hdiv
  let Q := hdiv.1.1.quotAlg
  let q : α → Quotient hdiv.1.1.setoid := Quotient.mk hdiv.1.1.setoid
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := Fin.ne_of_val_ne Nat.zero_ne_one
  let S : SetRel α α := Prod.map q q ⁻¹' ((fun y => (y i₀, y i₁)) '' R)
  have hSsub : (A.prod A).IsSubalg S := (hR.image (B := Q.prod Q) (fun y => (y i₀, y i₁))
    fun _ _ => rfl).preimage (A := A.prod A) (B := Q.prod Q) (Prod.map q q) fun g x =>
    Prod.ext (hdiv.1.1.quotAlg_op_mk g _).symm (hdiv.1.1.quotAlg_op_mk g _).symm
  have hSstab : IsStableRel σ S := fun _ _ _ _ ⟨y, hyR, hy⟩ ha hb =>
    ⟨y, hyR, Prod.ext ((congrArg Prod.fst hy).trans (Quotient.sound ha))
      ((congrArg Prod.snd hy).trans (Quotient.sound hb))⟩
  have hσS : σ ⊆ S := fun ⟨a, _⟩ hab =>
    ⟨fun _ => q a, hrefl (q a), Prod.ext rfl (Quotient.sound hab)⟩
  by_cases hSeq : S = σ
  · right
    intro x hxR i j
    rcases eq_or_ne i j with rfl | hij
    · rfl
    let e := (Equiv.swap i₁ (Equiv.swap i₀ i j)).trans (Equiv.swap i₀ i)
    have hne : i₀ ≠ Equiv.swap i₀ i j := fun h => hij <| by
      simpa only [Equiv.swap_apply_self, Equiv.swap_apply_left] using congrArg (Equiv.swap i₀ i) h
    have he0 : e i₀ = i := by
      simp only [e, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hi01 hne, Equiv.swap_apply_left]
    have he1 : e i₁ = j := by
      simp only [e, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]
    obtain ⟨a, ha⟩ := Quotient.exists_rep (x i)
    obtain ⟨b, hb⟩ := Quotient.exists_rep (x j)
    have habS : (a, b) ∈ S :=
      ⟨x ∘ e, hsymm x hxR e, Prod.ext (he0 ▸ ha).symm (he1 ▸ hb).symm⟩
    exact ha.symm.trans ((Quotient.sound (hSeq.subset habS)).trans hb)
  · left
    have hBS : B ×ˢ B ⊆ S := hcov.trans ((irredCongCover_spec hirr).2.2.2.2 S hSsub hSstab
      (Set.ssubset_iff_subset_ne.mpr ⟨hσS, Ne.symm hSeq⟩))
    let ι : Quotient hσB.setoid → Quotient hdiv.1.1.setoid :=
      Quotient.lift (fun b : B => q b.val) fun _ _ h => Quotient.sound h
    let RB : Set (Fin n → Quotient hσB.setoid) := (fun z i => ι (z i)) ⁻¹' R
    have hRB : (hσB.quotAlg.pow n).IsSubalg RB :=
      hR.preimage (A := hσB.quotAlg.pow n) (B := Q.pow n) (fun z i => ι (z i)) fun g z =>
        funext fun i => hσB.quotAlg_lift_hom hdiv.1.1 Subtype.val (fun _ _ => rfl) (fun _ _ h => h)
          g (fun k => z k i)
    have hRBproj : ∀ a b : Quotient hσB.setoid, ∃ z ∈ RB, z i₀ = a ∧ z i₁ = b := fun a b =>
      Quotient.inductionOn₂ a b fun a b => by
        obtain ⟨y, hyR, hy⟩ := hBS (Set.mk_mem_prod a.property b.property)
        have hstep : ∀ k ≤ n - 2, ∃ w ∈ R, ∀ i : Fin n, i.val ≤ k + 1 →
            w i = if i.val = k + 1 then q b.val else q a.val := fun k => by
          induction k with
          | zero =>
            refine fun _ => ⟨y, hyR, fun i hi => ?_⟩
            split
            · exact (congrArg y (Fin.ext ‹_›)).trans (congrArg Prod.snd hy)
            · exact (congrArg y (Fin.ext (by omega : i.val = 0))).trans (congrArg Prod.fst hy)
          | succ k ih =>
            intro hk
            obtain ⟨w, hwR, hw⟩ := ih (Nat.le_of_succ_le hk)
            refine ⟨_, hdup w hwR, fun i hi => ?_⟩
            split
            · exact (hw i₀ (Nat.zero_le _)).trans (if_congr (by dsimp only [i₀]; omega) rfl rfl)
            · exact (hw ⟨i.val - 1, by omega⟩ (Nat.sub_le_of_le_add hi)).trans
                (if_congr (by dsimp only; omega) rfl rfl)
        obtain ⟨w, hwR, hw⟩ := hstep (n - 2) le_rfl
        let last : Fin n := ⟨n - 1, by omega⟩
        let e := Equiv.swap i₁ last
        let t : Fin n → Quotient hσB.setoid :=
          fun i => if i = i₁ then Quotient.mk _ b else Quotient.mk _ a
        refine ⟨t, ?_, ite_eq_right hi01, ite_eq_left rfl⟩
        have heq : (fun i => ι (t i)) = w ∘ e :=
          funext fun i => (apply_ite ι _ _ _).trans <| ((hw (e i) (by omega)).trans <|
            if_congr ⟨fun h => e.injective ((Fin.ext (show (e i).val = n - 1 by omega) :
                e i = last).trans (Equiv.swap_apply_left i₁ last).symm),
              fun h => by simp only [h, e, last, Equiv.swap_apply_left]; omega⟩ rfl rfl).symm
        exact Set.mem_preimage.mpr (heq.symm ▸ hsymm w hwR e)
    have hRBU := eq_univ_of_symm_dup_binAbs_centralFree
      (hasTaylorTerm_quotient (ht.subtype hB) hσB) hBAF hCF hn hRB
      (fun z hz => by
        simpa only [RB, Set.mem_preimage, apply_ite ι] using hdup (fun i => ι (z i)) hz)
      hRBproj
    exact fun x => Set.eq_univ_iff_forall.mp hRBU fun i => Quotient.mk hσB.setoid (x i)

/-- Shared `r`-ary quotient power relation: `r`-tuples of `σ`-classes of `B` witnessed
coordinatewise by a pairwise `θ`-related `r`-tuple in `U`. -/
def powerCongQuot {α : Type u} (r : ℕ) (σ θ : SetRel α α) (U : Set α) :
    Set (Fin r → α) :=
  {b | ∃ a : Fin r → α, (∀ i, a i ∈ U) ∧ (∀ i j, (a i, a j) ∈ θ) ∧ ∀ i, (a i, b i) ∈ σ}

/-- Binary-absorbing descent step for `powerCongQuot` inside a fixed ambient subalgebra `M`. -/
theorem powerCongQuot_step_binAbs {sig : AlgSig.{w}} {α : Type u}
    {A : IdemAlg sig α} {r : ℕ} {σ θ : SetRel α α} {B M U₁ U₂ : Set α}
    (hdiv : A.IsDividingCong σ B) (hθ : A.IsCong θ) (hM : A.IsSubalg M)
    (hU₁ : A.IsSubalg U₁) (hsub : U₂ ⊆ U₁)
    (hba : hU₁.subtypeAlg.IsBinAbsorbing (Subtype.val ⁻¹' U₂))
    (hne : ∃ u ∈ M ∩ U₂, ∃ b ∈ B, (u, b) ∈ σ)
    (hfull : ∀ b : Fin r → B, (fun i => (b i).val) ∈ powerCongQuot r σ θ (M ∩ U₁)) :
    ∀ b : Fin r → B, (fun i => (b i).val) ∈ powerCongQuot r σ θ (M ∩ U₂) := by
  obtain ⟨⟨hσ, _, _⟩, _, _, hB, hσB, hBAF, _⟩ := hdiv
  obtain ⟨t, htSub, _, _, htAbs⟩ := hba
  obtain ⟨u₀, ⟨hu₀M, hu₀U₂⟩, b₀, hb₀B, hu₀b₀⟩ := hne
  let Q := hσB.quotAlg.pow r
  let S : Set (Fin r → Quotient hσB.setoid) :=
    {q | ∀ b : Fin r → B, (∀ i, Quotient.mk hσB.setoid (b i) = q i) →
      (fun i => (b i).val) ∈ powerCongQuot r σ θ (M ∩ U₂)}
  have hrep (q : Fin r → Quotient hσB.setoid) :
      ∃ b : Fin r → B, ∀ i, Quotient.mk hσB.setoid (b i) = q i :=
    ⟨fun i => @Quotient.out B hσB.setoid (q i), fun i => @Quotient.out_eq B hσB.setoid (q i)⟩
  have hSmem {a : Fin r → α} {b : Fin r → B} {q : Fin r → Quotient hσB.setoid}
      (haU : ∀ i, a i ∈ M ∩ U₂) (haθ : ∀ i j, (a i, a j) ∈ θ)
      (haσ : ∀ i, (a i, (b i).val) ∈ σ) (hbq : ∀ i, Quotient.mk hσB.setoid (b i) = q i) :
      q ∈ S := fun b' hb' =>
    ⟨a, haU, haθ, fun i => hσ.1.trans (haσ i)
      (@Quotient.exact B hσB.setoid _ _ ((hbq i).trans (hb' i).symm))⟩
  have hSne : S.Nonempty :=
    ⟨fun _ => Quotient.mk hσB.setoid ⟨b₀, hb₀B⟩,
      hSmem (fun _ => ⟨hu₀M, hu₀U₂⟩) (fun _ _ => hθ.1.refl _) (fun _ => hu₀b₀) (fun _ => rfl)⟩
  have hSsub : Q.IsSubalg S := by
    intro _ f qs hqs
    choose b hb using fun k => hrep (qs k)
    choose a haU haθ haσ using fun k => hqs k (b k) (hb k)
    refine hSmem (a := fun i => A.op f (fun k => a k i))
      (b := fun i => hB.subtypeAlg.op f (fun k => b k i))
      (fun i => ⟨hM.op_mem f _ fun k => (haU k i).1,
        htSub.op_mem f (fun k => ⟨a k i, hsub (haU k i).2⟩) fun k => (haU k i).2⟩)
      (fun i j => hθ.2.op_mem f (fun k => (a k i, a k j)) fun k => haθ k i j)
      (fun i => hσ.2.op_mem f (fun k => (a k i, (b k i).val)) fun k => haσ k i)
      fun i => (hσB.quotAlg_op_mk f (fun k => b k i)).symm.trans
        (congrArg (hσB.quotAlg.op f) (funext fun k => hb k i))
  have hSabs : Q.IsBinAbsorbing S := by
    refine ⟨t, hSsub, isSubalg_univ Q, Set.subset_univ _, fun qs j _ hqs => ?_⟩
    choose b hb using fun k => hrep (qs k)
    have hex : ∀ k : Fin 2, ∃ a : Fin r → α,
        (∀ i, a i ∈ M ∩ U₁) ∧ (k ≠ j → ∀ i, a i ∈ U₂) ∧
        (∀ i i', (a i, a i') ∈ θ) ∧ ∀ i, (a i, (b k i).val) ∈ σ := fun k => by
      by_cases hk : k = j
      · obtain ⟨a, haU, haθ, haσ⟩ := hfull (b k)
        exact ⟨a, haU, fun h => (h hk).elim, haθ, haσ⟩
      · obtain ⟨a, haU, haθ, haσ⟩ := hqs k hk (b k) (hb k)
        exact ⟨a, fun i => ⟨(haU i).1, hsub (haU i).2⟩, fun _ i => (haU i).2, haθ, haσ⟩
    choose a haU₁ haU₂ haθ haσ using hex
    refine hSmem (a := fun i => A.eval t (fun k => a k i))
      (b := fun i => hB.subtypeAlg.eval t (fun k => b k i))
      (fun i => ⟨hM.eval_mem t fun k => (haU₁ k i).1, by
        have hmem := htAbs (fun k => ⟨a k i, (haU₁ k i).2⟩) j (fun _ => trivial)
          fun k hk => haU₂ k hk i
        simpa only [Set.mem_preimage, IsSubalg.subtypeAlg_eval_val, Function.comp_def] using hmem⟩)
      (fun i i' => hθ.eval_mem t fun k => haθ k i i')
      (fun i => by
        rw [IsSubalg.subtypeAlg_eval_val]
        exact hσ.eval_mem t fun k => haσ k i)
      fun i => by
        dsimp only [Q, pow]
        rw [eval_pi, ← hσB.quotAlg_eval_mk]
        exact congrArg (hσB.quotAlg.eval t) (funext fun k => hb k i)
  have hSuniv : S = Set.univ := by_contra fun hneU =>
    pi_free_of_hom_preimage (fun C S => C.IsBinAbsorbing S) (fun f hf h => h.preimage f hf)
      (fun _ : Fin r => hBAF) S hSne hneU hSabs
  intro b
  exact (Set.eq_univ_iff_forall.mp hSuniv fun i => Quotient.mk hσB.setoid (b i)) b fun _ => rfl

/-- Central descent step for `powerCongQuot` inside a fixed ambient subalgebra `M`. -/
theorem powerCongQuot_step_central {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} {r : ℕ} {σ θ : SetRel α α} {B M U₁ U₂ : Set α}
    (hdiv : A.IsDividingCong σ B) (hθ : A.IsCong θ) (hM : A.IsSubalg M)
    (hU₁ : A.IsSubalg U₁) (hsub : U₂ ⊆ U₁)
    (hc : hU₁.subtypeAlg.IsCentralSubalg (Subtype.val ⁻¹' U₂))
    (hne : ∃ u ∈ M ∩ U₂, ∃ b ∈ B, (u, b) ∈ σ)
    (hfull : ∀ b : Fin r → B, (fun i => (b i).val) ∈ powerCongQuot r σ θ (M ∩ U₁)) :
    ∀ b : Fin r → B, (fun i => (b i).val) ∈ powerCongQuot r σ θ (M ∩ U₂) := by
  obtain ⟨⟨hσ, _⟩, _, _, hB, hσB, _, hCF⟩ := hdiv
  let P : Set (Fin r → α) :=
    {a | (∀ i, a i ∈ M ∩ U₁) ∧ (∀ i j, (a i, a j) ∈ θ) ∧ ∀ i, ∃ b ∈ B, (a i, b) ∈ σ}
  have hP : (A.pow r).IsSubalg P := fun _ f x hx => by
    refine ⟨fun i => (hM.inter hU₁).op_mem f (fun k => x k i) fun k => (hx k).1 i,
      fun i j => hθ.2.op_mem f (fun k => (x k i, x k j)) fun k => (hx k).2.1 i j,
      fun i => ?_⟩
    choose b hb hσb using fun k => (hx k).2.2 i
    exact ⟨A.op f b, hB.op_mem f b hb,
      hσ.2.op_mem f (fun k => (x k i, b k)) hσb⟩
  let proj : Fin r → P → U₁ := fun i a => ⟨a.val i, (a.property.1 i).2⟩
  let P₂ : Set P := ⋂ i ∈ (Finset.univ : Finset (Fin r)), proj i ⁻¹' (Subtype.val ⁻¹' U₂)
  have hP₂c : hP.subtypeAlg.IsCentralSubalg P₂ :=
    central_biInter Finset.univ fun i _ => hc.preimage (proj i) fun _ _ => rfl
  obtain ⟨u, ⟨huM, huU₂⟩, b₀, hb₀, hub₀⟩ := hne
  have hP₂ne : P₂.Nonempty :=
    ⟨⟨fun _ => u, fun _ => ⟨huM, hsub huU₂⟩, fun _ _ => hθ.1.refl u,
        fun _ => ⟨b₀, hb₀, hub₀⟩⟩,
      Set.mem_iInter₂.mpr fun _ _ => huU₂⟩
  let rep : P → Fin r → B := fun a i =>
    ⟨(a.property.2.2 i).choose, (a.property.2.2 i).choose_spec.1⟩
  let φ : P → (Fin r → Quotient hσB.setoid) := fun a i => Quotient.mk hσB.setoid (rep a i)
  have hφ_iff (a : P) (b : Fin r → B) :
      φ a = (fun i => Quotient.mk hσB.setoid (b i)) ↔ ∀ i, (a.val i, (b i).val) ∈ σ := by
    refine ⟨fun heq i => ?_, fun h => funext fun i => Quotient.sound ?_⟩
    · have hrel : ((rep a i).val, (b i).val) ∈ σ :=
        Quotient.exact (s := hσB.setoid) (congrFun heq i)
      exact hσ.1.trans (a.property.2.2 i).choose_spec.2 hrel
    · exact hσ.1.trans (hσ.1.symm (a.property.2.2 i).choose_spec.2) (h i)
  have hφ_hom : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → P),
      φ (hP.subtypeAlg.op g x) = (hσB.quotAlg.pow r).op g (φ ∘ x) := by
    intro _ g x
    have hq : (hσB.quotAlg.pow r).op g (φ ∘ x) =
        fun i => Quotient.mk hσB.setoid (hB.subtypeAlg.op g fun k => rep (x k) i) :=
      funext fun i => hσB.quotAlg_op_mk g fun k => rep (x k) i
    rw [hq, hφ_iff]
    exact fun i => hσ.2.op_mem g (fun k => ((x k).val i, (rep (x k) i).val))
      fun k => ((x k).property.2.2 i).choose_spec.2
  have hR2 : Function.Surjective φ := fun q => by
    choose b hb using fun i => Quotient.exists_rep (q i)
    obtain ⟨a, haU, haθ, haσ⟩ := hfull b
    exact ⟨⟨a, haU, haθ, fun i => ⟨(b i).val, (b i).property, haσ i⟩⟩,
      ((hφ_iff _ b).mpr haσ).trans (funext hb)⟩
  have himg_univ : φ '' P₂ = Set.univ := by_contra fun hneU =>
    (hCF.pow r) _ (hP₂ne.image φ) hneU (isCentralSubalg_image_of_surjHom φ hφ_hom hR2 hP₂c)
  intro b
  obtain ⟨a, haP₂, haq⟩ :=
    Set.eq_univ_iff_forall.mp himg_univ fun i => Quotient.mk hσB.setoid (b i)
  exact ⟨a.val, fun i => ⟨(a.property.1 i).1, Set.mem_iInter₂.mp haP₂ i (Finset.mem_univ i)⟩,
    a.property.2.1, (hφ_iff a b).mp haq⟩

/-- Dividing descent step for `powerCongQuot` when `r` covers all `σ`-classes of `B` and `M ∩ U₁`
projects onto either all of `U₁/τ` or solely `U₂/τ`. -/
theorem powerCongQuot_step_div {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) {r : ℕ} {σ τ θ : SetRel α α} {B M U₁ U₂ : Set α}
    (hdiv : A.IsDividingCong σ B) (hstep : A.IsDividingStep τ U₁ U₂)
    (hθ : A.IsCong θ) (hθτ : θ ⊆ τ) (hM : A.IsSubalg M)
    (hsur : ∃ e : Fin r → B, ∀ b ∈ B, ∃ i : Fin r, ((e i).val, b) ∈ σ)
    (hr : 1 ≤ r)
    (hfull : ∀ b : Fin r → B, (fun i => (b i).val) ∈ powerCongQuot r σ θ (M ∩ U₁))
    (hdich : (∀ u ∈ U₁, ∃ m ∈ M ∩ U₁, (∃ b ∈ B, (m, b) ∈ σ) ∧ (m, u) ∈ τ) ∨
      (∀ m ∈ M ∩ U₁, (∃ b ∈ B, (m, b) ∈ σ) → m ∈ U₂)) :
    ∀ b : Fin r → B, (fun i => (b i).val) ∈ powerCongQuot r σ θ (M ∩ U₂) := by
  refine hdich.elim (fun hcov => ?_) fun hcollapse b =>
    let ⟨a, ha, hθa, hσa⟩ := hfull b
    ⟨a, fun i => ⟨(ha i).1, hcollapse (a i) (ha i) ⟨(b i).val, (b i).property, hσa i⟩⟩, hθa, hσa⟩
  obtain ⟨⟨hσ, _⟩, _, _, hB, hσB, _, hσCF⟩ := hdiv
  obtain ⟨⟨⟨hτ, _⟩, _, _, hU₁, hτU₁, hτBAF, hτCF⟩, u₀, hu₀, hU₂⟩ := hstep
  let i₀ : Fin r := ⟨0, hr⟩
  let R : SetRel (Quotient hτU₁.setoid) (Fin r → Quotient hσB.setoid) :=
    {p | ∃ (a : Fin r → α) (ha : ∀ i, a i ∈ M ∩ U₁) (b : Fin r → B),
      (∀ i j, (a i, a j) ∈ θ) ∧ (∀ i, (a i, (b i).val) ∈ σ) ∧
      Quotient.mk hτU₁.setoid ⟨a i₀, (ha i₀).2⟩ = p.1 ∧
      (fun i => Quotient.mk hσB.setoid (b i)) = p.2}
  have hRsub : (hτU₁.quotAlg.prod (hσB.quotAlg.pow r)).IsSubalg R := fun _ f _ hx => by
    choose a ha b hθa hσa hτa hqa using hx
    exact ⟨fun i => A.op f fun k => a k i,
      fun i => ⟨hM.op_mem f _ fun k => (ha k i).1, hU₁.op_mem f _ fun k => (ha k i).2⟩,
      fun i => hB.subtypeAlg.op f fun k => b k i,
      fun i j => hθ.2.op_mem f (fun k => (a k i, a k j)) fun k => hθa k i j,
      fun i => hσ.2.op_mem f (fun k => (a k i, (b k i).val)) fun k => hσa k i,
      (hτU₁.quotAlg_op_mk f _).symm.trans (congrArg (hτU₁.quotAlg.op f) (funext hτa)),
      funext fun i => (hσB.quotAlg_op_mk f _).symm.trans
        (congrArg (hσB.quotAlg.op f) (funext fun k => congrFun (hqa k) i))⟩
  have hconst {m b₀ : α} {c : Quotient hτU₁.setoid} (hm : m ∈ M ∩ U₁) (hb₀ : b₀ ∈ B)
      (hmb : (m, b₀) ∈ σ) (hmc : Quotient.mk hτU₁.setoid ⟨m, hm.2⟩ = c) :
      (c, fun _ : Fin r => Quotient.mk hσB.setoid ⟨b₀, hb₀⟩) ∈ R :=
    ⟨fun _ => m, fun _ => hm, fun _ => ⟨b₀, hb₀⟩, fun _ _ => hθ.1.refl m, fun _ => hmb, hmc, rfl⟩
  have hsd : IsSubdirect R :=
    ⟨Quotient.ind fun u =>
        let ⟨_, hm, ⟨_, hb₀, hmb⟩, hmu⟩ := hcov u.val u.property
        ⟨_, hconst hm hb₀ hmb (Quotient.sound hmu)⟩,
      fun q => by
        choose b hb using fun i => Quotient.exists_rep (q i)
        obtain ⟨a, ha, hθa, hσa⟩ := hfull b
        exact ⟨_, a, ha, b, hθa, hσa, rfl, funext hb⟩⟩
  have hlink : IsLinked R := by
    obtain ⟨e, he⟩ := hsur
    obtain ⟨aₑ, haₑ, hθₑ, hσₑ⟩ := hfull e
    let c₀ := Quotient.mk hτU₁.setoid ⟨aₑ i₀, (haₑ i₀).2⟩
    have hto (c : Quotient hτU₁.setoid) : (c, c₀) ∈ R.comp R.inv :=
      Quotient.inductionOn c fun u =>
        let ⟨_, hm, ⟨b₀, hb₀, hmb⟩, hmu⟩ := hcov u.val u.property
        let ⟨i, hei⟩ := he b₀ hb₀
        ⟨_, hconst hm hb₀ hmb (Quotient.sound hmu),
          hconst (haₑ i) hb₀ (hσ.1.trans (hσₑ i) hei) (Quotient.sound (hθτ (hθₑ i i₀)))⟩
    exact ⟨2, by decide, Set.eq_univ_of_forall fun ⟨c₁, c₂⟩ =>
      let ⟨q, h1, h2⟩ := hto c₂; ⟨c₀, ⟨c₁, rfl, hto c₁⟩, ⟨q, h2, h1⟩⟩⟩
  have hRuniv := subdirect_linked_eq_univ_of_binAbs_centralFree
    (hasTaylorTerm_quotient (ht.subtype hU₁) hτU₁)
    ((hasTaylorTerm_quotient (ht.subtype hB) hσB).pow r)
    hτBAF hτCF (hσCF.pow r) hRsub hsd hlink
  intro b
  obtain ⟨a, ha, _, hθa, hσa, hτa, hqb⟩ :
      (Quotient.mk hτU₁.setoid ⟨u₀, hu₀⟩, fun i => Quotient.mk hσB.setoid (b i)) ∈ R :=
    hRuniv.symm ▸ trivial
  exact ⟨a, fun i => ⟨(ha i).1, hU₂.symm ▸ ⟨(ha i).2,
      hτ.1.trans (hτ.1.symm (Quotient.exact (s := hτU₁.setoid) hτa)) (hθτ (hθa i₀ i))⟩⟩,
    hθa, fun i => hσ.1.trans (hσa i) (Quotient.exact (s := hσB.setoid) (congrFun hqb i))⟩

/-- Shared descent along a global strong chain `hc : IsGlobalStrongChain A n ω U₀ U` for
`powerCongQuot r σ θ (M ∩ ·)` when `θ ⊆ ω` and `M ∩ U` meets the `σ`-saturation of `B`. Callers
supply `stepBoth` (witnessing `G ∩ M` meeting `B` modulo `σ` for a nonempty BA+central subset
`G ⊆ U₁`) and `stepDiv` (the surjectivity-or-collapse dichotomy for a dividing step `U₁ → U₂`). -/
theorem powerCongQuot_chain {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) {r n : ℕ} {σ θ ω : SetRel α α}
    {B M U₀ U : Set α}
    (hdiv : A.IsDividingCong σ B) (hθ : A.IsCong θ) (hθω : θ ⊆ ω) (hM : A.IsSubalg M)
    (hsur : ∃ e : Fin r → B, ∀ b ∈ B, ∃ i : Fin r, ((e i).val, b) ∈ σ) (hr : 1 ≤ r)
    (hc : IsGlobalStrongChain A n ω U₀ U)
    (hne : ∃ u ∈ M ∩ U, ∃ b ∈ B, (u, b) ∈ σ)
    (hinit : ∀ b : Fin r → B, (fun i => (b i).val) ∈ powerCongQuot r σ θ (M ∩ U₀))
    (stepBoth : ∀ {j : ℕ} {ω' : SetRel α α} {U₁ : Set α},
      IsGlobalStrongChain A j ω' U₀ U₁ → j < n → A.IsGlobalStrongSubalg U₁ U →
      ∀ (hU₁ : A.IsSubalg U₁) {G : Set U₁}, G.Nonempty →
        hU₁.subtypeAlg.IsBinAbsorbing G → hU₁.subtypeAlg.IsCentralSubalg G →
        ∃ g ∈ G, g.val ∈ M ∧ ∃ b ∈ B, (g.val, b) ∈ σ)
    (stepDiv : ∀ {j : ℕ} {ω' τ : SetRel α α} {U₁ U₂ : Set α},
      IsGlobalStrongChain A j ω' U₀ U₁ → j < n →
      A.IsDividingStep τ U₁ U₂ → A.IsGlobalStrongSubalg U₂ U →
      (∀ u ∈ U₁, ∃ m ∈ M ∩ U₁, (∃ b ∈ B, (m, b) ∈ σ) ∧ (m, u) ∈ τ) ∨
      (∀ m ∈ M ∩ U₁, (∃ b ∈ B, (m, b) ∈ σ) → m ∈ U₂)) :
    ∀ b : Fin r → B, (fun i => (b i).val) ∈ powerCongQuot r σ θ (M ∩ U) := by
  have sub_of_pre {U₁ U₂ : Set α} {hU₁ : A.IsSubalg U₁} (hsub : U₂ ⊆ U₁)
      (h : hU₁.subtypeAlg.IsSubalg (Subtype.val ⁻¹' U₂)) : A.IsSubalg U₂ :=
    fun _ f x hx => h.op_mem f (fun i => ⟨x i, hsub (hx i)⟩) hx
  induction hc with
  | refl => exact hinit
  | stepBinAbs _ hU₁ hU₂ne hU₂ss hba ih =>
    have hU₂ : A.IsSubalg _ := sub_of_pre hU₂ss.subset hba.choose_spec.1
    have htail : A.IsGlobalStrongSubalg _ _ :=
      .step ⟨hU₁, hU₂ne, hU₂ss, hU₂, Or.inl hba⟩ (.refl hU₂ne hU₂)
    obtain ⟨u, ⟨huM, huU⟩, hb⟩ := hne
    have hfull := ih hθω ⟨u, ⟨huM, hU₂ss.subset huU⟩, hb⟩ hinit
      (fun hp hj hU => stepBoth hp (Nat.lt_succ_of_lt hj) (hU.trans htail))
      (fun hp hj hd hU => stepDiv hp (Nat.lt_succ_of_lt hj) hd (hU.trans htail))
    exact powerCongQuot_step_binAbs hdiv hθ hM hU₁ hU₂ss.subset hba ⟨u, ⟨huM, huU⟩, hb⟩ hfull
  | stepCentral _ hU₁ hU₂ne hU₂ss hc' ih =>
    have hU₂ : A.IsSubalg _ := sub_of_pre hU₂ss.subset hc'.1.choose_spec.choose_spec.1
    have htail : A.IsGlobalStrongSubalg _ _ :=
      .step ⟨hU₁, hU₂ne, hU₂ss, hU₂, Or.inr (Or.inl hc')⟩ (.refl hU₂ne hU₂)
    obtain ⟨u, ⟨huM, huU⟩, hb⟩ := hne
    have hfull := ih hθω ⟨u, ⟨huM, hU₂ss.subset huU⟩, hb⟩ hinit
      (fun hp hj hU => stepBoth hp (Nat.lt_succ_of_lt hj) (hU.trans htail))
      (fun hp hj hd hU => stepDiv hp (Nat.lt_succ_of_lt hj) hd (hU.trans htail))
    exact powerCongQuot_step_central hdiv hθ hM hU₁ hU₂ss.subset hc' ⟨u, ⟨huM, huU⟩, hb⟩ hfull
  | @stepBoth _ _ _ U₁ _ hprev hU₁ hU₂ne hU₂ss hU₂ G hGne hGsub hGba hGc ih =>
    have htail : A.IsGlobalStrongSubalg _ _ :=
      .step ⟨hU₁, hU₂ne, hU₂ss, hU₂, Or.inr (Or.inr (Or.inl ⟨G, hGne, hGsub, hGba, hGc⟩))⟩
        (.refl hU₂ne hU₂)
    obtain ⟨u, ⟨huM, huU⟩, hb⟩ := hne
    have hfull := ih hθω ⟨u, ⟨huM, hU₂ss.subset huU⟩, hb⟩ hinit
      (fun hp hj hU => stepBoth hp (Nat.lt_succ_of_lt hj) (hU.trans htail))
      (fun hp hj hd hU => stepDiv hp (Nat.lt_succ_of_lt hj) hd (hU.trans htail))
    obtain ⟨g, hg, hgM, b₀, hb₀, hgb₀⟩ :=
      stepBoth hprev (Nat.lt_succ_self _) htail hU₁ hGne hGba hGc
    have hGba' : hU₁.subtypeAlg.IsBinAbsorbing (Subtype.val ⁻¹' (Subtype.val '' G)) := by
      rwa [Set.preimage_image_eq G Subtype.val_injective]
    have hGfull := powerCongQuot_step_binAbs hdiv hθ hM hU₁ (Subtype.coe_image_subset U₁ G) hGba'
      ⟨g.val, ⟨hgM, g, hg, rfl⟩, b₀, hb₀, hgb₀⟩ hfull
    intro b
    obtain ⟨a, haU, haθ, haσ⟩ := hGfull b
    exact ⟨a, fun i => ⟨(haU i).1, let ⟨x, hx, hxe⟩ := (haU i).2; hxe ▸ hGsub hx⟩, haθ, haσ⟩
  | stepDiv hprev hstep ih =>
    have hs := hstep.toGlobalStrongStep
    have htail : A.IsGlobalStrongSubalg _ _ := .step hs (.refl hs.2.1 hs.2.2.2.1)
    obtain ⟨u, ⟨huM, huU⟩, hb⟩ := hne
    have hfull := ih (hθω.trans Set.inter_subset_left) ⟨u, ⟨huM, hs.2.2.1.subset huU⟩, hb⟩ hinit
      (fun hp hj hU => stepBoth hp (Nat.lt_succ_of_lt hj) (hU.trans htail))
      (fun hp hj hd hU => stepDiv hp (Nat.lt_succ_of_lt hj) hd (hU.trans htail))
    exact powerCongQuot_step_div ht hdiv hstep hθ (hθω.trans Set.inter_subset_right) hM hsur hr
      hfull (stepDiv hprev (Nat.lt_succ_self _) hstep (.refl hs.2.1 hs.2.2.2.1))

/-- For a dividing congruence `σ` of `B` in a finite Taylor algebra `A` and any congruence `θ` not
contained in `σ`, there exist a positive `r` and a selector `e : Fin r → B` covering every
`σ`-class of `B` such that `powerCongQuot r σ θ Set.univ` contains every tuple in `B`. -/
theorem powerCongQuot_univ_of_isDividingCong {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) {σ θ : SetRel α α} {B : Set α}
    (hdiv : A.IsDividingCong σ B) (hθ : A.IsCong θ) (hsub : ¬ θ ⊆ σ) :
    ∃ (r : ℕ) (e : Fin r → B), 1 ≤ r ∧ (∀ b ∈ B, ∃ i, ((e i).val, b) ∈ σ) ∧
      ∀ b : Fin r → B, (fun i => (b i).val) ∈ powerCongQuot r σ θ Set.univ := by
  have ⟨_, _, ⟨a₁, ha₁, a₂, ha₂, ha12⟩, _, hσB, _, _⟩ := hdiv
  let _ : Fintype (Quotient hσB.setoid) := Fintype.ofFinite _
  let r := Fintype.card (Quotient hσB.setoid)
  have hr2 : 2 ≤ r := Fintype.one_lt_card_iff.mpr
    ⟨Quotient.mk hσB.setoid ⟨a₁, ha₁⟩, Quotient.mk hσB.setoid ⟨a₂, ha₂⟩,
      fun h => ha12 (Quotient.exact (s := hσB.setoid) h)⟩
  let equivQ := Fintype.equivFin (Quotient hσB.setoid)
  let e : Fin r → B := fun i => @Quotient.out B hσB.setoid (equivQ.symm i)
  have he : ∀ b ∈ B, ∃ i, ((e i).val, b) ∈ σ := fun b hb =>
    ⟨equivQ (Quotient.mk hσB.setoid ⟨b, hb⟩),
      @Quotient.exact B hσB.setoid (e _) ⟨b, hb⟩ (by
        dsimp only [e]
        rw [Equiv.symm_apply_apply, @Quotient.out_eq B hσB.setoid])⟩
  let q : α → Quotient hdiv.1.1.setoid := Quotient.mk hdiv.1.1.setoid
  let Cθ : Set (Fin r → α) := {a | ∀ i j, (a i, a j) ∈ θ}
  have hCθ : (A.pow r).IsSubalg Cθ := fun _ f x hx i j =>
    hθ.2.op_mem f (fun t => (x t i, x t j)) fun t => hx t i j
  have hR : (hdiv.1.1.quotAlg.pow r).IsSubalg ((q ∘ ·) '' Cθ) :=
    hCθ.image (A := A.pow r) (B := hdiv.1.1.quotAlg.pow r) (q ∘ ·) fun g x =>
      funext fun i => (hdiv.1.1.quotAlg_op_mk g fun j => x j i).symm
  have hpull (f : Fin r → Fin r) {x} : x ∈ (q ∘ ·) '' Cθ → x ∘ f ∈ (q ∘ ·) '' Cθ :=
    fun ⟨a, ha, hqa⟩ => ⟨a ∘ f, fun _ _ => ha _ _, hqa ▸ rfl⟩
  rcases pow_subset_or_eq_diag_of_isDividingCong ht hdiv hr2 hR
    (fun x => Quotient.inductionOn x fun a => ⟨fun _ => a, fun _ _ => hθ.1.refl a, rfl⟩)
    (fun _ hx p => hpull p hx)
    (fun x hx => (funext fun i : Fin r =>
        apply_ite x (i.val = 0) ⟨0, by omega⟩ ⟨i.val - 1, by omega⟩) ▸
      hpull (fun i => if i.val = 0 then ⟨0, by omega⟩ else ⟨i.val - 1, by omega⟩) hx)
    with hfull | hdiag
  · exact ⟨r, e, by omega, he, fun b =>
      let ⟨a, ha, hqa⟩ := hfull b
      ⟨a, fun _ => trivial, ha, fun i => Quotient.exact (s := hdiv.1.1.setoid) (congrFun hqa i)⟩⟩
  · obtain ⟨⟨x, y⟩, hxy, hnxy⟩ := Set.not_subset.mp hsub
    let u : Fin r → α := fun i => if i.val = 0 then x else y
    have hu : q ∘ u ∈ (q ∘ ·) '' Cθ := ⟨u, fun _ _ => by
      dsimp only [u]
      split <;> split <;> first | exact hθ.1.refl _ | exact hxy | exact hθ.1.symm hxy, rfl⟩
    exact (hnxy (Quotient.exact (s := hdiv.1.1.setoid) (by
      simpa only [Function.comp_apply, u, Nat.one_ne_zero, ↓reduceIte] using
        hdiag _ hu ⟨0, by omega⟩ ⟨1, by omega⟩))).elim

/-- Base case (`D = C`) of the self-intersection dichotomy, assuming the full self-intersection
dichotomy on strictly shorter prefix chains. -/
theorem selfInter_dividing_base {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) {k : ℕ} {ω σ δ : SetRel α α} {B C : Set α}
    (hB : IsGlobalStrongChain A k ω Set.univ B) (hstep : A.IsDividingStep σ B C)
    (hδ : A.IsCong δ)
    (hih : ∀ k' < k, ∀ ω' σ' δ' B' C' D',
      IsGlobalStrongChain A k' ω' Set.univ B' → A.IsDividingStep σ' B' C' →
      A.IsGlobalStrongSubalg C' D' → A.IsCong δ' →
      (∀ b ∈ B', ∃ d ∈ D', ∃ b' ∈ B', (d, b') ∈ δ' ∧ (b', b) ∈ σ') ∨ (δ' ∩ ω' ⊆ σ')) :
    (∀ b ∈ B, ∃ c ∈ C, ∃ b' ∈ B, (c, b') ∈ δ ∧ (b', b) ∈ σ) ∨ (δ ∩ ω ⊆ σ) := by
  by_cases hsub : δ ∩ ω ⊆ σ
  · exact Or.inr hsub
  left
  have hθ := hδ.inter hB.isCong_omega
  obtain ⟨hdiv, a₀, ha₀, hC⟩ := hstep
  have hσ := hdiv.1.1
  obtain ⟨r, e, hr, he, hinit⟩ := powerCongQuot_univ_of_isDividingCong ht hdiv hθ hsub
  have hpow := powerCongQuot_chain ht hdiv hθ Set.inter_subset_right (isSubalg_univ A)
    ⟨e, he⟩ hr hB ⟨a₀, ⟨trivial, ha₀⟩, a₀, ha₀, hσ.1.refl a₀⟩ (by rwa [Set.univ_inter])
    (fun _ _ hU₁B hU₁ _ hGne hGba hGc =>
      let ⟨g, hg, hgB⟩ := inter_binAbs_central_of_strong hU₁B hU₁ hGne hGba hGc
      ⟨g, hg, trivial, g.val, hgB, hσ.1.refl g.val⟩)
    (fun hp hj hd hU₂B =>
      (hih _ hj _ _ _ _ _ _ hp hd hU₂B hσ).imp
        (fun hcov u hu =>
          let ⟨b, hb, m, hm, hbm, hmu⟩ := hcov u hu
          ⟨m, ⟨trivial, hm⟩, ⟨b, hb, hσ.1.symm hbm⟩, hmu⟩)
        (fun hsub' m hm ⟨b, hb, hmb⟩ => by
          obtain ⟨⟨⟨hτ, _⟩, _⟩, _, _, hU₂eq⟩ := hd
          have hbU₂ := (Set.ext_iff.mp hU₂eq b).mp (hU₂B.subset hb)
          exact hU₂eq.symm ▸
            ⟨hm.2, hτ.1.trans hbU₂.2 (hτ.1.symm (hsub' ⟨hmb, hp.rel_of_mem hm.2 hbU₂.1⟩))⟩))
  obtain ⟨a, haB, haθ, haσ⟩ := hpow e
  obtain ⟨i₀, hi₀⟩ := he a₀ ha₀
  intro b hb
  obtain ⟨i, hi⟩ := he b hb
  exact ⟨a i₀, hC.symm ▸ ⟨(haB i₀).2, hσ.1.symm (hσ.1.trans (haσ i₀) hi₀)⟩,
    a i, (haB i).2, (haθ i₀ i).1, hσ.1.trans (haσ i) hi⟩

/-- Single-step extension (`D₁ → D₂`) of a full `δ`-saturation `((D₁ ∘ δ) ∩ B)/σ = B/σ`. -/
theorem selfInter_dividing_step {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) {σ δ : SetRel α α} {B C D₁ D₂ : Set α}
    (hstep : A.IsDividingStep σ B C) (hCD₁ : D₁ ⊆ C) (hD : A.IsGlobalStrongStep D₁ D₂)
    (hδ : A.IsCong δ)
    (hfull : ∀ b ∈ B, ∃ d ∈ D₁, ∃ b' ∈ B, (d, b') ∈ δ ∧ (b', b) ∈ σ) :
    ∀ b ∈ B, ∃ d ∈ D₂, ∃ b' ∈ B, (d, b') ∈ δ ∧ (b', b) ∈ σ := by
  obtain ⟨⟨⟨hσ, _⟩, _, _, hB, hσB, hσBAF, hσCF⟩, a₀, ha₀, hC⟩ := hstep
  obtain ⟨hD₁, hD₂ne, hD₂ss, _, hkind⟩ := hD
  have hmemC {d : α} (hd : d ∈ D₁) : d ∈ B ∧ (a₀, d) ∈ σ :=
    Set.ext_iff.mp hC d |>.mp (hCD₁ hd)
  let R : SetRel D₁ (Quotient hσB.setoid) :=
    {p | ∃ b : B, (p.1.val, b.val) ∈ δ ∧ Quotient.mk hσB.setoid b = p.2}
  have hR : (hD₁.subtypeAlg.prod hσB.quotAlg).IsSubalg R := by
    intro _ f x hx
    choose b hbδ hbq using hx
    exact ⟨hB.subtypeAlg.op f b,
      hδ.2.op_mem f (fun i => ((x i).1.val, (b i).val)) hbδ,
      (hσB.quotAlg_op_mk f b).symm.trans (congrArg (hσB.quotAlg.op f) (funext hbq))⟩
  have hR2 : ∀ q : Quotient hσB.setoid, ∃ d : D₁, (d, q) ∈ R := fun q =>
    Quotient.inductionOn q fun b => by
      obtain ⟨d, hd, b', hb', hdb', hbb'⟩ := hfull b.val b.property
      exact ⟨⟨d, hd⟩, ⟨b', hb'⟩, hdb', Quotient.sound hbb'⟩
  have hof_univ (S : Set D₁) (hS : {q | ∃ d ∈ S, (d, q) ∈ R} = Set.univ)
      (hSD₂ : S ⊆ Subtype.val ⁻¹' D₂) :
      ∀ b ∈ B, ∃ d ∈ D₂, ∃ b' ∈ B, (d, b') ∈ δ ∧ (b', b) ∈ σ := by
    intro b hb
    obtain ⟨d, hdS, b', hdb', hbq⟩ :=
      Set.eq_univ_iff_forall.mp hS (Quotient.mk hσB.setoid ⟨b, hb⟩)
    exact ⟨d.val, hSD₂ hdS, b'.val, b'.property, hdb', Quotient.exact (s := hσB.setoid) hbq⟩
  have himg_ne {S : Set D₁} (hSne : S.Nonempty) : {q | ∃ d ∈ S, (d, q) ∈ R}.Nonempty :=
    let ⟨d₀, hd₀⟩ := hSne
    ⟨_, d₀, hd₀, ⟨d₀.val, (hmemC d₀.property).1⟩, hδ.1.refl d₀.val, rfl⟩
  have hof_bc {S : Set D₁} (hSne : S.Nonempty) (hSD₂ : S ⊆ Subtype.val ⁻¹' D₂)
      (hS : hD₁.subtypeAlg.IsBinAbsorbing S ∨ hD₁.subtypeAlg.IsCentralSubalg S) :=
    hof_univ S (by_contra fun hnu => hS.elim
      (fun ⟨t, htS⟩ => hσBAF _ (himg_ne hSne) hnu ⟨t, htS.image_right hR hR2⟩)
      (fun hcS => hσCF _ (himg_ne hSne) hnu (central_image hR hR2 hcS))) hSD₂
  rcases hkind with hba | hc | ⟨G, hGne, hGsub, hGba, _⟩ |
    ⟨τ, ⟨⟨⟨hτ, _⟩, _, _, _, hτD₁, hτBAF, hτCF⟩, d₀, hd₀, hD₂eq⟩⟩
  · exact hof_bc (let ⟨d₀, hd₀⟩ := hD₂ne; ⟨⟨d₀, hD₂ss.subset hd₀⟩, hd₀⟩) .rfl (Or.inl hba)
  · exact hof_bc (let ⟨d₀, hd₀⟩ := hD₂ne; ⟨⟨d₀, hD₂ss.subset hd₀⟩, hd₀⟩) .rfl (Or.inr hc)
  · exact hof_bc hGne hGsub (Or.inl hGba)
  · let Q : SetRel (Quotient hτD₁.setoid) (Quotient hσB.setoid) :=
      {p | ∃ d : D₁, Quotient.mk hτD₁.setoid d = p.1 ∧ (d, p.2) ∈ R}
    have hQ : (hτD₁.quotAlg.prod hσB.quotAlg).IsSubalg Q := fun _ f x hx => by
      choose d hdq hdR using hx
      exact ⟨hD₁.subtypeAlg.op f d,
        (hτD₁.quotAlg_op_mk f d).symm.trans (congrArg (hτD₁.quotAlg.op f) (funext hdq)),
        hR.op_mem f (fun i => (d i, (x i).2)) hdR⟩
    have hsd : IsSubdirect Q :=
      ⟨Quotient.ind fun d =>
          ⟨_, d, rfl, ⟨d.val, (hmemC d.property).1⟩, hδ.1.refl d.val, rfl⟩,
        fun q => let ⟨d, hdq⟩ := hR2 q; ⟨_, d, rfl, hdq⟩⟩
    have hto_q0 (c : Quotient hτD₁.setoid) :
        (c, Quotient.mk hσB.setoid ⟨a₀, ha₀⟩) ∈ Q :=
      Quotient.inductionOn c fun d =>
        ⟨d, rfl, ⟨d.val, (hmemC d.property).1⟩, hδ.1.refl d.val,
          Quotient.sound (hσ.1.symm (hmemC d.property).2)⟩
    have hQuniv := subdirect_linked_eq_univ_of_binAbs_centralFree
      (hasTaylorTerm_quotient (ht.subtype hD₁) hτD₁)
      (hasTaylorTerm_quotient (ht.subtype hB) hσB) hτBAF hτCF hσCF hQ hsd
      ⟨1, Nat.one_pos, Set.eq_univ_of_forall fun ⟨c₁, c₂⟩ => ⟨c₁, rfl, _, hto_q0 c₁, hto_q0 c₂⟩⟩
    intro b hb
    obtain ⟨d, hdτ, b', hdb', hbq⟩ :
        (Quotient.mk hτD₁.setoid ⟨d₀, hd₀⟩, Quotient.mk hσB.setoid ⟨b, hb⟩) ∈ Q :=
      hQuniv.symm ▸ trivial
    exact ⟨d.val, hD₂eq.symm ▸ ⟨d.property, hτ.1.symm (Quotient.exact (s := hτD₁.setoid) hdτ)⟩,
      b'.val, b'.property, hdb', Quotient.exact (s := hσB.setoid) hbq⟩

public section

/-- Self-intersection dichotomy for a dividing step `C <_{D(σ)} B` followed by `D ≪^A C` and an
ambient congruence `δ`: either `(D ∘ δ) ∩ B` surjects onto `B/σ` or `δ ∩ ω ⊆ σ`. -/
theorem selfInter_dividing_dichotomy {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) {k : ℕ} {ω σ δ : SetRel α α} {B C D : Set α}
    (hB : IsGlobalStrongChain A k ω Set.univ B) (hstep : A.IsDividingStep σ B C)
    (hCD : A.IsGlobalStrongSubalg C D) (hδ : A.IsCong δ) :
    (∀ b ∈ B, ∃ d ∈ D, ∃ b' ∈ B, (d, b') ∈ δ ∧ (b', b) ∈ σ) ∨ (δ ∩ ω ⊆ σ) := by
  induction k using Nat.strong_induction_on generalizing ω σ δ B C D with
  | ind k ih =>
    refine (selfInter_dividing_base ht hB hstep hδ
      fun k' hk' _ _ _ _ _ _ hB' hs' hCD' hδ' => ih k' hk' hB' hs' hCD' hδ').imp ?_ id
    intro hfull
    have hdesc : ∀ {D₁ D₂ : Set α}, A.IsGlobalStrongSubalg D₁ D₂ → D₁ ⊆ C →
        (∀ b ∈ B, ∃ d ∈ D₁, ∃ b' ∈ B, (d, b') ∈ δ ∧ (b', b) ∈ σ) →
        ∀ b ∈ B, ∃ d ∈ D₂, ∃ b' ∈ B, (d, b') ∈ δ ∧ (b', b) ∈ σ := by
      intro D₁ D₂ h12
      induction h12 with
      | refl _ _ => exact fun _ h => h
      | step hs _ ihD =>
        exact fun hsub h => ihD (hs.2.2.1.subset.trans hsub)
          (selfInter_dividing_step ht hstep hsub hs hδ h)
    exact hdesc hCD Set.Subset.rfl hfull

end

/-- Inductive step for part `(s)` of `inter_chain_binAbs_central_and_dividing`: a nonempty
simultaneously binary-absorbing and central subalgebra `G` of `B` meets `C`, assuming the
induction hypotheses on strict prefixes of `C`. -/
theorem inter_chain_binAbs_central_step {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} {k l : ℕ} {ω₁ ω₂ : SetRel α α} {B C : Set α}
    (hB : IsGlobalStrongChain A k ω₁ Set.univ B) (hC : IsGlobalStrongChain A l ω₂ Set.univ C)
    (hne : (B ∩ C).Nonempty) (hBsub : A.IsSubalg B) {G : Set B} (hGne : G.Nonempty)
    (hGba : hBsub.subtypeAlg.IsBinAbsorbing G) (hGc : hBsub.subtypeAlg.IsCentralSubalg G)
    (hihG : ∀ {l' : ℕ} {ω₂' : SetRel α α} {C₁ : Set α}, l' < l →
      IsGlobalStrongChain A l' ω₂' Set.univ C₁ → (B ∩ C₁).Nonempty → ∃ b ∈ G, b.val ∈ C₁)
    (hihCB : ∀ {l' : ℕ} {ω₂' : SetRel α α} {C₁ : Set α}, l' < l →
      IsGlobalStrongChain A l' ω₂' Set.univ C₁ → (C₁ ∩ B).Nonempty →
      (∀ (hC₁ : A.IsSubalg C₁) (H : Set C₁), H.Nonempty →
        hC₁.subtypeAlg.IsBinAbsorbing H → hC₁.subtypeAlg.IsCentralSubalg H →
        ∃ c ∈ H, c.val ∈ B) ∧
      (∀ σ : SetRel α α, A.IsDividingCong σ C₁ →
        (∀ c ∈ C₁, ∃ x ∈ C₁ ∩ B, (c, x) ∈ σ) ∨ (ω₂' ∩ ω₁ ⊆ σ))) :
    ∃ b ∈ G, b.val ∈ C := by
  have hmeet {l' : ℕ} {ω₂' : SetRel α α} {C₁ D : Set α}
      (hC' : IsGlobalStrongChain A l' ω₂' Set.univ C₁) (hl' : l' < l)
      (hC₁ : A.IsSubalg C₁) (hDC₁ : D ⊆ C₁) (hBD : (B ∩ D).Nonempty)
      (hD : hC₁.subtypeAlg.IsBinAbsorbing (Subtype.val ⁻¹' D) ∨
        hC₁.subtypeAlg.IsCentralSubalg (Subtype.val ⁻¹' D)) : ∃ b ∈ G, b.val ∈ D := by
    obtain ⟨b₀, hb₀G, hb₀C₁⟩ := hihG hl' hC' (hBD.mono (Set.inter_subset_inter_right B hDC₁))
    have hGba' : hBsub.subtypeAlg.IsBinAbsorbing (Subtype.val ⁻¹' (Subtype.val '' G)) := by
      rwa [Set.preimage_image_eq G Subtype.val_injective]
    have hGc' : hBsub.subtypeAlg.IsCentralSubalg (Subtype.val ⁻¹' (Subtype.val '' G)) := by
      rwa [Set.preimage_image_eq G Subtype.val_injective]
    obtain ⟨_, ⟨b, hbG, rfl⟩, hbD⟩ : (Subtype.val '' G ∩ D).Nonempty := hD.elim
      (fun hba => Set.inter_comm _ _ ▸ inter_nonempty_of_binAbs_central hC₁ hBsub hDC₁
        (Subtype.coe_image_subset B G) (Set.inter_comm _ _ ▸ hBD)
        ⟨b₀.val, hb₀C₁, b₀, hb₀G, rfl⟩ hba hGc')
      (fun hc => inter_nonempty_of_binAbs_central hBsub hC₁ (Subtype.coe_image_subset B G) hDC₁
        ⟨b₀.val, ⟨b₀, hb₀G, rfl⟩, hb₀C₁⟩ hBD hGba' hc)
    exact ⟨b, hbG, hbD⟩
  cases hC with
  | refl _ _ => exact hGne.elim fun b hb => ⟨b, hb, trivial⟩
  | stepBinAbs hC' hC₁ _ hCss hba =>
    exact hmeet hC' (Nat.lt_succ_self _) hC₁ hCss.subset hne (Or.inl hba)
  | stepCentral hC' hC₁ _ hCss hc =>
    exact hmeet hC' (Nat.lt_succ_self _) hC₁ hCss.subset hne (Or.inr hc)
  | @stepBoth _ _ _ C₁ _ hC' hC₁ _ hCss _ H hHne hHsub hHba hHc =>
    have hBC₁ : (B ∩ C₁).Nonempty := hne.mono (Set.inter_subset_inter_right B hCss.subset)
    obtain ⟨c₀, hc₀H, hc₀B⟩ :=
      (hihCB (Nat.lt_succ_self _) hC' (Set.inter_comm B C₁ ▸ hBC₁)).1 hC₁ H hHne hHba hHc
    have hHc' : hC₁.subtypeAlg.IsCentralSubalg (Subtype.val ⁻¹' (Subtype.val '' H)) := by
      rwa [Set.preimage_image_eq H Subtype.val_injective]
    obtain ⟨b, hbG, c, hcH, hcb⟩ := hmeet hC' (Nat.lt_succ_self _) hC₁
      (Subtype.coe_image_subset C₁ H) ⟨c₀.val, hc₀B, c₀, hc₀H, rfl⟩ (Or.inr hHc')
    exact ⟨b, hbG, hcb ▸ hHsub hcH⟩
  | @stepDiv _ _ σ _ C₁ _ hC' hdiv =>
    have hdivc := hdiv.1
    obtain ⟨⟨⟨hσ, _⟩, _, _, hC₁, hσC₁, hBAF, _⟩, a₀, ha₀, rfl⟩ := hdiv
    have hBC₁ : (B ∩ C₁).Nonempty := hne.mono (Set.inter_subset_inter_right B (Set.sep_subset C₁ _))
    obtain ⟨b₀, hb₀G, hb₀C₁⟩ := hihG (Nat.lt_succ_self _) hC' hBC₁
    rcases (hihCB (Nat.lt_succ_self _) hC' (Set.inter_comm B C₁ ▸ hBC₁)).2 σ hdivc with
      hcov | hωsub
    · let fB : ↥(B ∩ C₁) → B := fun x => ⟨x.val, x.property.1⟩
      let φ : ↥(B ∩ C₁) → Quotient hσC₁.setoid := fun x => Quotient.mk _ ⟨x.val, x.property.2⟩
      have himg_ba := isBinAbsorbing_image_of_surjHom φ
        (fun g x => (hσC₁.quotAlg_op_mk g fun i => ⟨(x i).val, (x i).property.2⟩).symm)
        (fun q => Quotient.inductionOn q fun c =>
          let ⟨x, ⟨hxC₁, hxB⟩, hcx⟩ := hcov c.val c.property
          ⟨⟨x, hxB, hxC₁⟩, Quotient.sound (hσ.1.symm hcx)⟩)
        (hGba.preimage (A := (hBsub.inter hC₁).subtypeAlg) fB fun _ _ => rfl)
      have huniv : φ '' (fB ⁻¹' G) = Set.univ := by_contra fun hnu =>
        hBAF (φ '' (fB ⁻¹' G)) ⟨_, ⟨b₀.val, b₀.property, hb₀C₁⟩, hb₀G, rfl⟩ hnu himg_ba
      obtain ⟨x, hxG, hxq⟩ := Set.eq_univ_iff_forall.mp huniv (Quotient.mk _ ⟨a₀, ha₀⟩)
      exact ⟨fB x, hxG, x.property.2, hσ.1.symm (Quotient.exact (s := hσC₁.setoid) hxq)⟩
    · obtain ⟨x₀, hx₀B, hx₀C₁, hx₀σ⟩ := hne
      exact ⟨b₀, hb₀G, hb₀C₁, hσ.1.trans hx₀σ
        (hωsub ⟨hC'.rel_of_mem hx₀C₁ hb₀C₁, hB.rel_of_mem hx₀B b₀.property⟩)⟩

/-- Inductive step for part `(d)` of `inter_chain_binAbs_central_and_dividing`: a dividing
congruence `δ` of `B` either sees `B ∩ C` surject onto `B/δ` or contains `ω₁ ∩ ω₂`, using a
two-pass `powerCongQuot_chain` descent (`Set.univ → B → B ∩ C`). -/
theorem inter_chain_dividing_step {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) {k l : ℕ} {ω₁ ω₂ δ : SetRel α α} {B C : Set α}
    (hB : IsGlobalStrongChain A k ω₁ Set.univ B) (hC : IsGlobalStrongChain A l ω₂ Set.univ C)
    (hne : (B ∩ C).Nonempty)
    (hihCB : ∀ {l' : ℕ} {ω₂' : SetRel α α} {C₁ : Set α}, l' < l →
      IsGlobalStrongChain A l' ω₂' Set.univ C₁ → (C₁ ∩ B).Nonempty →
      (∀ (hC₁ : A.IsSubalg C₁) (H : Set C₁), H.Nonempty →
        hC₁.subtypeAlg.IsBinAbsorbing H → hC₁.subtypeAlg.IsCentralSubalg H →
        ∃ c ∈ H, c.val ∈ B) ∧
      (∀ σ : SetRel α α, A.IsDividingCong σ C₁ →
        (∀ c ∈ C₁, ∃ x ∈ C₁ ∩ B, (c, x) ∈ σ) ∨ (ω₂' ∩ ω₁ ⊆ σ)))
    (hδ : A.IsDividingCong δ B) :
    (∀ b ∈ B, ∃ x ∈ B ∩ C, (b, x) ∈ δ) ∨ (ω₁ ∩ ω₂ ⊆ δ) := by
  by_cases hsub : ω₁ ∩ ω₂ ⊆ δ
  · exact Or.inr hsub
  left
  have hθ := hB.isCong_omega.inter hC.isCong_omega
  have hδc := hδ.1.1
  have hBsub := hδ.2.2.2.1
  obtain ⟨r, e, hr, he, hinit⟩ := powerCongQuot_univ_of_isDividingCong ht hδ hθ hsub
  obtain ⟨x₀, hx₀B, hx₀C⟩ := hne
  have hdiv_mem {τ : SetRel α α} {U₁ U₂ : Set α} (hd : A.IsDividingStep τ U₁ U₂)
      {m y : α} (hm : m ∈ U₁) (hy : y ∈ U₂) (hmy : (m, y) ∈ τ) : m ∈ U₂ := by
    obtain ⟨⟨⟨hτ, _⟩, _⟩, _, _, rfl⟩ := hd
    exact ⟨hm, hτ.1.trans hy.2 (hτ.1.symm hmy)⟩
  have hpass1 := powerCongQuot_chain ht hδ hθ Set.inter_subset_left (isSubalg_univ A)
    ⟨e, he⟩ hr hB ⟨x₀, ⟨trivial, hx₀B⟩, x₀, hx₀B, hδc.1.refl x₀⟩ (by rwa [Set.univ_inter])
    (fun _ _ hU₁B hU₁ _ hGne hGba hGc =>
      let ⟨g, hg, hgB⟩ := inter_binAbs_central_of_strong hU₁B hU₁ hGne hGba hGc
      ⟨g, hg, trivial, g.val, hgB, hδc.1.refl g.val⟩)
    (fun hp _ hd hU₂B =>
      (selfInter_dividing_dichotomy ht hp hd hU₂B hδc).imp
        (fun hcov u hu =>
          let ⟨b, hb, m, hm, hbm, hmu⟩ := hcov u hu
          ⟨m, ⟨trivial, hm⟩, ⟨b, hb, hδc.1.symm hbm⟩, hmu⟩)
        (fun hsub' m hm ⟨b, hb, hmb⟩ =>
          have hb₂ := hU₂B.subset hb
          hdiv_mem hd hm.2 hb₂
            (hsub' ⟨hmb, hp.rel_of_mem hm.2 (hd.toGlobalStrongStep.2.2.1.subset hb₂)⟩)))
  have hpass2 := powerCongQuot_chain ht hδ hθ Set.inter_subset_right hBsub
    ⟨e, he⟩ hr hC ⟨x₀, ⟨hx₀B, hx₀C⟩, x₀, hx₀B, hδc.1.refl x₀⟩
    (fun b => let ⟨a, ha, hθa, hδa⟩ := hpass1 b
      ⟨a, fun i => ⟨(ha i).2, trivial⟩, hθa, hδa⟩)
    (fun hp hj hU₁C hU₁ _ hGne hGba hGc =>
      let ⟨g, hg, hgB⟩ := (hihCB hj hp ⟨x₀, hU₁C.subset hx₀C, hx₀B⟩).1 hU₁ _ hGne hGba hGc
      ⟨g, hg, hgB, g.val, hgB, hδc.1.refl g.val⟩)
    (fun hp hj hd hU₂C =>
      have hx₀U₂ := hU₂C.subset hx₀C
      have hx₀U₁ := hd.toGlobalStrongStep.2.2.1.subset hx₀U₂
      (hihCB hj hp ⟨x₀, hx₀U₁, hx₀B⟩).2 _ hd.1 |>.imp
        (fun hcov u hu =>
          let ⟨x, ⟨hxU₁, hxB⟩, hux⟩ := hcov u hu
          ⟨x, ⟨hxB, hxU₁⟩, ⟨x, hxB, hδc.1.refl x⟩, hd.1.1.1.1.symm hux⟩)
        (fun hsub' m hm _ =>
          hdiv_mem hd hm.2 hx₀U₂
            (hsub' ⟨hp.rel_of_mem hm.2 hx₀U₁, hB.rel_of_mem hm.1 hx₀B⟩)))
  obtain ⟨a, haBC, _, haδ⟩ := hpass2 e
  intro b hb
  obtain ⟨i, hi⟩ := he b hb
  exact ⟨a i, haBC i, hδc.1.symm (hδc.1.trans (haδ i) hi)⟩

public section

/-- Simultaneous induction (on `k + l`) proving both `(s)` (every nonempty BA+central subalgebra of
`B` meets `C`) and `(d)` (every dividing congruence `δ` of `B` either sees `B ∩ C` surject onto
`B/δ` or contains `ω₁ ∩ ω₂`) for intersecting global strong chains `B, C ≪ A`. -/
theorem inter_chain_binAbs_central_and_dividing {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) {k l : ℕ} {ω₁ ω₂ : SetRel α α} {B C : Set α}
    (hB : IsGlobalStrongChain A k ω₁ Set.univ B) (hC : IsGlobalStrongChain A l ω₂ Set.univ C)
    (hne : (B ∩ C).Nonempty) :
    (∀ (hBsub : A.IsSubalg B) (G : Set B), G.Nonempty →
      hBsub.subtypeAlg.IsBinAbsorbing G → hBsub.subtypeAlg.IsCentralSubalg G →
      ∃ b ∈ G, b.val ∈ C) ∧
    (∀ δ : SetRel α α, A.IsDividingCong δ B →
      (∀ b ∈ B, ∃ x ∈ B ∩ C, (b, x) ∈ δ) ∨ (ω₁ ∩ ω₂ ⊆ δ)) := by
  induction hm : k + l using Nat.strong_induction_on generalizing k l ω₁ ω₂ B C with
  | ind m ih =>
    have hihCB := fun {l' : ℕ} {ω₂' : SetRel α α} {C₁ : Set α} (hl' : l' < l)
        (hC' : IsGlobalStrongChain A l' ω₂' Set.univ C₁) (hne' : (C₁ ∩ B).Nonempty) =>
      ih (l' + k) (by omega) hC' hB hne' rfl
    exact ⟨fun hBsub G hGne hGba hGc =>
        inter_chain_binAbs_central_step hB hC hne hBsub hGne hGba hGc
          (fun hl' hC' hne' => (ih (k + _) (by omega) hB hC' hne' rfl).1 hBsub G hGne hGba hGc)
          hihCB,
      fun _ hδ => inter_chain_dividing_step ht hB hC hne hihCB hδ⟩

end

end Cslib.Logic.Polymorphism.IdemAlg
