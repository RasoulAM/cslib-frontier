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
public import CslibFrontier.Logics.Polymorphism.StrongSubalgTypes.Basic

import CslibFrontier.Logics.Polymorphism.FourTypes
import CslibFrontier.Logics.Polymorphism.StrongSubalg
import Mathlib.Tactic.FinCases

/-!
# Typed Global Strong Subalgebras: Stable Intersection Helpers

Internal submodule (imported privately by `CslibFrontier.Logics.Polymorphism.StrongSubalgTypes`,
never re-exported) supplying the face restriction `stepFace` and geometric/cardinality helpers used
in the classification of inclusion-minimal families of typed global strong steps with empty
intersection (`disjoint_typedStrongStep_classify`).

## Main definitions

* `Cslib.Logic.Polymorphism.IdemAlg.stepFace`

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.isGlobalStrongSubalg_stepFace`
* `Cslib.Logic.Polymorphism.IdemAlg.rel_subset_of_isPCCong_bridgeDiag`
* `Cslib.Logic.Polymorphism.IdemAlg.natCard_eq_two_of_central_stepFace`
* `Cslib.Logic.Polymorphism.IdemAlg.natCard_eq_two_of_dividing_eq`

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

/-! ### Central-subalgebra helper (file-local) -/

/-- Three pairwise-intersecting central subalgebras of a finite idempotent algebra have nonempty
triple intersection (via a shared ternary absorbing term for `C₁ ×ˢ C₂` and `C₃`). -/
theorem three_central_inter_nonempty {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} {C₁ C₂ C₃ : Set α}
    (h1 : A.IsCentralSubalg C₁) (h2 : A.IsCentralSubalg C₂) (h3 : A.IsCentralSubalg C₃)
    (h12 : (C₁ ∩ C₂).Nonempty) (h13 : (C₁ ∩ C₃).Nonempty) (h23 : (C₂ ∩ C₃).Nonempty) :
    (C₁ ∩ C₂ ∩ C₃).Nonempty := by
  obtain ⟨x12, hx12_1, hx12_2⟩ := h12
  obtain ⟨x13, hx13_1, hx13_3⟩ := h13
  obtain ⟨x23, hx23_2, hx23_3⟩ := h23
  have hprod : (A.prod A).IsCentralSubalg (C₁ ×ˢ C₂) :=
    central_inter (h1.preimage Prod.fst fun _ _ => rfl) (h2.preimage Prod.snd fun _ _ => rfl)
  obtain ⟨t, ht12, ht3⟩ := common_ternary hprod h3
  let x : Fin 3 → α := ![x12, x13, x23]
  refine ⟨A.eval t x, ⟨?_, ?_⟩, ht3.2.2.2 x 0 (fun _ => trivial) fun i hi => by
      fin_cases i
      · exact (hi rfl).elim
      · exact hx13_3
      · exact hx23_3⟩
  · have h := ht12.2.2.2 (fun i => (x i, x12)) 2 (fun _ => trivial) fun i hi => by
      refine ⟨?_, hx12_2⟩
      fin_cases i
      · exact hx12_1
      · exact hx13_1
      · exact (hi rfl).elim
    rw [eval_prod] at h; exact h.1
  · have h := ht12.2.2.2 (fun i => (x12, x i)) 1 (fun _ => trivial) fun i hi => by
      refine ⟨hx12_1, ?_⟩
      fin_cases i
      · exact hx12_2
      · exact (hi rfl).elim
      · exact hx23_2
    rw [eval_prod] at h; exact h.2

public section

/-- Given indexed families of parent sets `B` and child sets `C`, the face `stepFace B C s`
keeps all parent memberships `B i` and all child memberships `C i` outside `s`. -/
@[expose] def stepFace {α : Type u} {ι : Type v} (B C : ι → Set α) (s : Set ι) : Set α :=
  {x | (∀ i, x ∈ B i) ∧ ∀ i, i ∉ s → x ∈ C i}

/-- Any nonempty `stepFace B C s` of global strong subalgebras is again a global strong
subalgebra of `Set.univ` in a finite Taylor algebra. -/
theorem isGlobalStrongSubalg_stepFace {sig : AlgSig.{w}} {α : Type u} {ι : Type v} [Finite α]
    {A : IdemAlg sig α} {B C : ι → Set α} (ht : A.HasTaylorTerm)
    (hb : ∀ i, A.IsGlobalStrongSubalg Set.univ (B i))
    (hc : ∀ i, A.IsGlobalStrongSubalg Set.univ (C i)) {s : Set ι}
    (hne : (stepFace B C s).Nonempty) : A.IsGlobalStrongSubalg Set.univ (stepFace B C s) := by
  let S := Set.range B ∪ C '' sᶜ
  have eq : stepFace B C s = Set.univ ∩ ⋂₀ S := by
    ext x
    simp only [stepFace, S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ, true_and,
      Set.sInter_union, Set.sInter_range, Set.sInter_image, Set.mem_iInter, Set.mem_compl_iff]
  rw [eq] at hne ⊢
  refine isGlobalStrongSubalg_inter_sInter ht
    (.refl (hne.mono Set.inter_subset_left) (isSubalg_univ _)) S ?_ hne
  rintro _ (⟨i, rfl⟩ | ⟨i, _, rfl⟩)
  · exact hb i
  · exact hc i

/-- A congruence bridge `δ` from a PC congruence `ρ` to an irreducible congruence `τ` with diagonal
trace `ρ.comp τ` forces `τ ⊆ ρ` (otherwise `δ.comp δ.inv` would witness linearity of `ρ`). -/
theorem rel_subset_of_isPCCong_bridgeDiag {sig : AlgSig.{w}} {α : Type u} {A : IdemAlg sig α}
    {ρ τ : SetRel α α} (hp : A.IsPCCong ρ) (ht : A.IsIrredCong τ)
    {δ : SetRel (α × α) (α × α)} (hd : IsCongBridge A A ρ τ δ)
    (he : bridgeDiag δ = ρ.comp τ) : τ ⊆ ρ := by
  obtain ⟨hb, heq⟩ := IsCongBridge.comp_of_isIrredCong ht hd hd.symm
  have sub : ρ.comp τ ⊆ bridgeDiag (δ.comp δ.inv) := by
    rw [heq]
    rintro ⟨a, b⟩ hab
    have h : (a, b) ∈ bridgeDiag δ := he.symm ▸ hab
    have g : (b, b) ∈ bridgeDiag δ := he.symm ▸ (⟨b, hp.1.1.1.refl _, ht.1.1.refl _⟩ :
      (b, b) ∈ ρ.comp τ)
    exact ⟨b, h, g⟩
  by_contra hn
  exact hp.2 ⟨hp.1, _, hb, fun ⟨a, b⟩ h => sub ⟨b, h, ht.1.1.refl b⟩,
    fun h => hn fun ⟨a, b⟩ h' => h (sub ⟨a, hp.1.1.1.refl a, h'⟩)⟩

/-- A family of central subalgebras inside subalgebras `B i` of a finite idempotent algebra with
empty intersection, nonempty single-index faces `stepFace B C {i}`, and at least two indices has
cardinality exactly `2`. -/
theorem natCard_eq_two_of_central_stepFace {sig : AlgSig.{w}} {α : Type u} {ι : Type v}
    [Finite α] {A : IdemAlg sig α} {B C : ι → Set α} (hb : ∀ i, A.IsSubalg (B i))
    (hc' : ∀ i, (hb i).subtypeAlg.IsCentralSubalg (Subtype.val ⁻¹' C i))
    (hn : ∀ x, (∀ i, x ∈ C i) → False)
    (hx : ∀ i, (stepFace B C {i}).Nonempty) {i j : ι} (hij : i ≠ j) : Nat.card ι = 2 := by
  refine (Nat.card_eq_two_iff' i).mpr ⟨j, hij.symm, fun l hli => by_contra fun (hlj : l ≠ j) => ?_⟩
  let W := stepFace B C {i, j, l}
  have mem (a : ι) (ha : a ∈ ({i, j, l} : Set ι)) : ∃ x ∈ W, ∀ r, r ≠ a → x ∈ C r := by
    obtain ⟨x, h⟩ := hx a
    exact ⟨x, ⟨h.1, fun r hr => h.2 r fun eq => hr ((Set.mem_singleton_iff.mp eq).symm ▸ ha)⟩, h.2⟩
  obtain ⟨x, hxw, h1⟩ := mem i (by simp)
  obtain ⟨y, hyw, h2⟩ := mem j (by simp)
  obtain ⟨z, hzw, h3⟩ := mem l (by simp)
  have hw : A.IsSubalg W := fun _ f u hu =>
    ⟨fun a => (hb a).op_mem f u fun r => (hu r).1 a, fun a ha =>
      let ⟨_, _, hsub, _⟩ := (hc' a).1
      hsub.op_mem f (fun r => ⟨u r, (hu r).1 a⟩) fun r => (hu r).2 a ha⟩
  have cent : ∀ a, hw.subtypeAlg.IsCentralSubalg (Subtype.val ⁻¹' C a) :=
    fun a => (hc' a).preimage (fun t : W => ⟨t.val, t.property.1 a⟩) fun _ _ => rfl
  obtain ⟨t, ⟨ti, tj⟩, tl⟩ := three_central_inter_nonempty (cent i) (cent j) (cent l)
    ⟨⟨z, hzw⟩, h3 i hli.symm, h3 j hlj.symm⟩ ⟨⟨y, hyw⟩, h2 i hij, h2 l hlj⟩
    ⟨⟨x, hxw⟩, h1 j hij.symm, h1 l hli⟩
  refine hn t fun r => ?_
  by_cases h : r ∈ ({i, j, l} : Set ι)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl
    · exact ti
    · exact tj
    · exact tl
  · exact t.property.2 r h

/-- If two distinct indices `i ≠ j` have dividing steps for the same congruence `ω`, the
single-index face at `i` meets `(C i)ᶜ`, and every other single-index face is nonempty, then no
third index can exist, so `Nat.card ι = 2`. -/
theorem natCard_eq_two_of_dividing_eq {sig : AlgSig.{w}} {α : Type u} {ι : Type v}
    {A : IdemAlg sig α} {B C : ι → Set α} {ω : SetRel α α} {i j : ι} (hij : i ≠ j)
    (hdi : A.IsDividingStep ω (B i) (C i)) (hdj : A.IsDividingStep ω (B j) (C j))
    (hxi : ∃ x ∈ stepFace B C {i}, x ∉ C i)
    (hxl : ∀ l, l ≠ i → l ≠ j → (stepFace B C {l}).Nonempty) : Nat.card ι = 2 := by
  refine (Nat.card_eq_two_iff' i).mpr ⟨j, hij.symm, fun l hli => by_contra fun (hlj : l ≠ j) => ?_⟩
  obtain ⟨x, hx', hn⟩ := hxi
  obtain ⟨y, hy⟩ := hxl l hli hlj
  obtain ⟨hi, a, _, ei⟩ := hdi
  obtain ⟨hj, b, _, ej⟩ := hdj
  have hay := ((Set.ext_iff.mp ei y).mp (hy.2 i hli.symm)).2
  have hby := ((Set.ext_iff.mp ej y).mp (hy.2 j hlj.symm)).2
  have hbx := ((Set.ext_iff.mp ej x).mp (hx'.2 j hij.symm)).2
  have hyx : (y, x) ∈ ω := hj.1.1.1.trans (hj.1.1.1.symm hby) hbx
  exact hn ((Set.ext_iff.mp ei x).mpr ⟨hx'.1 i, hi.1.1.1.trans hay hyx⟩)

end

end Cslib.Logic.Polymorphism.IdemAlg
