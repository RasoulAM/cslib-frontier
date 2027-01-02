/-
Copyright (c) 2027 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.StrongSubalg.Basic
public import CslibFrontier.Logics.Polymorphism.MonolithBridge
public import CslibFrontier.Logics.Polymorphism.Rectangularity
public import CslibFrontier.Logics.Polymorphism.StrongSubalgTypes.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.Logics.Polymorphism.FourTypes
import CslibFrontier.Logics.Polymorphism.FourTypes.Simple
import CslibFrontier.Logics.Polymorphism.StrongSubalg
import CslibFrontier.Logics.Polymorphism.StrongSubalgTypes.AnchoredBridge
import CslibFrontier.Logics.Polymorphism.StrongSubalgTypes.LinearCong
import CslibFrontier.Logics.Polymorphism.StrongSubalgTypes.MaximalSeparating
import CslibFrontier.Logics.Polymorphism.StrongSubalgTypes.StableIntersection
import Mathlib.Tactic.FinCases

/-!
# Typed Global Strong Subalgebras, Linear and PC Congruences, and Stable Intersection

This module refines the coarse global strong subalgebra theory in
`CslibFrontier.Logics.Polymorphism.StrongSubalg` by separating irreducible dividing congruences
into linear (`IsLinearCong`) and polynomially complete (`IsPCCong`) types and establishing their
structural, bridge-propagation, linearization, stable-intersection, and maximal-separation theory:

* **Typed step refinement:** `isGlobalStrongStep_iff_exists_isTypedStrongStep`.
* **Linear congruences, abelian covers, and absorption-freeness:** `isLinearCong_iff_isAbelianOver`
  and `isHereditarilyAbsFree_block`.
* **Prime linear WNU and PC quotients:**
  `isPrimeLinearWNU_of_isLinearCong_cover_univ`, `isLinearCong_of_isPrimeLinearWNU`,
  `iInter_isLinearCong_cover_univ`, and `exists_perfectLinearMap_of_bridgeDiag_univ` (on
  special-WNU algebras), and `isPCCong_of_isPolynomiallyComplete` (over arbitrary `AlgSig`).
* **Congruence-bridge propagation:** `isLinearCong_of_isCongBridge`.
* **Stable intersection classification:** `disjoint_typedStrongStep_classify` and
  `disjoint_typedStrongStep_subdirectPi_classify`.
* **Maximal separating congruences:** `maximal_separating_cong_eq_sInter`.

Core definitions (`IsLinearCong`, `IsPCCong`, `StrongStepKind`, `IsTypedStrongStep`) together with
`IsCongBridge.comp_of_isIrredCong` live in `StrongSubalgTypes.Basic` and are re-exported here
(`IsCongBridge.symm` and `isCongBridge_of_surjHom` live in `Bridge`).
Internal proof submodules (`AnchoredBridge`, `LinearCong`, `MaximalSeparating`, and
`StableIntersection`) are imported privately.

## Provenance

Independent universal-algebraic formulation motivated by finite-domain CSP dichotomy proofs.
Background universal-algebraic and polymorphism notions follow [Barto and Kozik][BartoKozik2012],
[Barto, Krokhin, and Willard][BartoKrokhinWillard2017], and
[Burris and Sankappanavar][BurrisSankappanavar1981].

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.isGlobalStrongStep_iff_exists_isTypedStrongStep`
* `Cslib.Logic.Polymorphism.IdemAlg.isLinearCong_iff_isAbelianOver`
* `Cslib.Logic.Polymorphism.IdemAlg.isHereditarilyAbsFree_block`
* `Cslib.Logic.Polymorphism.IdemAlg.isPrimeLinearWNU_of_isLinearCong_cover_univ`
* `Cslib.Logic.Polymorphism.IdemAlg.isLinearCong_of_isPrimeLinearWNU`
* `Cslib.Logic.Polymorphism.IdemAlg.isPCCong_of_isPolynomiallyComplete`
* `Cslib.Logic.Polymorphism.IdemAlg.iInter_isLinearCong_cover_univ`
* `Cslib.Logic.Polymorphism.IdemAlg.exists_perfectLinearMap_of_bridgeDiag_univ`
* `Cslib.Logic.Polymorphism.IdemAlg.isLinearCong_of_isCongBridge`
* `Cslib.Logic.Polymorphism.IdemAlg.disjoint_typedStrongStep_classify`
* `Cslib.Logic.Polymorphism.IdemAlg.disjoint_typedStrongStep_subdirectPi_classify`
* `Cslib.Logic.Polymorphism.IdemAlg.maximal_separating_cong_eq_sInter`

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

/-- A coarse global strong step holds if and only if it holds for some refined step kind `k` and
witness congruence `σ`. -/
theorem isGlobalStrongStep_iff_exists_isTypedStrongStep {sig : AlgSig.{w}} {α : Type u}
    {A : IdemAlg sig α} {B C : Set α} :
    IsGlobalStrongStep A B C ↔ ∃ (k : StrongStepKind) (σ : SetRel α α),
      IsTypedStrongStep A k σ B C := by
  constructor
  · rintro ⟨hB, hne, hss, hC, h1 | h2 | h3 | ⟨σ, h4⟩⟩
    · exact ⟨.binAbs, Set.univ, hB, hne, hss, hC, h1⟩
    · exact ⟨.central, Set.univ, hB, hne, hss, hC, h2⟩
    · exact ⟨.both, Set.univ, hB, hne, hss, hC, h3⟩
    · by_cases hl : IsLinearCong A σ
      · exact ⟨.linear, σ, hB, hne, hss, hC, hl, h4⟩
      · exact ⟨.pc, σ, hB, hne, hss, hC, ⟨h4.1.1, hl⟩, h4⟩
  · rintro ⟨k, σ, hB, hne, hss, hC, hk⟩
    refine ⟨hB, hne, hss, hC, ?_⟩
    cases k with
    | binAbs => exact Or.inl hk
    | central => exact Or.inr (Or.inl hk)
    | both => exact Or.inr (Or.inr (Or.inl hk))
    | linear => exact Or.inr (Or.inr (Or.inr ⟨σ, hk.2⟩))
    | pc => exact Or.inr (Or.inr (Or.inr ⟨σ, hk.2⟩))

/-- On a finite Taylor algebra, an irreducible congruence `σ` is linear if and only if its least
strict stable cover `irredCongCover A σ` is a congruence abelian over `σ`. -/
theorem isLinearCong_iff_isAbelianOver {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) {σ : SetRel α α} (hσ : IsIrredCong A σ) :
    IsLinearCong A σ ↔ A.IsCong (irredCongCover A σ) ∧ A.IsAbelianOver (irredCongCover A σ) σ := by
  refine ⟨?_, fun h => isLinearCong_of_isAbelianOver hσ h.2⟩
  rintro ⟨hir, L, hL, hlt⟩
  obtain ⟨hsub, hstable, hlt', hinv, _⟩ := irredCongCover_spec hir
  have r (x : α) := hlt'.subset (hir.1.1.refl x)
  have hcov := linear_cover hir.1.1.refl hL hlt
  refine ⟨⟨⟨r, fun hab => hinv ▸ hab, ?_⟩, hsub⟩,
    termCondition_of_selfBridge hL (fun a => hlt.subset (hir.1.1.refl a)) hcov.1 hcov.2⟩
  intro a b c hab hbc
  obtain ⟨m, w, hw⟩ := exists_specialWNUTerm_of_hasWNUTerm A
    ((hasTaylorTerm_iff_hasWNUTerm A).mp ht)
  let i : Fin m := ⟨0, by have := hw.1.1; omega⟩
  let j : Fin m := ⟨1, hw.1.1⟩
  have hij : i ≠ j := by simp [i, j]
  let x := Function.update (fun _ : Fin m => b) i a
  let y := Function.update (fun _ : Fin m => b) j c
  have hv := hsub.eval_mem w (x := fun k => (x k, y k)) (fun k => by
    by_cases e : k = i
    · subst k; simpa [x, y, hij] using hab
    by_cases e' : k = j
    · subst k; simpa [x, y, e] using hbc
    simpa [x, y, e, e'] using r b)
  rw [eval_prod] at hv
  exact hstable _ _ _ _ hv (linear_dissenter ⟨hir, L, hL, hlt⟩ hw hab i)
    (linear_dissenter ⟨hir, L, hL, hlt⟩ hw (hinv ▸ hbc) j)

/-- For any subalgebra `B` contained inside a single block of `irredCongCover A σ` for a linear
congruence `σ` of a finite Taylor algebra `A`, the restricted quotient `B / σ` is hereditarily
absorption-free. -/
theorem isHereditarilyAbsFree_block {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) {σ : SetRel α α} (hσ : IsLinearCong A σ)
    {B : Set α} (hB : A.IsSubalg B) (hcov : B ×ˢ B ⊆ A.irredCongCover σ) :
    (hσ.1.1.restrict hB).quotAlg.IsHereditarilyAbsFree := by
  let hq := hσ.1.1.restrict hB
  intro S hS
  let u (x : S) : B := @Quotient.out B hq.setoid x.val
  let f (x : S) : α := (u x).val
  have cov (x y : S) : (f x, f y) ∈ A.irredCongCover σ := hcov ⟨(u x).property, (u y).property⟩
  have exactF (x y : S) (h : (f x, f y) ∈ σ) : x = y := Subtype.ext <|
    (@Quotient.out_eq B hq.setoid x.val).symm.trans
      ((@Quotient.sound B hq.setoid (u x) (u y) h).trans (@Quotient.out_eq B hq.setoid y.val))
  have liftEval {k : ℕ} (t : sig.toLanguage.Term (Fin k)) (x : Fin k → S) :
      (A.eval t (f ∘ x), f (hS.subtypeAlg.eval t x)) ∈ σ := by
    change (A.eval t (Subtype.val ∘ u ∘ x), _) ∈ σ
    rw [← hB.subtypeAlg_eval_val t (u ∘ x)]
    apply @Quotient.exact B hq.setoid _ _
    exact (hq.quotAlg_eval_mk t (u ∘ x)).symm.trans
      ((congrArg (hq.quotAlg.eval t)
        (funext fun i => @Quotient.out_eq B hq.setoid (x i).val)).trans
        ((hS.subtypeAlg_eval_val t x).symm.trans
          (@Quotient.out_eq B hq.setoid (hS.subtypeAlg.eval t x).val).symm))
  obtain ⟨hir, L, hL, hlt⟩ := hσ
  have r := hir.1.1.refl
  have hP := (IsCongBridge.comp_of_isIrredCong hir hL hL.symm).1
  have hlc := linear_cover r hL hlt
  obtain ⟨m, w, hw⟩ := exists_specialWNUTerm_of_hasWNUTerm A
    ((hasTaylorTerm_iff_hasWNUTerm A).mp ht)
  refine isAbsFree_of_rows hS.subtypeAlg (fun a b c d => ((f a, f b), (f c, f d)) ∈ L.comp L.inv)
    (fun a b => let ⟨z, hz⟩ := hlc.2 _ (cov a b); ⟨z, hz, hz⟩)
    (fun a b => ⟨(f b, f b), hlc.1 (cov a b), hlt.subset (r (f b))⟩)
    (fun _ b c h => exactF b c ((hP.mem_iff _ _ _ _ h).mp (r _))) (fun t a b c d h => ?_)
    w ⟨0, by have := hw.1.1; omega⟩ ⟨1, hw.1.1⟩ (by simp) (fun x y l _ => ?_)
  · have he := hP.isSubalg.eval_mem t
      (x := fun i => ((f (a i), f (b i)), (f (c i), f (d i)))) h
    simp only [eval_prod, Function.comp_def] at he
    exact hP.saturated _ _ _ _ _ _ _ _ he
      (liftEval t a) (liftEval t b) (liftEval t c) (liftEval t d)
  · apply exactF
    have e := liftEval w (Function.update (fun _ => y) l x)
    rw [Function.comp_update] at e
    exact hir.1.1.trans (hir.1.1.symm e) (linear_dissenter ⟨hir, L, hL, hlt⟩ hw (cov x y) l)

/-- A linear congruence `σ` with universal cover `irredCongCover A σ = Set.univ` on a special-WNU
algebra has prime linear WNU quotient. -/
theorem isPrimeLinearWNU_of_isLinearCong_cover_univ {m : ℕ} [NeZero m] {α : Type u}
    {A : IdemAlg (wnuSig m) α} (hw : A.IsSpecialWNUTerm (wnuTerm m))
    {σ : SetRel α α} (hlin : IsLinearCong A σ) (hcov : irredCongCover A σ = Set.univ) :
    hlin.1.1.quotAlg.IsPrimeLinearWNU := by
  obtain ⟨hirr, δ, hδ, hss⟩ := hlin
  obtain ⟨hσ, hne, _⟩ := hirr
  have hd : Set.univ ⊆ bridgeDiag δ := hcov.ge.trans (linear_cover hσ.1.refl hδ hss).1
  have hab : A.IsAbelianOver Set.univ σ := termCondition_of_selfBridge hδ
    (fun a => hd (Set.mem_univ (a, a))) hd
    (fun p hp => (linear_cover hσ.1.refl hδ hss).2 p (hcov.ge hp))
  obtain ⟨⟨a₀, b₀⟩, hab₀⟩ := Set.nonempty_compl.mpr hne
  have _ : Nontrivial (Quotient hσ.setoid) :=
    ⟨Quotient.mk hσ.setoid a₀, Quotient.mk hσ.setoid b₀, fun h => hab₀ (Quotient.exact h)⟩
  obtain ⟨_, hσU, G, hop⟩ := exists_affineGroup_of_isAbelianOver A hw hσ (isCong_univ A) hab a₀
  let e : Quotient hσ.setoid ≃ Quotient hσU.setoid :=
    Equiv.ofBijective (Quotient.lift (fun a : α => Quotient.mk hσU.setoid ⟨a, trivial⟩)
        fun _ _ h => Quotient.sound h)
      ⟨fun q₁ q₂ h => Quotient.inductionOn₂ q₁ q₂ (fun _ _ hxy =>
          Quotient.sound (Quotient.exact (s := hσU.setoid) hxy)) h,
       fun q => Quotient.inductionOn q fun x => ⟨Quotient.mk hσ.setoid x.val, rfl⟩⟩
  let _ : AddCommGroup (Quotient hσU.setoid) := G.grp
  let _ : AddCommGroup (Quotient hσ.setoid) := e.addCommGroup
  refine isPrimeLinearWNU_of_op_eq_sum_isSimple hw.1.1
    (isSimple_quotAlg_of_irredCongCover_univ hσ hcov) fun x => e.injective ?_
  have hesum : e (∑ i : Fin m, x i) = ∑ i : Fin m, e (x i) := map_sum e.addEquiv x Finset.univ
  rw [hesum, ← hop]
  choose u hu using fun i => Quotient.exists_rep (x i)
  rw [show x = fun i => Quotient.mk hσ.setoid (u i) from funext fun i => (hu i).symm,
    hσ.quotAlg_op_mk]
  exact (hσU.quotAlg_op_mk (wnuOp m) fun i => ⟨u i, trivial⟩).symm

/-- A congruence whose quotient is a prime linear WNU algebra is linear. -/
theorem isLinearCong_of_isPrimeLinearWNU {m : ℕ} [NeZero m] {α : Type u}
    {A : IdemAlg (wnuSig m) α} {σ : SetRel α α} (hσ : A.IsCong σ)
    (hpl : hσ.quotAlg.IsPrimeLinearWNU) : IsLinearCong A σ := by
  have hirr : IsIrredCong A σ := (isIrredCong_and_cover_univ_of_isPrimeLinearWNU hσ hpl).1
  obtain ⟨_, p, _, e, he⟩ := hpl
  let φ : α → ZMod p := fun a => e (Quotient.mk hσ.setoid a)
  let δ : SetRel (α × α) (α × α) := {q | φ q.1.1 - φ q.1.2 = φ q.2.1 - φ q.2.2}
  have hφ_op (x : Fin m → α) : φ (A.op (wnuOp m) x) = ∑ i : Fin m, φ (x i) := by
    simp only [φ, ← hσ.quotAlg_op_mk, he]
  refine ⟨hirr, δ, ?_, Set.ssubset_iff_subset_ne.mpr ⟨fun ⟨a, b⟩ _ => by
      change φ a - φ a = φ b - φ b; simp, fun h => hirr.2.1 (h.trans (Set.eq_univ_of_forall
      fun ⟨a, b⟩ => by change φ a - φ a = φ b - φ b; simp))⟩⟩
  obtain ⟨⟨a₀, b₀⟩, hab₀⟩ := Set.nonempty_compl.mpr hirr.2.1
  exact
    { isSubalg := fun n f x hx => by
        obtain ⟨_⟩ := f; subst n
        change φ (A.op (wnuOp m) _) - φ (A.op (wnuOp m) _) =
          φ (A.op (wnuOp m) _) - φ (A.op (wnuOp m) _)
        rw [hφ_op, hφ_op, hφ_op, hφ_op, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => hx i
      saturated := fun a₁ a₂ a₁' a₂' b₁ b₂ b₁' b₂' h ha₁ ha₂ hb₁ hb₂ => by
        have eq₁ : φ a₁ = φ a₁' := congrArg e (Quotient.sound ha₁)
        have eq₂ : φ a₂ = φ a₂' := congrArg e (Quotient.sound ha₂)
        have eq₃ : φ b₁ = φ b₁' := congrArg e (Quotient.sound hb₁)
        have eq₄ : φ b₂ = φ b₂' := congrArg e (Quotient.sound hb₂)
        change φ a₁' - φ a₂' = φ b₁' - φ b₂'; rwa [← eq₁, ← eq₂, ← eq₃, ← eq₄]
      mem_iff := fun a₁ a₂ b₁ b₂ h => by
        have iff₀ : ∀ x y : α, (x, y) ∈ σ ↔ φ x = φ y := fun x y =>
          ⟨fun hxy => congrArg e (Quotient.sound hxy), fun hxy => Quotient.exact (e.injective hxy)⟩
        rw [iff₀ a₁ a₂, iff₀ b₁ b₂, ← sub_eq_zero (a := φ a₁), ← sub_eq_zero (a := φ b₁),
          show φ a₁ - φ a₂ = φ b₁ - φ b₂ from h]
      diag_left := fun a => ⟨a, by change φ a - φ a = φ a - φ a; simp⟩
      diag_right := fun b => ⟨b, by change φ b - φ b = φ b - φ b; simp⟩
      swap := fun a₁ a₂ b₁ b₂ h => by
        change φ a₂ - φ a₁ = φ b₂ - φ b₁
        simpa only [neg_sub] using congrArg Neg.neg (show φ a₁ - φ a₂ = φ b₁ - φ b₂ from h)
      nontrivial := ⟨a₀, b₀, a₀, b₀, rfl, hab₀⟩ }

/-- A proper congruence whose quotient is polynomially complete is of PC type. -/
theorem isPCCong_of_isPolynomiallyComplete {sig : AlgSig.{w}} {α : Type u}
    {A : IdemAlg sig α} {σ : SetRel α α} (hσ : A.IsCong σ) (hne : σ ≠ Set.univ)
    (hPC : hσ.quotAlg.IsPolynomiallyComplete) : IsPCCong A σ := by
  classical
  let q : α → Quotient hσ.setoid := Quotient.mk hσ.setoid
  have liftEval {k : ℕ} {β : Type u} (t : sig.toLanguage.Term (Fin k ⊕ Quotient hσ.setoid))
      (π : β → α) (u : Fin k → β) (d : Quotient hσ.setoid → β) (hd : ∀ z, π (d z) = z.out) :
      q (A.eval t fun s => π (Sum.elim u d s)) = hσ.quotAlg.eval t (Sum.elim (q ∘ π ∘ u) id) :=
    (hσ.quotAlg_eval_mk t _).symm.trans <| congrArg (hσ.quotAlg.eval t) <|
      funext <| Sum.rec (fun _ => rfl) fun z => (congrArg q (hd z)).trans z.out_eq
  have hall {S : SetRel α α} (hS : (A.prod A).IsSubalg S) (hsS : IsStableRel σ S)
      (hss : σ ⊂ S) : S = Set.univ := by
    obtain ⟨⟨a, b⟩, hab, hab'⟩ := Set.exists_of_ssubset hss
    refine Set.eq_univ_of_forall fun ⟨u, v⟩ => ?_
    obtain ⟨t, ht⟩ := hPC 1 fun x => if x 0 = q a then q u else q v
    let d₂ : Quotient hσ.setoid → α × α := fun z => (z.out, z.out)
    have hmem := hS.eval_mem t (x := Sum.elim (fun _ => (a, b)) d₂)
      (Sum.rec (fun _ => hab) fun z => hss.subset (hσ.1.refl z.out))
    simp only [eval_prod, Function.comp_def] at hmem
    have hu := (liftEval t Prod.fst (fun _ => (a, b)) d₂ fun _ => rfl).trans <|
      (ht _).trans (ite_eq_left rfl)
    have hv := (liftEval t Prod.snd (fun _ => (a, b)) d₂ fun _ => rfl).trans <|
      (ht _).trans <| ite_eq_right fun h => hab' (Quotient.exact h.symm)
    exact hsS _ _ u v hmem (Quotient.exact hu) (Quotient.exact hv)
  refine ⟨⟨hσ, hne, fun S T hS _ hsS _ hST => ?_⟩, fun ⟨_, δ, hδ, hlt⟩ => ?_⟩
  · by_cases eS : σ = S
    · exact Or.inl eS
    · right
      have hSU := hall hS hsS (Set.ssubset_iff_subset_ne.mpr
        ⟨hST.subset.trans Set.inter_subset_left, eS⟩)
      simpa only [hSU, Set.univ_inter] using hST
  · obtain ⟨a₁, a₂, b₁, b₂, hmem, hab⟩ := hδ.nontrivial
    obtain ⟨⟨x, y⟩, hxy_d, hxy⟩ := Set.exists_of_ssubset hlt
    obtain ⟨t, ht⟩ := hPC 2 fun p => if p 0 = q b₂ ∧ p 1 = q y then q b₂ else q b₁
    let w : Fin 2 → (α × α) × (α × α) := ![((a₁, a₂), (b₁, b₂)), ((x, x), (y, y))]
    let d₄ : Quotient hσ.setoid → (α × α) × (α × α) := fun z => ((z.out, z.out), (z.out, z.out))
    have hev := hδ.isSubalg.eval_mem t (x := Sum.elim w d₄)
      fun | .inl 0 => hmem | .inl 1 => hxy_d | .inr z => hlt.subset (hσ.1.refl z.out)
    simp only [eval_prod, Function.comp_def] at hev
    have ev (π : (α × α) × (α × α) → α) (hπ : ∀ z, π (d₄ z) = z.out) :=
      (liftEval t π w d₄ hπ).trans (ht _)
    have hl : (A.eval t fun s => (Sum.elim w d₄ s).1.1,
        A.eval t fun s => (Sum.elim w d₄ s).1.2) ∈ σ :=
      Quotient.exact <|
        ((ev (fun p => p.1.1) fun _ => rfl).trans (ite_eq_right fun h => hxy (Quotient.exact h.2)))
          |>.trans <| ((ev (fun p => p.1.2) fun _ => rfl).trans
            (ite_eq_right fun h => hxy (Quotient.exact h.2))).symm
    have hne_b : q b₁ ≠ q b₂ := fun h =>
      hab ((hδ.mem_iff a₁ a₂ b₁ b₂ hmem).mpr (Quotient.exact h))
    have hd1 := (ev (fun p => p.2.1) fun _ => rfl).trans (ite_eq_right fun h => hne_b h.1)
    have hd2 := (ev (fun p => p.2.2) fun _ => rfl).trans (ite_eq_left ⟨rfl, rfl⟩)
    exact hne_b <| hd1.symm.trans ((Quotient.sound ((hδ.mem_iff _ _ _ _ hev).mp hl)).trans hd2)

/-- On a special-WNU algebra, the intersection of all linear congruences with universal
cover equals `minLinearCong A`. -/
theorem iInter_isLinearCong_cover_univ {m : ℕ} [NeZero m] {α : Type u}
    {A : IdemAlg (wnuSig m) α} (hw : A.IsSpecialWNUTerm (wnuTerm m)) :
    ⋂ (ω : SetRel α α) (_ : IsLinearCong A ω ∧ irredCongCover A ω = Set.univ), ω =
      minLinearCong A := by
  ext p
  simp only [minLinearCong, Set.mem_iInter, and_imp]
  refine ⟨fun h σ ⟨hσ, hpl⟩ => ?_, fun h ω hlin hcov =>
    h ω ⟨hlin.1.1, isPrimeLinearWNU_of_isLinearCong_cover_univ hw hlin hcov⟩⟩
  exact h σ (isLinearCong_of_isPrimeLinearWNU hσ hpl)
    (isIrredCong_and_cover_univ_of_isPrimeLinearWNU hσ hpl).2

/-- An irreducible congruence `σ` on a finite special-WNU algebra admitting a self-bridge `δ` with
universal diagonal trace admits a prime `p` and a `wnuOp m`-to-sum map on `irredCongCover A σ`
into `ZMod p` vanishing precisely on `σ`. -/
theorem exists_perfectLinearMap_of_bridgeDiag_univ {m : ℕ} [NeZero m] {α : Type u} [Finite α]
    {A : IdemAlg (wnuSig m) α} (hw : A.IsSpecialWNUTerm (wnuTerm m))
    {σ : SetRel α α} (hσ : IsIrredCong A σ)
    {δ : SetRel (α × α) (α × α)} (hδ : IsCongBridge A A σ σ δ)
    (huniv : bridgeDiag δ = Set.univ) :
    ∃ (hcov : A.IsCong (irredCongCover A σ)) (p : ℕ) (_ : p.Prime)
      (f : irredCongCover A σ → ZMod p),
      (∀ u : Fin m → irredCongCover A σ,
        f (hcov.2.subtypeAlg.op (wnuOp m) u) = ∑ k : Fin m, f (u k)) ∧
      (∀ x : irredCongCover A σ, f x = 0 ↔ x.val ∈ σ) := by
  have ht : A.HasTaylorTerm := (hasTaylorTerm_iff_hasWNUTerm A).mpr ⟨m, wnuTerm m, hw.1⟩
  have hlt : σ ⊂ bridgeDiag δ := by rw [huniv]; exact Set.ssubset_univ_iff.mpr hσ.2.1
  have hc := ((isLinearCong_iff_isAbelianOver ht hσ).mp ⟨hσ, δ, hδ, hlt⟩).1
  have htc := termCondition_of_selfBridge hδ (fun a => huniv.ge (Set.mem_univ (a, a))) huniv.ge
    (Δ := A.irredCongCover σ) (linear_cover hσ.1.1.refl hδ hlt).2
  obtain ⟨_, _, _, f, hop, hz, he⟩ := exists_map_sum_of_termCondition_univ A hw hσ.1 hc htc
  obtain ⟨_, hstab, hss, _⟩ := irredCongCover_spec hσ
  refine ⟨hc, exists_zmod_of_minCover_map_sum (B := A.prod A) hc.2 hss.subset hop hz
    fun S hS hSR hsat hRS => Set.sInter_subset_of_mem
      ⟨hS, fun a b a' b' hab ha hb => hsat ⟨(a, b), hSR hab⟩
        ⟨(a', b'), hstab _ _ _ _ (hSR hab) ha hb⟩ (he _ _ ha hb) hab, hRS⟩⟩

/-- Linearity propagates across any congruence bridge from a linear congruence on a finite Taylor
algebra to an irreducible congruence on a finite idempotent algebra over the same signature. -/
theorem isLinearCong_of_isCongBridge {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    [Finite α] [Finite β] {A₁ : IdemAlg sig α} {A₂ : IdemAlg sig β}
    (ht₁ : A₁.HasTaylorTerm) {σ₁ : SetRel α α} {σ₂ : SetRel β β}
    (h₁ : IsLinearCong A₁ σ₁) (h₂ : IsIrredCong A₂ σ₂)
    {δ : SetRel (α × α) (β × β)} (hδ : IsCongBridge A₁ A₂ σ₁ σ₂ δ) :
    IsLinearCong A₂ σ₂ := by
  obtain ⟨L, hL, hlt⟩ := h₁.2
  have rs := h₁.1.1.1.refl
  have g := (IsCongBridge.comp_of_isIrredCong h₁.1 hL hδ).1
  have j := (IsCongBridge.comp_of_isIrredCong h₁.1 g.symm g).1
  by_cases bigger : σ₂ ⊂ bridgeDiag ((L.comp δ).inv.comp (L.comp δ))
  · exact ⟨h₂, _, j, bigger⟩
  have hu : ∀ a c d, (a, c) ∈ bridgeDiag (L.comp δ) → (a, d) ∈ bridgeDiag (L.comp δ) →
      (c, d) ∈ σ₂ := fun a c d u v => by_contra fun ne => bigger
    ⟨fun ⟨x, y⟩ xy => let ⟨z, hz⟩ := g.diag_right x
      ⟨(z, z), hz, g.saturated _ _ _ _ _ _ _ _ hz (rs z) (rs z) xy xy⟩,
      fun sub => ne (sub ⟨(a, a), u, v⟩)⟩
  refine isLinearCong_of_anchoredBridge ht₁ h₁ h₂ g hu fun a b c ab ac => ?_
  obtain ⟨d, hd⟩ := hδ.diag_left b
  have dc := hu a d c ⟨(b, b), (linear_cover rs hL hlt).1 ab, hd⟩ ac
  exact ⟨(b, b), hlt.subset (rs b), hδ.saturated _ _ _ _ _ _ _ _ hd (rs b) (rs b) dc dc⟩

end

/-! ### Pair classification and pullback helpers for stable intersection (file-local) -/

/-- Restrict a non-`.both` typed strong step `C <_{k(σ)} B` to a global strong subalgebra `W ⊆ B`
meeting both `C` and `Cᶜ`. -/
theorem typedStep_restrict_face {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) {k : StrongStepKind} {σ : SetRel α α}
    {B C W : Set α} (hB : A.IsGlobalStrongSubalg Set.univ B)
    (hBC : A.IsTypedStrongStep k σ B C) (hW : A.IsGlobalStrongSubalg Set.univ W)
    (hWB : W ⊆ B) (hne : (C ∩ W).Nonempty) (hout : ∃ z ∈ W, z ∉ C) (hboth : k ≠ .both) :
    (k = .binAbs ∧ hW.isSubalg_right.subtypeAlg.IsBinAbsorbing (Subtype.val ⁻¹' C)) ∨
    (k = .central ∧ hW.isSubalg_right.subtypeAlg.IsCentralSubalg (Subtype.val ⁻¹' C)) ∨
    ((k = .linear ∧ A.IsLinearCong σ ∨ k = .pc ∧ A.IsPCCong σ) ∧
      A.IsDividingStep σ W (C ∩ W)) := by
  let f : W → B := fun z => ⟨z, hWB z.property⟩
  have div : A.IsDividingStep σ B C → A.IsDividingStep σ W (C ∩ W) := fun h => by
    have hh := isDividingStep_inter_strong ht hB hW h hne
    rw [Set.inter_eq_self_of_subset_right hWB] at hh
    obtain ⟨z, hz, hz'⟩ := hout
    exact hh.resolve_left fun he => hz' ((Set.ext_iff.mp he z).mpr hz).1
  obtain ⟨_, _, _, _, h⟩ := hBC
  cases k with
  | binAbs => exact .inl ⟨rfl, h.preimage (A := hW.isSubalg_right.subtypeAlg) f fun _ _ => rfl⟩
  | central =>
    exact .inr (.inl ⟨rfl, h.preimage (A := hW.isSubalg_right.subtypeAlg) f fun _ _ => rfl⟩)
  | both => exact (hboth rfl).elim
  | linear => exact .inr (.inr ⟨.inl ⟨rfl, h.1⟩, div h.2⟩)
  | pc => exact .inr (.inr ⟨.inr ⟨rfl, h.1⟩, div h.2⟩)

/-- Any two distinct indices `i ≠ j` in a `.both`-free minimal family of typed strong steps with
empty intersection share the same step kind, and when dividing admit a congruence bridge whose
diagonal trace equals `(σ i).comp (σ j)`. -/
theorem classifyPair {sig : AlgSig.{w}} {α : Type u} {ι : Type v} [Finite α]
    {A : IdemAlg sig α} {B C : ι → Set α} {k : ι → StrongStepKind} {σ : ι → SetRel α α}
    (ht : A.HasTaylorTerm) (hb : ∀ i, A.IsGlobalStrongSubalg Set.univ (B i))
    (hs : ∀ i, A.IsTypedStrongStep (k i) (σ i) (B i) (C i))
    (hc : ∀ i, A.IsGlobalStrongSubalg Set.univ (C i))
    (hn : ∀ x, (∀ i, x ∈ C i) → False) (hboth : ∀ l, k l ≠ .both)
    (hx : ∀ i, ∃ x ∈ stepFace B C {i}, x ∉ C i) {i j : ι} (hij : i ≠ j) :
    k i = k j ∧ (k i = .linear ∨ k i = .pc → ∃ δ, IsCongBridge A A (σ i) (σ j) δ ∧
      bridgeDiag δ = (σ i).comp (σ j)) := by
  let W := stepFace B C {i, j}
  have mem {l : ι} (hl : l ∈ ({i, j} : Set ι)) :
      ∃ x ∈ W, x ∉ C l ∧ ∀ r, r ≠ l → x ∈ C r := by
    obtain ⟨x, hx', h⟩ := hx l
    exact ⟨x, ⟨hx'.1, fun r hr => hx'.2 r fun eq => hr ((Set.mem_singleton_iff.mp eq).symm ▸ hl)⟩,
      h, hx'.2⟩
  obtain ⟨x, hxw, hxn, hxi⟩ := mem (Set.mem_insert_self i {j})
  obtain ⟨y, hyw, hyn, hyj⟩ := mem (Set.mem_insert_of_mem i rfl)
  have hw := isGlobalStrongSubalg_stepFace ht hb hc ⟨x, hxw⟩
  have dis : ∀ z ∈ W, z ∈ C i → z ∈ C j → False := fun z hz a b => hn z fun r => by
    by_cases e : r = i
    · exact e ▸ a
    by_cases d : r = j
    · exact d ▸ b
    exact hz.2 r (by simp [e, d])
  have hi' : (C i ∩ W).Nonempty := ⟨y, hyj i hij, hyw⟩
  have hj' : (C j ∩ W).Nonempty := ⟨x, hxi j hij.symm, hxw⟩
  have res := fun l => typedStep_restrict_face ht (hb l) (hs l) hw (fun _ h => h.1 l)
  have ci := res i hi' ⟨x, hxw, hxn⟩ (hboth i)
  have cj := res j hj' ⟨y, hyw, hyn⟩ (hboth j)
  have emp : (C i ∩ W) ∩ (C j ∩ W) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun z h => dis z h.1.2 h.1.1 h.2.1
  have mix {p q : ι} (hp : (C p ∩ W).Nonempty) (ho : ∃ z ∈ W, z ∉ C p) (hq : (C q ∩ W).Nonempty)
      (hdis : (C p ∩ W) ∩ (C q ∩ W) = ∅)
      (h : hw.isSubalg_right.subtypeAlg.IsBinAbsorbing (Subtype.val ⁻¹' C p) ∨
        hw.isSubalg_right.subtypeAlg.IsCentralSubalg (Subtype.val ⁻¹' C p))
      {ω : SetRel α α} (hv : A.IsDividingStep ω W (C q ∩ W)) : False := by
    have hpre : (Subtype.val ⁻¹' (C p ∩ W) : Set W) = Subtype.val ⁻¹' C p :=
      Set.ext fun z => and_iff_left z.property
    have hst : A.IsGlobalStrongStep W (C p ∩ W) := ⟨hw.isSubalg_right, hp,
      ⟨Set.inter_subset_right, fun s => ho.elim fun z hz => hz.2 (s hz.1).1⟩,
      (hc p).isSubalg_right.inter hw.isSubalg_right,
      h.elim (fun h' => .inl (hpre ▸ h')) (fun h' => .inr (.inl (hpre ▸ h')))⟩
    have nd {τ S} (d : A.IsDividingStep τ W S) :=
      not_binAbs_or_central_of_isDividingStep d hw.isSubalg_right
    rcases (disjoint_globalStrongStep_dichotomy ht hw hw hst hv.toGlobalStrongStep
        (hp.imp fun _ h => ⟨h, h.2⟩) (hq.imp fun _ h => ⟨h.2, h⟩) hdis).1 with
      ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨⟨_, hd⟩, _⟩
    · exact (nd hv).1 h'
    · exact (nd hv).2 h'
    · exact h.elim (fun h' => (nd hd).1 (hpre ▸ h')) (fun h' => (nd hd).2 (hpre ▸ h'))
  rcases ci with ⟨a, u⟩ | ⟨a, u⟩ | ⟨a, u⟩ <;> rcases cj with ⟨b, v⟩ | ⟨b, v⟩ | ⟨b, v⟩
  · exact ⟨a.trans b.symm, by simp [a]⟩
  · obtain ⟨z, h, g⟩ := bin_meets_central u ⟨⟨y, hyw⟩, hyj i hij⟩ v ⟨⟨x, hxw⟩, hxi j hij.symm⟩
    exact (dis z z.property h g).elim
  · exact (mix hi' ⟨x, hxw, hxn⟩ hj' emp (.inl u) v).elim
  · obtain ⟨z, h, g⟩ := bin_meets_central v ⟨⟨x, hxw⟩, hxi j hij.symm⟩ u ⟨⟨y, hyw⟩, hyj i hij⟩
    exact (dis z z.property g h).elim
  · exact ⟨a.trans b.symm, by simp [a]⟩
  · exact (mix hi' ⟨x, hxw, hxn⟩ hj' emp (.inr u) v).elim
  · exact (mix hj' ⟨y, hyw, hyn⟩ hi' (Set.inter_comm _ _ ▸ emp) (.inl v) u).elim
  · exact (mix hj' ⟨y, hyw, hyn⟩ hi' (Set.inter_comm _ _ ▸ emp) (.inr v) u).elim
  · obtain ⟨δ, hd, he⟩ := (disjoint_globalStrongStep_dichotomy ht hw hw u.toGlobalStrongStep
      v.toGlobalStrongStep ⟨y, ⟨hyj i hij, hyw⟩, hyw⟩ ⟨x, hxw, hxi j hij.symm, hxw⟩ emp).2 _ _ u v
    refine ⟨?_, fun _ => ⟨δ, hd, he⟩⟩
    rcases a with ⟨e, h⟩ | ⟨e, h⟩ <;> rcases b with ⟨d, g⟩ | ⟨d, g⟩
    · exact e.trans d.symm
    · exact (g.2 (isLinearCong_of_isCongBridge ht h g.1 hd)).elim
    · exact (h.2 (isLinearCong_of_isCongBridge ht g h.1 hd.symm)).elim
    · exact e.trans d.symm

/-- Pulling back a typed global strong step along a surjective homomorphism between finite Taylor
algebras preserves its step kind. -/
theorem pullTyped {sig : AlgSig.{w}} {α : Type u} {β : Type v} [Finite α] [Finite β]
    {A : IdemAlg sig α} {Q : IdemAlg sig β} (ht : A.HasTaylorTerm) (hq : Q.HasTaylorTerm)
    (f : α → β) (hf : ∀ {n} (g : sig.toLanguage.Functions n) (x : Fin n → α),
      f (A.op g x) = Q.op g (f ∘ x)) (sur : Function.Surjective f)
    {B C : Set β} {k : StrongStepKind} {σ : SetRel β β}
    (hs : Q.IsTypedStrongStep k σ B C) :
    A.IsTypedStrongStep k {p | (f p.1, f p.2) ∈ σ} (f ⁻¹' B) (f ⁻¹' C) := by
  obtain ⟨b, ne, ss, c, h⟩ := hs
  have b' := b.preimage f hf
  let g : (f ⁻¹' B) → B := fun x => ⟨f x.val, x.property⟩
  have hg : ∀ {n} (t : sig.toLanguage.Functions n) (x : Fin n → (f ⁻¹' B)),
      g (b'.subtypeAlg.op t x) = b.subtypeAlg.op t (g ∘ x) :=
    fun t x => Subtype.ext (hf t (Subtype.val ∘ x))
  refine ⟨b', ne.preimage sur, Set.ssubset_iff_subset_ne.mpr
    ⟨Set.preimage_mono ss.subset, fun eq => ss.ne (sur.preimage_injective eq)⟩, c.preimage f hf, ?_⟩
  cases k with
  | binAbs => exact h.preimage g hg
  | central => exact h.preimage g hg
  | both =>
    obtain ⟨D, ⟨⟨x, hx⟩, hd⟩, sub, ha, hc⟩ := h
    obtain ⟨a, rfl⟩ := sur x
    exact ⟨g ⁻¹' D, ⟨⟨a, hx⟩, hd⟩, Set.preimage_mono sub, ha.preimage g hg, hc.preimage g hg⟩
  | linear =>
    have d := isDividingStep_preimage_of_surjHom f hf sur h.2
    have br := isCongBridge_of_surjHom f hf sur h.1.1.1 h.1.1.2.1
    exact ⟨isLinearCong_of_isCongBridge hq h.1 d.1.1 br.symm, d⟩
  | pc =>
    have d := isDividingStep_preimage_of_surjHom f hf sur h.2
    have br := isCongBridge_of_surjHom f hf sur h.1.1.1 h.1.1.2.1
    exact ⟨⟨d.1.1, fun hl => h.1.2 (isLinearCong_of_isCongBridge ht hl h.1.1 br)⟩, d⟩

public section

/-- Classification of inclusion-minimal families of typed global strong steps with empty
intersection in a finite Taylor algebra. -/
theorem disjoint_typedStrongStep_classify {sig : AlgSig.{w}} {α : Type u} {ι : Type v} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm)
    {k : ι → StrongStepKind} {σ : ι → SetRel α α} {B C : ι → Set α}
    (hB : ∀ i, IsGlobalStrongSubalg A Set.univ (B i))
    (hBC : ∀ i, IsTypedStrongStep A (k i) (σ i) (B i) (C i))
    (hempty : (⋂ i, C i) = ∅)
    (hmin : ∀ j : ι, (B j ∩ ⋂ (i : ι) (_ : i ≠ j), C i).Nonempty) :
    (∀ i, k i = .binAbs) ∨
    ((∀ i, k i = .linear) ∧ ∀ i j : ι, ∃ δ : SetRel (α × α) (α × α),
      IsCongBridge A A (σ i) (σ j) δ ∧ bridgeDiag δ = (σ i).comp (σ j)) ∨
    (Nat.card ι = 2 ∧ ∀ i, k i = .central) ∨
    (Nat.card ι = 2 ∧ (∀ i, k i = .pc) ∧ ∀ i j : ι, σ i = σ j) := by
  classical
  rcases isEmpty_or_nonempty ι with _ | hi
  · exact .inl isEmptyElim
  obtain ⟨i⟩ := hi
  have hn : ∀ x, (∀ l, x ∈ C l) → False := fun x h =>
    Set.eq_empty_iff_forall_notMem.mp hempty x (Set.mem_iInter.mpr h)
  have hc (l : ι) : A.IsGlobalStrongSubalg Set.univ (C l) :=
    (hB l).trans (.step (isGlobalStrongStep_iff_exists_isTypedStrongStep.mpr ⟨k l, σ l, hBC l⟩)
      (.refl (hBC l).2.1 (hBC l).2.2.2.1))
  have hx : ∀ l, ∃ x ∈ stepFace B C {l}, x ∉ C l := fun l => by
    obtain ⟨x, hb, hc'⟩ := hmin l
    have h := Set.mem_iInter₂.mp hc'
    exact ⟨x, ⟨fun r => if e : r = l then e ▸ hb else (hBC r).2.2.1.subset (h r e), h⟩,
      fun ha => hn x fun r => if e : r = l then e ▸ ha else h r e⟩
  have hk : ∀ l, k l ≠ .both := fun l e => by
    obtain ⟨b, _, _, _, h⟩ := hBC l
    rw [e] at h
    obtain ⟨_, hg, hs, hba, hce⟩ := h
    obtain ⟨u, hu, _⟩ := hx l
    obtain ⟨v, hv, hvu⟩ := nonempty_inter_of_binAbs_central ht (hB l)
      (isGlobalStrongSubalg_stepFace ht hB hc ⟨u, hu⟩) ⟨u, hu.1 l, hu⟩ b hg hba hce
    exact hn v fun r => if d : r = l then d ▸ hs hv else hvu.2 r d
  have pair {a b : ι} (d : a ≠ b) := classifyPair ht hB hBC hc hn hk hx d
  have ke (l : ι) : k l = k i := if e : l = i then e ▸ rfl else (pair e).1
  obtain ⟨j, hij⟩ : ∃ j, i ≠ j := by_contra fun h =>
    let ⟨x, hx'⟩ := (hBC i).2.1
    hn x fun r => (not_exists.mp h r |> not_not.mp) ▸ hx'
  cases e : k i with
  | binAbs => exact .inl fun l => (ke l).trans e
  | both => exact (hk i e).elim
  | central =>
    refine .inr (.inr (.inl ⟨natCard_eq_two_of_central_stepFace (fun l => (hB l).isSubalg_right)
      (fun l => ?_) hn (fun l => (hx l).imp fun _ => And.left) hij, fun l => (ke l).trans e⟩))
    obtain ⟨_, _, _, _, h⟩ := hBC l
    rwa [(ke l).trans e] at h
  | linear =>
    refine .inr (.inl ⟨fun l => (ke l).trans e, fun a b => ?_⟩)
    by_cases d : a = b
    · subst b
      obtain ⟨_, _, _, _, h⟩ := hBC a
      rw [(ke a).trans e] at h
      have hs := h.1.1
      exact ⟨_, isCongBridge_of_surjHom (A := A) id (fun _ _ => rfl) Function.surjective_id
          hs.1 hs.2.1,
        Set.ext fun ⟨x, y⟩ => ⟨fun h => ⟨y, h.1, hs.1.1.refl y⟩,
          fun ⟨_, h₁, h₂⟩ => ⟨hs.1.1.trans h₁ h₂, hs.1.1.trans h₁ h₂⟩⟩⟩
    · exact (pair d).2 (.inl ((ke a).trans e))
  | pc =>
    have hp (l : ι) : A.IsPCCong (σ l) ∧ A.IsDividingStep (σ l) (B l) (C l) := by
      obtain ⟨_, _, _, _, h⟩ := hBC l
      rwa [(ke l).trans e] at h
    have sub (a b : ι) : σ b ⊆ σ a := if d : a = b then d ▸ Set.Subset.rfl else
      let ⟨_, hd, he⟩ := (pair d).2 (.inr ((ke a).trans e))
      rel_subset_of_isPCCong_bridgeDiag (hp a).1 (hp b).1.1 hd he
    have eq (a b : ι) := Set.Subset.antisymm (sub b a) (sub a b)
    exact .inr (.inr (.inr ⟨natCard_eq_two_of_dividing_eq hij (hp i).2 (eq j i ▸ (hp j).2)
      (hx i) (fun l _ _ => (hx l).imp fun _ => And.left), fun l => (ke l).trans e, eq⟩))

/-- Subdirect-product classification of inclusion-minimal families of coordinatewise typed global
strong steps missing a subdirect relation `R`. -/
theorem disjoint_typedStrongStep_subdirectPi_classify {sig : AlgSig.{w}} {ι : Type u} [Finite ι]
    {α : ι → Type v} [∀ i, Finite (α i)]
    (A : ∀ i, IdemAlg sig (α i)) (ht : ∀ i, (A i).HasTaylorTerm)
    {R : Set (∀ i, α i)} (hR : (IdemAlg.pi A).IsSubalg R) (hsd : IsSubdirectPi R)
    {k : ι → StrongStepKind} {σ : ∀ i, SetRel (α i) (α i)} {B C : ∀ i, Set (α i)}
    (hB : ∀ i, IsGlobalStrongSubalg (A i) Set.univ (B i))
    (hBC : ∀ i, IsTypedStrongStep (A i) (k i) (σ i) (B i) (C i))
    (hempty : (R ∩ {p | ∀ i, p i ∈ C i}) = ∅)
    (hmin : ∀ j : ι, (R ∩ {p | p j ∈ B j ∧ ∀ i, i ≠ j → p i ∈ C i}).Nonempty) :
    (∀ i, k i = .binAbs) ∨
    ((∀ i, k i = .linear) ∧ ∀ i j : ι, ∃ δ : SetRel (α i × α i) (α j × α j),
      IsCongBridge (A i) (A j) (σ i) (σ j) δ ∧
      bridgeDiag δ = {q : α i × α j | ∃ p ∈ R, (q.1, p i) ∈ σ i ∧ (p j, q.2) ∈ σ j}) ∨
    (Nat.card ι = 2 ∧ ∀ i, k i = .central) ∨
    (Nat.card ι = 2 ∧ (∀ i, k i = .pc) ∧
      ∀ i j : ι, ∀ p₁ ∈ R, ∀ p₂ ∈ R, (p₁ i, p₂ i) ∈ σ i ↔ (p₁ j, p₂ j) ∈ σ j) := by
  let f (i : ι) (t : R) := t.val i
  have hf : ∀ i {n} (g : sig.toLanguage.Functions n) (x : Fin n → R),
      f i (hR.subtypeAlg.op g x) = (A i).op g (f i ∘ x) := fun _ _ _ _ => rfl
  have sur (i : ι) : Function.Surjective (f i) := fun a => let ⟨t, h, e⟩ := hsd i a; ⟨⟨t, h⟩, e⟩
  have htR := (hasTaylorTerm_pi_of_finite A ht).subtype hR
  have hb (i : ι) := isGlobalStrongSubalg_preimage_of_surjHom (f i) (hf i) (sur i) (hB i)
  have hc (i : ι) := pullTyped htR (ht i) (f i) (hf i) (sur i) (hBC i)
  have he : (⋂ i, f i ⁻¹' C i) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun t h =>
    Set.eq_empty_iff_forall_notMem.mp hempty t.val ⟨t.property, Set.mem_iInter.mp h⟩
  have hm (j : ι) : (f j ⁻¹' B j ∩ ⋂ (i : ι) (_ : i ≠ j), f i ⁻¹' C i).Nonempty :=
    let ⟨t, hr, hb', hc'⟩ := hmin j; ⟨⟨t, hr⟩, hb', Set.mem_iInter₂.mpr hc'⟩
  rcases disjoint_typedStrongStep_classify htR hb hc he hm with ha | ⟨hl, hbr⟩ | hz | ⟨h2, hp, heq⟩
  · exact .inl ha
  · refine .inr (.inl ⟨hl, fun i j => ?_⟩)
    have hir (l : ι) : (A l).IsIrredCong (σ l) := by
      obtain ⟨_, _, _, _, h⟩ := hBC l; rw [hl l] at h; exact h.1.1
    have hq (l : ι) := (hir l).preimage_of_surjHom (f l) (hf l) (sur l)
    have graph (l : ι) := isCongBridge_of_surjHom (f l) (hf l) (sur l) (hir l).1 (hir l).2.1
    obtain ⟨δ, hd, ed⟩ := hbr i j
    obtain ⟨h₁, e₁⟩ := IsCongBridge.comp_of_isIrredCong (hq i) (graph i).symm hd
    obtain ⟨h₂, e₂⟩ := IsCongBridge.comp_of_isIrredCong (hq j) h₁ (graph j)
    refine ⟨_, h₂, ?_⟩
    rw [e₂, e₁, ed]
    ext ⟨x, y⟩
    exact ⟨fun ⟨_, ⟨_, hx, ⟨t, hat, htb⟩⟩, hy⟩ => ⟨t.val, t.property,
        (hir i).1.1.trans ((hir i).1.1.symm hx.1) hat, (hir j).1.1.trans htb hy.1⟩,
      fun ⟨t, hr, hx, hy⟩ =>
        ⟨⟨t, hr⟩, ⟨⟨t, hr⟩, ⟨(hir i).1.1.symm hx, (hir i).1.1.symm hx⟩,
          ⟨⟨t, hr⟩, (hq i).1.1.refl _, (hq j).1.1.refl _⟩⟩, hy, hy⟩⟩
  · exact .inr (.inr (.inl hz))
  · exact .inr (.inr (.inr ⟨h2, hp, fun i j x hx y hy =>
      Set.ext_iff.mp (heq i j) (⟨x, hx⟩, ⟨y, hy⟩)⟩))

/-- A maximal congruence `σ` separating a `P`-multi-dividing reduction `C₁` of `B₁` from an
intersecting global strong subalgebra `B₂` (for `P` linear, PC, or all dividing congruences) is a
nonempty finite intersection of irreducible congruences satisfying `P` whose covers contain
`B₁ ×ˢ B₁`. -/
theorem maximal_separating_cong_eq_sInter {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm)
    {P : SetRel α α → Prop}
    (hP : P = IsLinearCong A ∨ P = IsPCCong A ∨ P = fun _ => True)
    {B₁ C₁ B₂ : Set α}
    (hB₁ : IsGlobalStrongSubalg A Set.univ B₁) (hB₂ : IsGlobalStrongSubalg A Set.univ B₂)
    (hC₁ : IsMultiDividing A P B₁ C₁) (hmeet : (B₁ ∩ B₂).Nonempty)
    {σ : SetRel α α} (hσ : A.IsCong σ)
    (hsep : ∀ c ∈ C₁, ∀ b ∈ B₂, (c, b) ∉ σ)
    (hmax : ∀ θ : SetRel α α, A.IsCong θ → σ ⊆ θ →
      (∀ c ∈ C₁, ∀ b ∈ B₂, (c, b) ∉ θ) → θ = σ) :
    ∃ s : Finset (SetRel α α), s.Nonempty ∧
      (∀ ω ∈ s, IsIrredCong A ω ∧ P ω ∧ B₁ ×ˢ B₁ ⊆ irredCongCover A ω) ∧
      σ = ⋂ ω ∈ s, ω := by
  refine maximal_separating_of_bridgeClosed ht ?_ hB₁ hB₂ hC₁ hmeet hσ hsep hmax
  rcases hP with rfl | rfl | rfl
  · exact fun hθ _ hw _ hd => isLinearCong_of_isCongBridge ht hw hθ hd.symm
  · exact fun hθ hω hw _ hd => ⟨hθ, fun hl => hw.2 (isLinearCong_of_isCongBridge ht hl hω hd)⟩
  · exact fun _ _ _ _ _ => trivial

end

/-! ### Boundary and non-vacuity witnesses -/

/-- On a `Subsingleton` carrier (including `Empty`), no congruence is linear or PC and no typed
global strong step exists. -/
private example {sig : AlgSig.{w}} {α : Type u} [Subsingleton α] (A : IdemAlg sig α)
    (σ : SetRel α α) (k : StrongStepKind) (B C : Set α) :
    ¬ IsLinearCong A σ ∧ ¬ IsPCCong A σ ∧ ¬ IsTypedStrongStep A k σ B C := by
  refine ⟨fun h => h.1.2.1 ?_, fun h => h.1.2.1 ?_, fun ⟨_, ⟨c, hc⟩, hss, _⟩ => hss.ne ?_⟩
  · exact Set.eq_univ_of_forall fun ⟨x, y⟩ => Subsingleton.elim x y ▸ h.1.1.1.refl x
  · exact Set.eq_univ_of_forall fun ⟨x, y⟩ => Subsingleton.elim x y ▸ h.1.1.1.refl x
  · exact Set.Subset.antisymm hss.subset fun b _ => Subsingleton.elim c b ▸ hc

/-- Non-vacuity of `IsLinearCong` on the ternary-sum affine algebra over `ZMod 2`. -/
private example :
    (zmodSumWNUAlg 3 2 (by decide)).IsLinearCong SetRel.id := by
  let A := zmodSumWNUAlg 3 2 (by decide)
  have hpl : (isCong_id A).quotAlg.IsPrimeLinearWNU :=
    ⟨by decide, 2, Nat.prime_two, ((isCong_id A).equivOfEqId rfl).symm,
      fun q => (isCong_id A).equivOfEqId_symm_op rfl (wnuOp 3) q⟩
  exact isLinearCong_of_isPrimeLinearWNU (isCong_id A) hpl

/-- Non-vacuity of `IsTypedStrongStep` on the Boolean conjunction algebra. -/
private example :
    let A : IdemAlg (wnuSig 2) Bool := wnuAlg 2 (fun x => x 0 && x 1) Bool.and_self
    A.IsTypedStrongStep .binAbs Set.univ Set.univ {false} := by
  intro A
  refine ⟨isSubalg_univ A, ⟨false, rfl⟩, Set.ssubset_univ_iff.mpr fun h =>
      Bool.noConfusion (show true = false from Set.eq_univ_iff_forall.mp h true),
    isSubalg_singleton A false, ?_⟩
  have hba : A.IsBinAbsorbing {false} :=
    ⟨wnuTerm 2, isSubalg_singleton A false, isSubalg_univ A, Set.subset_univ _, fun x j _ hx => by
      fin_cases j
      · rw [eval_wnuTerm, wnuAlg_op, show x 1 = false from hx 1 (by decide), Bool.and_false]; rfl
      · rw [eval_wnuTerm, wnuAlg_op, show x 0 = false from hx 0 (by decide), Bool.false_and]; rfl⟩
  exact hba.preimage Subtype.val fun _ _ => rfl

/-- Non-vacuity of `IsPCCong`: on the full positive-arity idempotent algebra on `Bool`, equality
`SetRel.id` has polynomially complete quotient and is therefore of PC type. -/
private example :
    let sig : AlgSig.{0} :=
      { toLanguage :=
          ⟨fun
            | 0 => Empty
            | n + 1 => {g : (Fin (n + 1) → Bool) → Bool // ∀ a, g (fun _ => a) = a},
           fun _ => Empty⟩
        isAlgebraic := fun _ => inferInstance
        noNullary := inferInstance }
    let A : IdemAlg sig Bool :=
      { op := fun {n} g x => match n, g with | _ + 1, g => g.val x
        op_idem := fun {n} g a => match n, g with | _ + 1, g => g.property a }
    A.IsPCCong SetRel.id := by
  intro sig A
  have hid : (SetRel.id : SetRel Bool Bool) ≠ Set.univ := fun h =>
    Bool.false_ne_true (SetRel.mem_id.mp (Set.eq_univ_iff_forall.mp h (false, true)))
  have hpc : A.IsPolynomiallyComplete := fun k f => by
    let g : sig.toLanguage.Functions (k + 2) :=
      ⟨fun v => if v 0 = v 1 then v 0 else f fun i => v i.succ.succ, fun _ => by simp⟩
    exact ⟨.func g (Fin.cons (.var (.inr false))
        (Fin.cons (.var (.inr true)) fun i => .var (.inl i))), fun _ => rfl⟩
  exact isPCCong_of_isPolynomiallyComplete (isCong_id A) hid
    (hpc.of_equiv ((isCong_id A).equivOfEqId rfl) ((isCong_id A).equivOfEqId_op rfl))

/-- Boundary witness for `isPCCong_of_isPolynomiallyComplete`: without `σ ≠ Set.univ`, the
universal congruence on `Unit` has polynomially complete quotient while
`¬ A.IsPCCong Set.univ`. -/
private example {sig : AlgSig.{w}} (A : IdemAlg sig Unit) :
    (isCong_univ A).quotAlg.IsPolynomiallyComplete ∧ ¬ A.IsPCCong Set.univ :=
  ⟨fun _ f => ⟨.var (.inr (Quotient.mk (isCong_univ A).setoid ())), fun x =>
      Quotient.inductionOn (f x) fun _ => Quotient.sound trivial⟩,
    fun h => h.1.2.1 rfl⟩

end Cslib.Logic.Polymorphism.IdemAlg
