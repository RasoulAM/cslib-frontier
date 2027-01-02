/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.Absorption.Binary
public import CslibFrontier.Logics.Polymorphism.Cyclic
public import CslibFrontier.Logics.Polymorphism.Cyclic.Basic
public import CslibFrontier.Logics.Polymorphism.FourTypes.Basic

import CslibFrontier.Foundations.Algebra.AperiodicMonoid
import CslibFrontier.Logics.Polymorphism.Cyclic.Affine
import CslibFrontier.Logics.Polymorphism.FourTypes.Central
import CslibFrontier.Logics.Polymorphism.FourTypes.Simple
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Special WNU Terms, Central Subuniverses, and Zhuk's Four-Type Structure Theorem

This module proves four structure theorems for finite idempotent algebras with weak near-unanimity
(WNU) / Taylor terms, building on the absorption and cyclic-term foundations of
[Barto and Kozik][BartoKozik2012], [Barto, Krokhin, and Willard][BartoKrokhinWillard2017], and
[Bodirsky][Bodirsky2026]:

1. **Special WNU existence** (`exists_specialWNUTerm_of_hasWNUTerm`): every finite idempotent
   algebra admitting a WNU term admits a special WNU term (via iterated star-power `starPow t n`
   at an idempotent power of the dissenter endomap in the finite monoid `α → Function.End α`).
2. **Ternary absorption of central subuniverses** (`exists_ternary_absorbing_of_isCentralSubalg`):
   every central subuniverse of a finite idempotent algebra is `3`-ary absorbing (via `C`-essential
   maximal-arity descent in `FourTypes.Central`).
3. **Left-center centrality** (`isCentralSubalg_leftCenter_of_isBinAbsFree`): every left center of
   a left-total subalgebra relation from a finite Taylor algebra into a binary-absorption-free
   algebra is a central subuniverse (via `centerEdge` acyclicity in `Absorption.Binary` and
   `starPow` of a cyclic term in `FourTypes.Central`).
4. **Zhuk's Four-Type Structure Theorem** (`zhuk_four_types_of_specialWNU`): every finite
   nontrivial (`2 ≤ Nat.card α`) special-WNU algebra `A : IdemAlg (wnuSig m) α` admits either:
   (1) a proper nonempty binary absorbing subalgebra, (2) a proper nonempty central subuniverse,
   (3) a proper congruence with polynomially complete quotient, or (4) a proper congruence with
   prime linear WNU quotient (via reduction to a maximal proper congruence / simple quotient and
   an absorption/affine analysis).

## Main definitions

Definitions are provided by `CslibFrontier.Logics.Polymorphism.Absorption.Binary` and
`CslibFrontier.Logics.Polymorphism.FourTypes.Basic`:

* `Cslib.Logic.Polymorphism.IdemAlg.IsSpecialWNUTerm`,
  `Cslib.Logic.Polymorphism.IdemAlg.HasSpecialWNUTerm`
* `Cslib.Logic.Polymorphism.IdemAlg.wnuSig`, `Cslib.Logic.Polymorphism.IdemAlg.wnuOp`,
  `Cslib.Logic.Polymorphism.IdemAlg.wnuTerm`, `Cslib.Logic.Polymorphism.IdemAlg.wnuAlg`
* `Cslib.Logic.Polymorphism.IdemAlg.IsBinAbsorbing`,
  `Cslib.Logic.Polymorphism.IdemAlg.IsBinAbsFree`
* `Cslib.Logic.Polymorphism.IdemAlg.IsCentralSubalg`,
  `Cslib.Logic.Polymorphism.IdemAlg.IsCentralFree`
* `Cslib.Logic.Polymorphism.IdemAlg.IsPolyOp`,
  `Cslib.Logic.Polymorphism.IdemAlg.IsPolynomiallyComplete`
* `Cslib.Logic.Polymorphism.IdemAlg.IsPrimeLinearWNU`

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.exists_specialWNUTerm_of_hasWNUTerm`: existence of a special
  WNU term in every finite idempotent algebra with a WNU term.
* `Cslib.Logic.Polymorphism.IdemAlg.exists_ternary_absorbing_of_isCentralSubalg`: every central
  subuniverse of a finite idempotent algebra is `3`-ary absorbing.
* `Cslib.Logic.Polymorphism.IdemAlg.isCentralSubalg_leftCenter_of_isBinAbsFree`,
  `Cslib.Logic.Polymorphism.IdemAlg.quotPair_univ_of_center`: every left center of a left-total
  subalgebra relation from a finite Taylor algebra into a binary-absorption-free algebra is a
  central subuniverse, so a left-total binary subalgebra on a subalgebra `B` with a single
  `σ`-class covering all of `B/σ` (when `B/σ` is binary-absorption-free and central-free) covers
  all of `(B/σ)²`.
* `Cslib.Logic.Polymorphism.IdemAlg.subdirect_linked_eq_univ_of_binAbs_centralFree`,
  `Cslib.Logic.Polymorphism.IdemAlg.eq_univ_of_symm_dup_binAbs_centralFree`: universality of linked
  subdirect relations and of duplication-closed power subalgebras projecting onto coordinates
  `(0, 1)` over finite binary-absorption-free, central-free Taylor algebras.
* `Cslib.Logic.Polymorphism.IdemAlg.exists_rightCenter_of_linked`,
  `Cslib.Logic.Polymorphism.IdemAlg.isBinAbs_central_rightCenter_of_linked`: existence, binary
  absorption, and centrality of right centers of linked binary subalgebras from finite nonempty
  binary-absorption-free, central-free Taylor algebras.
* `Cslib.Logic.Polymorphism.IdemAlg.zhuk_four_types_of_specialWNU`: four-type structure theorem
  for finite nontrivial special-WNU algebras.
* `Cslib.Logic.Polymorphism.IdemAlg.bin_meets_central`,
  `Cslib.Logic.Polymorphism.IdemAlg.inter_nonempty_of_binAbs_central`: nonempty intersection of
  binary absorbing and central subuniverses (and of cross-intersecting binary absorbing and central
  subsets of two subalgebras).
* `Cslib.Logic.Polymorphism.IdemAlg.central_inter`,
  `Cslib.Logic.Polymorphism.IdemAlg.common_ternary`,
  `Cslib.Logic.Polymorphism.IdemAlg.central_image`,
  `Cslib.Logic.Polymorphism.IdemAlg.isCentralSubalg_image_of_surjHom`,
  `Cslib.Logic.Polymorphism.IdemAlg.step_central_pair`: intersection, common ternary absorption,
  forward relational and surjective-homomorphism images, and pair-intersection stepping for central
  subuniverses.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
* [M. Bodirsky, *Graph Homomorphisms and Universal Algebra*][Bodirsky2026]
-/

namespace Cslib.Logic.Polymorphism.IdemAlg

open FirstOrder.Language

universe u

public section

/-! ### Special WNU existence, ternary absorption, and left-center centrality -/

/-- Every finite idempotent algebra admitting a WNU term admits a special WNU term. -/
theorem exists_specialWNUTerm_of_hasWNUTerm {sig : AlgSig} {α : Type*} [Finite α]
    (A : IdemAlg sig α) (hw : A.HasWNUTerm) :
    A.HasSpecialWNUTerm := by
  obtain ⟨k, t, ht⟩ := hw
  let d : α → Function.End α := fun x z =>
    A.eval t (Function.update (fun _ => x) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two ht.1⟩ z)
  have : Finite (α → Function.End α) := inferInstanceAs (Finite (α → α → α))
  obtain ⟨n, hn, hidem⟩ := Cslib.exists_idempotent_pow d
  have hpow : ∀ m (x y : α), (d ^ m) x y = (d x)^[m] y := fun m x y => by
    induction m generalizing y with
    | zero => rfl
    | succ m ih => rw [pow_succ, Function.iterate_succ_apply]; exact ih (d x y)
  have heval : ∀ (x y : α) (i : Fin (starPowArity k n)),
      A.eval (starPow t n) (Function.update (fun _ => x) i y) = (d x)^[n] y :=
    eval_starPow_update_of_isWNUTerm ht n
  refine ⟨starPowArity k n, starPow t n, ⟨two_le_starPowArity ht.1 hn, fun x y i j => ?_⟩,
    fun x y i => ?_⟩
  · rw [heval, heval]
  · rw [heval, heval, ← hpow, ← hpow]
    exact congrFun (congrFun hidem x) y

/-- Every central subuniverse of a finite idempotent algebra is `3`-ary absorbing. -/
theorem exists_ternary_absorbing_of_isCentralSubalg {sig : AlgSig} {α : Type*} [Finite α]
    (A : IdemAlg sig α) {C : Set α} (hC : A.IsCentralSubalg C) :
    ∃ t : sig.toLanguage.Term (Fin 3), A.IsAbsorbingInBy t C Set.univ := by
  obtain ⟨_, _, ht⟩ := hC.1
  exact exists_absorbing_of_no_isCEssential ht.1
    (not_isCEssential_of_isCentralSubalg hC le_rfl)

/-- Every left center of a left-total subalgebra relation from a finite Taylor algebra into a
binary-absorption-free algebra is a central subuniverse. -/
theorem isCentralSubalg_leftCenter_of_isBinAbsFree {sig : AlgSig}
    {α : Type*} {β : Type*} [Finite α]
    {A : IdemAlg sig α} {B : IdemAlg sig β}
    (htA : A.HasTaylorTerm) (hB : B.IsBinAbsFree)
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R)
    (hR1 : ∀ a : α, ∃ b : β, (a, b) ∈ R) :
    A.IsCentralSubalg {a : α | ∀ b : β, (a, b) ∈ R} := by
  have : Fintype α := Fintype.ofFinite α
  let C : Set α := {a : α | ∀ b : β, (a, b) ∈ R}
  have hC : A.IsSubalg C := fun _ f x hx b => by
    have h := hR.op_mem f (fun i => (x i, b)) fun i => hx i b
    change (A.op f x, B.op f (fun _ => b)) ∈ R at h
    rwa [B.op_idem] at h
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (Nat.card α + 1)
  obtain ⟨t, hc⟩ := exists_cyclicTerm_of_hasTaylorTerm A htA hp hge
  refine ⟨⟨starPowArity p (Fintype.card α), starPow t (Fintype.card α), hC, isSubalg_univ A,
    Set.subset_univ _, fun x j _ hx => ?_⟩, fun a ha hdiag => ?_⟩
  · exact (starPow_cyclic_mem_or_centerEdge_path hC hc (Fintype.card α) x j hx).resolve_right
      fun ⟨path, _, _, hstep⟩ => not_centerEdge_long_path hB hR hR1 path hstep
  · have hmem : (a, a) ∈ (A.prod A).Subgen (centerGen C a) :=
      subgen_subset (isSubalg_subgen (A.prod A) (centerGen C a))
        (by
          rintro _ (h | h)
          · exact mem_subgen (Or.inr h)
          · exact mem_subgen (Or.inl (Or.inr h)))
        hdiag
    exact not_centerEdge_long_path hB hR hR1 (fun _ => a) fun _ => ⟨ha, ha, hmem⟩

/-- If a binary subalgebra `T` on a finite Taylor algebra `A` is left-total on a subalgebra `B`
(where `B/σ` is binary-absorption-free and central-free) and a single `σ`-class of `B` is related
modulo `σ` to every `σ`-class of `B`, then `T` covers all of `(B/σ)²`. -/
theorem quotPair_univ_of_center {sig : AlgSig} {α : Type*} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) {B : Set α} (hB : A.IsSubalg B)
    {σ T : SetRel α α} (hσ : A.IsCong σ) (hT : (A.prod A).IsSubalg T)
    (htot : ∀ a ∈ B, ∃ x ∈ B, (a, x) ∈ T)
    (hBAF : (hσ.restrict hB).quotAlg.IsBinAbsFree)
    (hCF : (hσ.restrict hB).quotAlg.IsCentralFree)
    {c : α} (hc : c ∈ B)
    (hcov : ∀ b ∈ B, ∃ x₁ ∈ B, ∃ x₂ ∈ B, (c, x₁) ∈ σ ∧ (b, x₂) ∈ σ ∧ (x₁, x₂) ∈ T) :
    ∀ a₁ ∈ B, ∀ a₂ ∈ B, ∃ x₁ ∈ B, ∃ x₂ ∈ B, (a₁, x₁) ∈ σ ∧ (a₂, x₂) ∈ σ ∧ (x₁, x₂) ∈ T := by
  let hσB := hσ.restrict hB
  let q : B → Quotient hσB.setoid := Quotient.mk hσB.setoid
  let E : SetRel (Quotient hσB.setoid) (Quotient hσB.setoid) :=
    {p | ∃ x₁ x₂ : B, q x₁ = p.1 ∧ q x₂ = p.2 ∧ (x₁.val, x₂.val) ∈ T}
  have hE1 : ∀ u, ∃ v, (u, v) ∈ E := Quotient.ind fun a =>
    let ⟨x, hx, hax⟩ := htot a.val a.property
    ⟨q ⟨x, hx⟩, a, ⟨x, hx⟩, rfl, rfl, hax⟩
  have hLCne : {u : Quotient hσB.setoid | ∀ v, (u, v) ∈ E}.Nonempty :=
    ⟨q ⟨c, hc⟩, Quotient.ind fun b =>
      let ⟨x₁, hx₁, x₂, hx₂, h1, h2, h12⟩ := hcov b.val b.property
      ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, Quotient.sound (hσ.1.symm h1), Quotient.sound (hσ.1.symm h2), h12⟩⟩
  have hLCeq := by_contra fun hneU => hCF _ hLCne hneU
    (isCentralSubalg_leftCenter_of_isBinAbsFree (hasTaylorTerm_quotient (ht.subtype hB) hσB) hBAF
      (isSubalg_quotPair hB hσB hT) hE1)
  intro a₁ ha₁ a₂ ha₂
  obtain ⟨x₁, x₂, hq₁, hq₂, hx₁₂⟩ :=
    Set.eq_univ_iff_forall.mp hLCeq (q ⟨a₁, ha₁⟩) (q ⟨a₂, ha₂⟩)
  exact ⟨x₁.val, x₁.property, x₂.val, x₂.property,
    hσ.1.symm (Quotient.exact (s := hσB.setoid) hq₁),
    hσ.1.symm (Quotient.exact (s := hσB.setoid) hq₂), hx₁₂⟩

/-- Every linked subdirect subalgebra relation between finite central-free Taylor algebras with
binary-absorption-free left factor equals `Set.univ`. -/
theorem subdirect_linked_eq_univ_of_binAbs_centralFree {sig : AlgSig}
    {α β : Type*} [Finite α] [Finite β]
    {A : IdemAlg sig α} {B : IdemAlg sig β}
    (htA : A.HasTaylorTerm) (htB : B.HasTaylorTerm)
    (hA : A.IsBinAbsFree)
    (hCA : A.IsCentralFree) (hCB : B.IsCentralFree)
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R)
    (hsub : IsSubdirect R) (hlink : IsLinked R) :
    R = Set.univ :=
  subdirect_linked_eq_univ_of_leftCenter
    (fun hQ hQ1 hne => by_contra fun hneU =>
      hCA _ hne hneU (isCentralSubalg_leftCenter_of_isBinAbsFree htA hA hQ hQ1))
    (fun hQ hQ1 hne => by_contra fun hneU =>
      hCB _ hne hneU (isCentralSubalg_leftCenter_of_isBinAbsFree htB hA hQ hQ1))
    hR hsub hlink

/-- A subalgebra of `A^n` (`2 ≤ n`) on a finite binary-absorption-free and central-free Taylor
algebra `A` that is full on coordinates `(0, 1)` and closed under duplicating coordinate `0`
(dropping the last) equals `Set.univ`. -/
theorem eq_univ_of_symm_dup_binAbs_centralFree {sig : AlgSig} {α : Type*} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) (hBAF : A.IsBinAbsFree) (hCF : A.IsCentralFree)
    {n : ℕ} (hn : 2 ≤ n) {R : Set (Fin n → α)} (hR : (A.pow n).IsSubalg R)
    (hdup : ∀ x ∈ R, (fun i : Fin n => if i.val = 0 then x ⟨0, by omega⟩
      else x ⟨i.val - 1, by omega⟩) ∈ R)
    (hproj : ∀ a b : α, ∃ x ∈ R, x ⟨0, by omega⟩ = a ∧ x ⟨1, by omega⟩ = b) :
    R = Set.univ := by
  have hfull : ∀ k : ℕ, 2 ≤ k → ∀ _ : k ≤ n,
      ∀ c : Fin k → α, ∃ x ∈ R, ∀ j : Fin k, x ⟨j.val, by omega⟩ = c j := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _ c
      obtain ⟨x, hxR, h0, h1⟩ := hproj (c 0) (c 1)
      exact ⟨x, hxR, Fin.cases h0 (Fin.cases h1 fun j => j.elim0)⟩
    | succ k hk ih =>
      intro hkn
      let S : Set (α × (Fin k → α)) :=
        {p | ∃ x ∈ R, (∀ j : Fin k, x ⟨j.val, by omega⟩ = p.2 j) ∧ x ⟨k, by omega⟩ = p.1}
      have hS : (A.prod (A.pow k)).IsSubalg S := fun _ f p hp => by
        choose x hxR hxc hxb using hp
        exact ⟨(A.pow n).op f x, hR.op_mem f x hxR,
          fun j => congrArg (A.op f) (funext fun i => hxc i j),
          congrArg (A.op f) (funext hxb)⟩
      have hconst (a b : α) : (b, fun _ : Fin k => a) ∈ S := by
        obtain ⟨x, hxR, hx⟩ := ih (Nat.le_of_succ_le hkn) fun j => if j.val + 1 = k then b else a
        refine ⟨_, hdup x hxR, fun j => ?_, ?_⟩
        · dsimp only
          split
          · exact (hx ⟨0, by omega⟩).trans (ite_eq_right (by dsimp only; omega))
          · exact (hx ⟨j.val - 1, by omega⟩).trans (ite_eq_right (by dsimp only; omega))
        · dsimp only
          rw [ite_eq_right (by omega)]
          exact (hx ⟨k - 1, by omega⟩).trans (ite_eq_left (by dsimp only; omega))
      have hsub : IsSubdirect S :=
        ⟨fun b => ⟨fun _ => b, hconst b b⟩, fun c => by
          obtain ⟨x, hxR, hx⟩ := ih (Nat.le_of_succ_le hkn) c
          exact ⟨x ⟨k, by omega⟩, x, hxR, hx, rfl⟩⟩
      have hlink : IsLinked S := ⟨1, Nat.one_pos, Set.eq_univ_of_forall fun ⟨b₁, b₂⟩ =>
        ⟨b₁, rfl, fun _ => b₁, hconst b₁ b₁, hconst b₁ b₂⟩⟩
      have hSU := subdirect_linked_eq_univ_of_binAbs_centralFree
        ht (ht.pow k) hBAF hCF (hCF.pow k) hS hsub hlink
      intro c
      obtain ⟨x, hxR, hxc, hxk⟩ := Set.eq_univ_iff_forall.mp hSU
        (c ⟨k, by omega⟩, fun j => c ⟨j.val, by omega⟩)
      exact ⟨x, hxR, Fin.lastCases hxk hxc⟩
  refine Set.eq_univ_of_forall fun c => ?_
  obtain ⟨x, hxR, hx⟩ := hfull n hn le_rfl c
  exact (funext hx : x = c) ▸ hxR

/-- A left-total linked binary subalgebra from a finite nonempty binary-absorption-free and
central-free Taylor algebra `A` into `B` admits a universal right neighbor `c : β`. -/
theorem exists_rightCenter_of_linked {sig : AlgSig} {α β : Type*}
    [Finite α] [Nonempty α] {A : IdemAlg sig α} {B : IdemAlg sig β}
    (htA : A.HasTaylorTerm) (hAbaf : A.IsBinAbsFree) (hAcf : A.IsCentralFree)
    {R : SetRel α β} (hR : (A.prod B).IsSubalg R)
    (hR1 : ∀ a : α, ∃ b : β, (a, b) ∈ R) (hlink : linkedRel R = Set.univ) :
    ∃ c : β, ∀ a : α, (a, c) ∈ R := by
  have hR2 : R.comp R.inv = Set.univ := by
    have hrefl : ∀ a : α, (a, a) ∈ R.comp R.inv := fun a =>
      let ⟨b, hb⟩ := hR1 a
      ⟨b, hb, hb⟩
    have hRR_link : IsLinked (R.comp R.inv) := by
      obtain ⟨d, hd, hpow⟩ := isLinked_of_linkedRel_eq_univ hR1 hlink
      refine ⟨d, hd, Set.eq_univ_of_subset ?_ hpow⟩
      clear hd hpow
      induction d with
      | zero => exact Set.Subset.rfl
      | succ k ih =>
        rintro ⟨a, c⟩ ⟨b, hab, hbc⟩
        exact ⟨b, ih hab, c, hbc, hrefl c⟩
    exact subdirect_linked_eq_univ_of_binAbs_centralFree htA htA hAbaf hAcf hAcf
      (isSubalg_comp hR (isSubalg_inv hR))
      ⟨fun a => ⟨a, hrefl a⟩, fun a => ⟨a, hrefl a⟩⟩ hRR_link
  have hfor_all : ∀ d : ℕ, ∀ s : Fin (2 + d) → α, ∃ b : β, ∀ i, (s i, b) ∈ R := fun d => by
    induction d with
    | zero =>
      intro s
      obtain ⟨b, hb0, hb1⟩ : (s 0, s 1) ∈ R.comp R.inv := by
        rw [hR2]
        trivial
      exact ⟨b, fun
        | ⟨0, _⟩ => hb0
        | ⟨1, _⟩ => hb1⟩
    | succ d ih =>
      intro s
      refine exists_common_neighbor_succ_of_center (Nat.le_add_right 2 d) ih s ?_
      intro E hrefl hne
      have hEsub : (A.prod A).IsSubalg E := fun _ f x hx => by
        choose b hbs hb1 hb2 using hx
        refine ⟨B.op f b, fun i => ?_,
          hR.op_mem f (fun j => ((x j).1, b j)) hb1,
          hR.op_mem f (fun j => ((x j).2, b j)) hb2⟩
        have hm := hR.op_mem f (fun j => (s ⟨i.val, by omega⟩, b j)) fun j => hbs j i
        simpa only [prod_op, Function.comp_def, A.op_idem] using hm
      exact by_contra fun hneU => hAcf _ hne hneU
        (isCentralSubalg_leftCenter_of_isBinAbsFree htA hAbaf hEsub fun a => ⟨a, hrefl a⟩)
  have : Fintype α := Fintype.ofFinite α
  by_cases hc : Fintype.card α ≤ 1
  · obtain ⟨a₀⟩ := ‹Nonempty α›
    obtain ⟨b₀, hb₀⟩ := hR1 a₀
    have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp hc
    exact ⟨b₀, fun a => Subsingleton.elim a a₀ ▸ hb₀⟩
  · let e : Fin (2 + (Fintype.card α - 2)) ≃ α :=
      (finCongr (by omega)).trans (Fintype.equivFin α).symm
    obtain ⟨b₀, hb₀⟩ := hfor_all (Fintype.card α - 2) e
    exact ⟨b₀, fun a => e.apply_symm_apply a ▸ hb₀ (e.symm a)⟩

end

/-- The idempotent algebra on nonempty subalgebras of `A`, where each basic operation applies
`A.op f` pointwise and closes under `A.Subgen`. -/
private def nonemptySubalgAlg {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) :
    IdemAlg sig {S : Set α // S.Nonempty ∧ A.IsSubalg S} where
  op f X :=
    ⟨A.Subgen {a : α | ∃ x : Fin _ → α, (∀ i, x i ∈ (X i).val) ∧ A.op f x = a},
      let x : Fin _ → α := fun i => (X i).property.1.choose
      ⟨A.op f x, mem_subgen ⟨x, fun i => (X i).property.1.choose_spec, rfl⟩⟩,
      isSubalg_subgen A _⟩
  op_idem f S := Subtype.ext <| Set.Subset.antisymm
    (subgen_subset S.property.2 fun _ ⟨x, hx, hfx⟩ => hfx ▸ S.property.2.op_mem f x hx)
    fun a ha => mem_subgen ⟨fun _ => a, fun _ => ha, A.op_idem f a⟩

/-- Every subalgebra `E` of `(nonemptySubalgAlg A).pow k` whose `k` projections each cover a
finite binary-absorption-free algebra `A` contains a binary-absorption-free subalgebra `F ⊆ E`
still covering `A` in every coordinate. -/
private theorem exists_baf_nonemptySubalgPow_cover {sig : AlgSig} {α : Type*} [Finite α]
    {A : IdemAlg sig α} (hAbaf : A.IsBinAbsFree) {k : ℕ}
    (E : Set (Fin k → {S : Set α // S.Nonempty ∧ A.IsSubalg S}))
    (hE : ((nonemptySubalgAlg A).pow k).IsSubalg E)
    (hcov : ∀ i : Fin k, ∀ a : α, ∃ p ∈ E, a ∈ (p i).val) :
    ∃ (F : Set (Fin k → {S : Set α // S.Nonempty ∧ A.IsSubalg S}))
      (hF : ((nonemptySubalgAlg A).pow k).IsSubalg F),
      F ⊆ E ∧ hF.subtypeAlg.IsBinAbsFree ∧
      ∀ i : Fin k, ∀ a : α, ∃ p ∈ F, a ∈ (p i).val := by
  induction hn : E.ncard using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    by_cases hEbaf : hE.subtypeAlg.IsBinAbsFree
    · exact ⟨E, hE, Set.Subset.rfl, hEbaf, hcov⟩
    · simp only [IsBinAbsFree, not_forall, Classical.not_not] at hEbaf
      obtain ⟨G, hGne, hGneU, s, hs⟩ := hEbaf
      have hE'sub : ((nonemptySubalgAlg A).pow k).IsSubalg (Subtype.val '' G) :=
        hs.1.image Subtype.val fun _ _ => rfl
      have hlt : (Subtype.val '' G).ncard < n := by
        rw [← hn]
        refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
          ⟨Subtype.coe_image_subset E G, fun heq => hGneU <| Set.eq_univ_of_forall fun p => ?_⟩)
          (Set.toFinite E)
        obtain ⟨q, hqG, hqp⟩ : p.val ∈ Subtype.val '' G := heq.symm ▸ p.property
        exact Subtype.ext hqp ▸ hqG
      have hcov' : ∀ i : Fin k, ∀ a : α, ∃ p ∈ Subtype.val '' G, a ∈ (p i).val := fun i => by
        let T : SetRel E α := {r | r.2 ∈ (r.1.val i).val}
        have hT : (hE.subtypeAlg.prod A).IsSubalg T := fun _ f x hx =>
          mem_subgen ⟨fun j => (x j).2, hx, rfl⟩
        have hT2 : ∀ a : α, ∃ p : E, (p, a) ∈ T := fun a =>
          let ⟨p, hpE, hap⟩ := hcov i a; ⟨⟨p, hpE⟩, hap⟩
        have hUne : {a : α | ∃ p ∈ G, (p, a) ∈ T}.Nonempty :=
          let ⟨p, hpG⟩ := hGne; let ⟨a, ha⟩ := (p.val i).property.1; ⟨a, p, hpG, ha⟩
        have hUeq : {a : α | ∃ p ∈ G, (p, a) ∈ T} = Set.univ := by_contra fun hneU =>
          hAbaf _ hUne hneU ⟨s, hs.image_right hT hT2⟩
        intro a
        obtain ⟨p, hpG, hap⟩ : a ∈ {a : α | ∃ p ∈ G, (p, a) ∈ T} := hUeq.symm ▸ trivial
        exact ⟨p.val, ⟨p, hpG, rfl⟩, hap⟩
      obtain ⟨F, hF, hFE', hFbaf, hFcov⟩ := ih _ hlt _ hE'sub hcov' rfl
      exact ⟨F, hF, hFE'.trans (Subtype.coe_image_subset E G), hFbaf, hFcov⟩

/-- The right center of a right-total binary subalgebra from a finite nonempty
binary-absorption-free and central-free Taylor algebra `A` into any idempotent algebra `B` is
binary absorbing in `B`. -/
private theorem isBinAbsorbing_rightCenter_of_rightTotal {sig : AlgSig} {α β : Type*}
    [Finite α] [Nonempty α] {A : IdemAlg sig α} {B : IdemAlg sig β}
    (htA : A.HasTaylorTerm) (hAbaf : A.IsBinAbsFree) (hAcf : A.IsCentralFree)
    {R : SetRel α β} (hR : (A.prod B).IsSubalg R)
    (hR2 : ∀ b : β, ∃ a : α, (a, b) ∈ R) :
    B.IsBinAbsorbing {c : β | ∀ a : α, (a, c) ∈ R} := by
  let P := nonemptySubalgAlg A
  let topP : {S : Set α // S.Nonempty ∧ A.IsSubalg S} :=
    ⟨Set.univ, Set.univ_nonempty, isSubalg_univ A⟩
  obtain ⟨t, htP⟩ : P.IsBinAbsorbing {topP} :=
    exists_absorbing_of_no_isCEssential (isSubalg_singleton P topP) fun Q₀ hQ₀ => by
      obtain ⟨x, hxQ₀, hx1⟩ := hQ₀.2.2 0
      obtain ⟨y, hyQ₀, hy0⟩ := hQ₀.2.2 1
      have hx1' : x 1 = topP := hx1 1 (by decide)
      have hy0' : y 0 = topP := hy0 0 (by decide)
      obtain ⟨a₀, ha₀⟩ := (x 0).property.1
      obtain ⟨b₀, hb₀⟩ := (y 1).property.1
      let c : Fin 2 → α := ![a₀, b₀]
      let Q : Set (Fin 2 → {S : Set α // S.Nonempty ∧ A.IsSubalg S}) := (P.pow 2).Subgen {x, y}
      have hQsub₀ : Q ⊆ Q₀ := subgen_subset hQ₀.1 (Set.pair_subset hxQ₀ hyQ₀)
      have hQmem : ∀ p ∈ Q, ∀ i : Fin 2, c i ∈ (p i).val :=
        subgen_subset (A := P.pow 2) (S := {p | ∀ i : Fin 2, c i ∈ (p i).val})
          (fun _ f z hz i => mem_subgen ⟨fun _ => c i, fun j => hz j i, A.op_idem f (c i)⟩)
          (Set.pair_subset
            (fun i => by fin_cases i <;> [exact ha₀; exact hx1' ▸ trivial])
            (fun i => by fin_cases i <;> [exact hy0' ▸ trivial; exact hb₀]))
      have hQcov : ∀ i : Fin 2, ∀ a : α, ∃ p ∈ Q, a ∈ (p i).val := fun i a => by
        fin_cases i
        · exact ⟨y, mem_subgen (Set.mem_insert_of_mem x rfl), hy0' ▸ trivial⟩
        · exact ⟨x, mem_subgen (Set.mem_insert_self x {y}), hx1' ▸ trivial⟩
      obtain ⟨F, hF, hFQ, hFbaf, hFcov⟩ :=
        exists_baf_nonemptySubalgPow_cover hAbaf Q (isSubalg_subgen _ _) hQcov
      have hall : ∀ i : Fin 2, ∀ p : F, p.val i = topP := fun i => by
        let Ri : SetRel α F := {r | r.1 ∈ (r.2.val i).val}
        have hRi : (A.prod hF.subtypeAlg).IsSubalg Ri := fun _ f z hz =>
          mem_subgen ⟨fun j => (z j).1, hz, rfl⟩
        have hRi1 : ∀ a : α, ∃ p : F, (a, p) ∈ Ri := fun a =>
          let ⟨p, hpF, hap⟩ := hFcov i a; ⟨⟨p, hpF⟩, hap⟩
        have hLCne : {a : α | ∀ p : F, (a, p) ∈ Ri}.Nonempty :=
          ⟨c i, fun p => hQmem p.val (hFQ p.property) i⟩
        have hLCeq : {a : α | ∀ p : F, (a, p) ∈ Ri} = Set.univ := by_contra fun hneU =>
          hAcf _ hLCne hneU (isCentralSubalg_leftCenter_of_isBinAbsFree htA hFbaf hRi hRi1)
        exact fun p => Subtype.ext <| Set.eq_univ_of_forall fun a =>
          (Set.eq_univ_iff_forall.mp hLCeq a) p
      obtain ⟨p, hpF, _⟩ := hFcov 0 a₀
      obtain ⟨i, hi⟩ := hQ₀.2.1 p (hQsub₀ (hFQ hpF))
      exact hi (hall i ⟨p, hpF⟩)
  let SR : SetRel {S : Set α // S.Nonempty ∧ A.IsSubalg S} β := {q | ∀ a ∈ q.1.val, (a, q.2) ∈ R}
  have hfib : ∀ b : β, A.IsSubalg {a : α | (a, b) ∈ R} := fun b _ f x hx => by
    have h := hR.op_mem f (fun i => (x i, b)) hx
    simpa only [Set.mem_ofPred_eq, prod_op, Function.comp_def, B.op_idem] using h
  have hSR : (P.prod B).IsSubalg SR := fun _ f q hq =>
    subgen_subset (hfib _) fun _ ⟨x, hx, hfx⟩ =>
      hfx ▸ hR.op_mem f (fun i => (x i, (q i).2)) fun i => hq i (x i) (hx i)
  have hSR2 : ∀ b : β, ∃ S, (S, b) ∈ SR := fun b =>
    ⟨⟨{a | (a, b) ∈ R}, hR2 b, hfib b⟩, fun _ h => h⟩
  have heq : {c : β | ∃ S ∈ ({topP} : Set _), (S, c) ∈ SR} = {c : β | ∀ a : α, (a, c) ∈ R} :=
    Set.ext fun c => ⟨fun ⟨S, hS, hSc⟩ a => hSc a (hS ▸ trivial),
      fun hc => ⟨topP, rfl, fun a _ => hc a⟩⟩
  exact ⟨t, heq ▸ htP.image_right hSR hSR2⟩

/-- The right center of a subdirect linked binary subalgebra from a finite nonempty
binary-absorption-free and central-free Taylor algebra `A` into an idempotent algebra `B` is
nonempty and simultaneously binary absorbing and central in `B`. -/
public theorem isBinAbs_central_rightCenter_of_linked {sig : AlgSig} {α β : Type*}
    [Finite α] [Nonempty α] {A : IdemAlg sig α} {B : IdemAlg sig β}
    (htA : A.HasTaylorTerm) (hAbaf : A.IsBinAbsFree) (hAcf : A.IsCentralFree)
    {R : SetRel α β} (hR : (A.prod B).IsSubalg R)
    (hsd : IsSubdirect R) (hlink : linkedRel R = Set.univ) :
    let C : Set β := {c : β | ∀ a : α, (a, c) ∈ R}
    C.Nonempty ∧ B.IsBinAbsorbing C ∧ B.IsCentralSubalg C := by
  obtain ⟨t, ht⟩ := isBinAbsorbing_rightCenter_of_rightTotal htA hAbaf hAcf hR hsd.2
  refine ⟨exists_rightCenter_of_linked htA hAbaf hAcf hR hsd.1 hlink, ⟨t, ht⟩,
    ⟨2, t, ht⟩, fun b hbC hbb => ?_⟩
  have hmem : (b, b) ∈ (B.prod B).Subgen (centerGen {c : β | ∀ a : α, (c, a) ∈ R.inv} b) :=
    subgen_subset (isSubalg_subgen _ _)
      (by rintro _ (h | h) <;> [exact mem_subgen (Or.inr h); exact mem_subgen (Or.inl (Or.inr h))])
      hbb
  exact not_centerEdge_cycle hAbaf (isSubalg_inv hR) Nat.one_pos (fun _ => b) (hsd.2 b)
    fun _ => ⟨hbC, hbC, hmem⟩

/-! ### Internal simple non-PC branch helpers -/

/-- For a homomorphism `g : A.pow r → A` on a finite Taylor algebra that is both
binary-absorption-free and central-free, the locus where `g` ignores coordinate `j` is either `∅`
or `Set.univ`. -/
theorem coordInsensitive_eq_empty_or_univ_centralFree {sig : AlgSig}
    {α : Type u} [Finite α] {A : IdemAlg sig α} (ht : A.HasTaylorTerm)
    (hBAF : A.IsBinAbsFree) (hCF : A.IsCentralFree)
    {r : ℕ} (g : (Fin r → α) → α) (hg : A.IsPowHom g) (j : Fin r) :
    {y : Fin r → α | ∀ u v : α, g (Function.update y j u) = g (Function.update y j v)} = ∅ ∨
    {y : Fin r → α | ∀ u v : α, g (Function.update y j u) = g (Function.update y j v)} =
      Set.univ :=
  coordInsensitive_eq_empty_or_univ_of_leftCenter g hg j fun hR hR1 hne =>
    by_contra fun hneU => hCF.pow r _ hne hneU
      (isCentralSubalg_leftCenter_of_isBinAbsFree (ht.pow r) (hBAF.prod hBAF) hR hR1)

/-- On a finite simple Taylor algebra that is binary-absorption-free and central-free, any minimal
essential reflexive subalgebra `R ⊆ Fin k → α` has `3 ≤ k` and induces a power homomorphism
`g : A.pow (k - 1) → A` with two distinct everywhere-sensitive coordinates. -/
theorem exists_multiEssentialHom_of_minEssentialRefl {sig : AlgSig} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) (hsimp : A.IsSimple)
    (hBAF : A.IsBinAbsFree) (hCF : A.IsCentralFree)
    {k : ℕ} {R : Set (Fin k → α)} (hR : IsMinEssentialRefl A k R) :
    ∃ (r : ℕ) (g : (Fin r → α) → α) (j₁ j₂ : Fin r),
      A.IsPowHom g ∧ j₁ ≠ j₂ ∧
      (∀ y : Fin r → α, ∃ u v : α, g (Function.update y j₁ u) ≠ g (Function.update y j₁ v)) ∧
      (∀ y : Fin r → α, ∃ u v : α, g (Function.update y j₂ u) ≠ g (Function.update y j₂ v)) := by
  obtain ⟨hk2, hRsub, hRrefl, hRneU, hRproj, hRsep⟩ := hR
  cases k with
  | zero => omega
  | succ r =>
    obtain ⟨w, hwR, hw⟩ :=
      hRsep ⟨0, by omega⟩ ⟨1, by omega⟩ fun h => Nat.zero_ne_one (congrArg Fin.val h)
    have : Nontrivial α := ⟨w ⟨0, by omega⟩, w ⟨1, by omega⟩, hw⟩
    let S : SetRel α (Fin r → α) := {q | Fin.cons q.1 q.2 ∈ R}
    have hconst (a : α) : (a, fun _ : Fin r => a) ∈ S :=
      show Fin.cons a (fun _ : Fin r => a) ∈ R from
        (funext (Fin.cases rfl fun _ => rfl) : (fun _ => a) = Fin.cons a (fun _ : Fin r => a)) ▸
          hRrefl a
    have hS : (A.prod (A.pow r)).IsSubalg S := fun _ f q hq =>
      show Fin.cons ((A.prod (A.pow r)).op f q).1 ((A.prod (A.pow r)).op f q).2 ∈ R from
        (funext (Fin.cases rfl fun _ => rfl) :
          ((A.pow (r + 1)).op f fun j => Fin.cons (q j).1 (q j).2) =
            Fin.cons ((A.prod (A.pow r)).op f q).1 ((A.prod (A.pow r)).op f q).2) ▸
          hRsub.op_mem f _ hq
    have hSsub : IsSubdirect S :=
      ⟨fun a => ⟨fun _ => a, hconst a⟩, fun y => by
        obtain ⟨x, hxR, hx⟩ := hRproj 0 (Fin.cons (y ⟨0, by omega⟩) y)
        exact ⟨x 0, (funext (Fin.cases rfl fun j =>
          hx j.succ (Fin.succ_ne_zero j)) : x = Fin.cons (x 0) y) ▸ hxR⟩⟩
    have hSneU : S ≠ Set.univ := fun hU => hRneU <| Set.eq_univ_of_forall fun x =>
      Fin.cons_self_tail x ▸ (show (x 0, Fin.tail x) ∈ S from hU.symm ▸ trivial)
    have hlr_eq : linkedRel S = SetRel.id :=
      (hsimp (linkedRel S) (isCong_linkedRel hS hSsub.1)).resolve_right fun hU => hSneU <|
        subdirect_linked_eq_univ_of_binAbs_centralFree ht (ht.pow r) hBAF hCF (hCF.pow r)
          hS hSsub (isLinked_of_linkedRel_eq_univ hSsub.1 hU)
    let g : (Fin r → α) → α := fun y => (hSsub.2 y).choose
    have huniq {a y} (hay : (a, y) ∈ S) : a = g y :=
      show (a, g y) ∈ (SetRel.id : Set (α × α)) from
        hlr_eq ▸ ⟨1, a, rfl, y, hay, (hSsub.2 y).choose_spec⟩
    have hg : A.IsPowHom g := fun f mat =>
      (huniq (hS.op_mem f (fun j => (g (mat j), mat j))
        fun j => (hSsub.2 (mat j)).choose_spec)).symm
    have hr2 : 2 ≤ r := by
      by_contra hlt
      obtain rfl : r = 1 := by omega
      have hw0 : w 0 = g (fun _ => w 1) := huniq <|
        (funext (fun i => by fin_cases i <;> rfl) : w = Fin.cons (w 0) (fun _ : Fin 1 => w 1)) ▸ hwR
      exact hw (hw0.trans (huniq (hconst (w 1))).symm)
    have hess (j : Fin r) (y : Fin r → α) :
        ∃ u v : α, g (Function.update y j u) ≠ g (Function.update y j v) := by
      rcases coordInsensitive_eq_empty_or_univ_centralFree ht hBAF hCF g hg j with hE | hU
      · by_contra h
        push Not at h
        exact Set.notMem_empty y (hE ▸ h)
      · let y₀ : Fin r → α := fun _ => w 0
        obtain ⟨a, ha⟩ := exists_ne (g y₀)
        obtain ⟨x, hxR, hx⟩ := hRproj j.succ (Fin.cons a y₀)
        have htail : Fin.tail x = Function.update y₀ j (x j.succ) := funext fun i => by
          by_cases hi : i = j
          · rw [hi]
            exact (Function.update_self j (x j.succ) y₀).symm
          · rw [Function.update_of_ne hi]
            exact hx i.succ fun h => hi (Fin.succ_injective r h)
        have hmem : (x 0, Fin.tail x) ∈ S := (Fin.cons_self_tail x).symm ▸ hxR
        have hign := Set.eq_univ_iff_forall.mp hU y₀ (x j.succ) (y₀ j)
        rw [Function.update_eq_self] at hign
        exact absurd ((hx 0 (Fin.succ_ne_zero j).symm).symm.trans
          ((huniq hmem).trans (htail ▸ hign))) ha
    exact ⟨r, g, ⟨0, by omega⟩, ⟨1, by omega⟩, hg,
      fun h => Nat.zero_ne_one (congrArg Fin.val h), hess ⟨0, by omega⟩, hess ⟨1, by omega⟩⟩

/-- Simple non-PC branch of Zhuk's four-type theorem: a finite nontrivial simple special-WNU
algebra that is binary-absorption-free, central-free, and not polynomially complete is a prime
linear WNU algebra. -/
theorem isPrimeLinearWNU_of_simple_not_pc {α : Type*} [Finite α] {m : ℕ} [NeZero m]
    (A : IdemAlg (wnuSig m) α) (hw : A.IsSpecialWNUTerm (wnuTerm m))
    (hcard : 2 ≤ Nat.card α) (hsimp : A.IsSimple)
    (hBAF : A.IsBinAbsFree) (hCF : A.IsCentralFree)
    (hNotPC : ¬ A.IsPolynomiallyComplete) :
    A.IsPrimeLinearWNU := by
  have ht : A.HasTaylorTerm := ⟨m, wnuTerm m, isTaylorTerm_of_isWNUTerm hw.1⟩
  have : Nontrivial α := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨k, R, hR⟩ := exists_minEssentialRefl_of_not_pc hNotPC
  obtain ⟨r, g, j₁, j₂, hg, hj, hs₁, hs₂⟩ :=
    exists_multiEssentialHom_of_minEssentialRefl ht hsimp hBAF hCF hR
  obtain ⟨L, hL⟩ := exists_commuting_unitalLoop hsimp g hg hj hs₁ hs₂
  obtain ⟨⟨grp, hadd⟩⟩ := exists_addCommGroup_of_unitalLoop ht hL
  let : AddCommGroup α := grp
  exact isPrimeLinearWNU_of_op_eq_sum_isSimple hw.1.1 hsimp
    (op_eq_sum_of_affineGroup_isSpecialWNUTerm hw hadd)

public section

/-! ### Zhuk's four-type structure theorem -/

/-- Four-type structure theorem for finite nontrivial special-WNU algebras: every finite nontrivial
special-WNU algebra `A : IdemAlg (wnuSig m) α` admits a proper nonempty binary absorbing
subalgebra, a proper nonempty central subuniverse, a proper polynomially complete quotient, or a
proper prime linear WNU quotient. -/
theorem zhuk_four_types_of_specialWNU {α : Type*} [Finite α] {m : ℕ} [NeZero m]
    (A : IdemAlg (wnuSig m) α) (hw : A.IsSpecialWNUTerm (wnuTerm m))
    (hcard : 2 ≤ Nat.card α) :
    (∃ B : Set α, B.Nonempty ∧ B ≠ Set.univ ∧ A.IsBinAbsorbing B) ∨
    (∃ C : Set α, C.Nonempty ∧ C ≠ Set.univ ∧ A.IsCentralSubalg C) ∨
    (∃ (σ : SetRel α α) (hσ : A.IsCong σ), σ ≠ Set.univ ∧
      hσ.quotAlg.IsPolynomiallyComplete) ∨
    (∃ (σ : SetRel α α) (hσ : A.IsCong σ), σ ≠ Set.univ ∧
      hσ.quotAlg.IsPrimeLinearWNU) := by
  obtain ⟨σ, hσ, hσne, hsimp, hqcard⟩ := exists_maxProperCong A hcard
  have hpre {P : Set (Quotient hσ.setoid)} (hne : P.Nonempty) (hneU : P ≠ Set.univ) :
      (Quotient.mk hσ.setoid ⁻¹' P).Nonempty ∧ Quotient.mk hσ.setoid ⁻¹' P ≠ Set.univ :=
    ⟨hne.preimage Quotient.mk_surjective, fun hU => hneU <| Set.eq_univ_of_forall fun q =>
      let ⟨b, hb⟩ := Quotient.exists_rep q
      hb ▸ Set.eq_univ_iff_forall.mp hU b⟩
  by_cases hBAF : hσ.quotAlg.IsBinAbsFree
  · by_cases hCF : hσ.quotAlg.IsCentralFree
    · by_cases hPC : hσ.quotAlg.IsPolynomiallyComplete
      · exact Or.inr (Or.inr (Or.inl ⟨σ, hσ, hσne, hPC⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨σ, hσ, hσne,
          isPrimeLinearWNU_of_simple_not_pc hσ.quotAlg (hw.quotAlg hσ) hqcard hsimp hBAF hCF hPC⟩))
    · have ⟨C, hCne, hCneU, hC⟩ : ∃ C, C.Nonempty ∧ C ≠ Set.univ ∧ hσ.quotAlg.IsCentralSubalg C :=
        by_contra fun h => hCF fun C hne hneU hC => h ⟨C, hne, hneU, hC⟩
      obtain ⟨hne, hneU⟩ := hpre hCne hCneU
      exact Or.inr (Or.inl ⟨_, hne, hneU,
        hC.preimage (Quotient.mk hσ.setoid) fun f x => (hσ.quotAlg_op_mk f x).symm⟩)
  · have ⟨B, hBne, hBneU, hB⟩ : ∃ B, B.Nonempty ∧ B ≠ Set.univ ∧ hσ.quotAlg.IsBinAbsorbing B :=
      by_contra fun h => hBAF fun B hne hneU hB => h ⟨B, hne, hneU, hB⟩
    obtain ⟨hne, hneU⟩ := hpre hBne hBneU
    exact Or.inl ⟨_, hne, hneU,
      hB.preimage (Quotient.mk hσ.setoid) fun f x => (hσ.quotAlg_op_mk f x).symm⟩

end

/-! ### Central subuniverse intersection, common ternary term, forward image, and pair stepping -/

public section

/-- The full carrier `Set.univ` is a central subuniverse of every idempotent algebra. -/
theorem central_univ {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) :
    A.IsCentralSubalg Set.univ :=
  ⟨⟨1, .var 0, isSubalg_univ A, isSubalg_univ A, Set.Subset.rfl, fun _ _ _ _ => trivial⟩,
    fun _ h => (h trivial).elim⟩

/-- The intersection of two central subuniverses of an idempotent algebra is central. -/
theorem central_inter {sig : AlgSig} {α : Type*} {A : IdemAlg sig α}
    {C₁ C₂ : Set α} (h₁ : A.IsCentralSubalg C₁) (h₂ : A.IsCentralSubalg C₂) :
    A.IsCentralSubalg (C₁ ∩ C₂) := by
  refine ⟨isAbsorbingIn_inter h₁.1 h₂.1, fun a ha hmem => ?_⟩
  have hmono {C : Set α} (hsub : C₁ ∩ C₂ ⊆ C) :
      (a, a) ∈ (A.prod A).Subgen (({a} ×ˢ C) ∪ (C ×ˢ {a})) := by
    refine subgen_subset (isSubalg_subgen (A.prod A) (({a} ×ˢ C) ∪ (C ×ˢ {a}))) ?_ hmem
    rintro ⟨x, y⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact mem_subgen (Or.inl ⟨h1, hsub h2⟩)
    · exact mem_subgen (Or.inr ⟨hsub h1, h2⟩)
  by_cases ha₁ : a ∈ C₁
  · exact h₂.2 a (fun ha₂ => ha ⟨ha₁, ha₂⟩) (hmono Set.inter_subset_right)
  · exact h₁.2 a ha₁ (hmono Set.inter_subset_left)

/-- Any finite intersection of central subuniverses of an idempotent algebra is central. -/
theorem central_biInter {sig : AlgSig} {α ι : Type*} {A : IdemAlg sig α} (s : Finset ι)
    {S : ι → Set α} (hS : ∀ i ∈ s, A.IsCentralSubalg (S i)) :
    A.IsCentralSubalg (⋂ i ∈ s, S i) := by
  classical
  refine Finset.induction_on
    (motive := fun s => (∀ i ∈ s, A.IsCentralSubalg (S i)) → A.IsCentralSubalg (⋂ i ∈ s, S i)) s
    (fun _ => by simpa only [Finset.notMem_empty, Set.iInter_false, Set.iInter_univ] using
      central_univ A)
    (fun a s _ ih hS => by
      simpa only [Finset.mem_insert, Set.iInter_iInter_eq_or_left] using
        central_inter (hS a (Finset.mem_insert_self a s))
          (ih fun i hi => hS i (Finset.mem_insert_of_mem hi))) hS

/-- Any two central subuniverses `C` of `A` and `D` of `B` on finite idempotent algebras over the
same signature share a common ternary absorbing term `t`. -/
theorem common_ternary {sig : AlgSig} {α β : Type*} [Finite α] [Finite β]
    {A : IdemAlg sig α} {B : IdemAlg sig β}
    {C : Set α} {D : Set β} (hC : A.IsCentralSubalg C) (hD : B.IsCentralSubalg D) :
    ∃ t : sig.toLanguage.Term (Fin 3),
      A.IsAbsorbingInBy t C Set.univ ∧ B.IsAbsorbingInBy t D Set.univ := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩
  · obtain ⟨t, ht⟩ := exists_ternary_absorbing_of_isCentralSubalg B hD
    exact ⟨t, ⟨hC.1.choose_spec.choose_spec.1, isSubalg_univ A, Set.empty_subset _,
      fun x j _ hx => by
        obtain ⟨i, hi⟩ : ∃ i : Fin 3, i ≠ j := by
          fin_cases j
          · exact ⟨1, by decide⟩
          · exact ⟨0, by decide⟩
          · exact ⟨0, by decide⟩
        exact (hx i hi).elim⟩, ht⟩
  rcases D.eq_empty_or_nonempty with rfl | ⟨d₀, hd₀⟩
  · obtain ⟨t, ht⟩ := exists_ternary_absorbing_of_isCentralSubalg A hC
    exact ⟨t, ht, ⟨hD.1.choose_spec.choose_spec.1, isSubalg_univ B, Set.empty_subset _,
      fun x j _ hx => by
        obtain ⟨i, hi⟩ : ∃ i : Fin 3, i ≠ j := by
          fin_cases j
          · exact ⟨1, by decide⟩
          · exact ⟨0, by decide⟩
          · exact ⟨0, by decide⟩
        exact (hx i hi).elim⟩⟩
  have hCD : (A.prod B).IsCentralSubalg (C ×ˢ D) := by
    have heq : (C ×ˢ D : Set (α × β)) = (Prod.fst ⁻¹' C) ∩ (Prod.snd ⁻¹' D) := rfl
    rw [heq]
    exact central_inter (hC.preimage Prod.fst fun _ _ => rfl) (hD.preimage Prod.snd fun _ _ => rfl)
  obtain ⟨t, ht⟩ := exists_ternary_absorbing_of_isCentralSubalg (A.prod B) hCD
  refine ⟨t, ⟨hC.1.choose_spec.choose_spec.1, isSubalg_univ A, Set.subset_univ _,
      fun x j _ hx => ?_⟩,
    ⟨hD.1.choose_spec.choose_spec.1, isSubalg_univ B, Set.subset_univ _,
      fun y j _ hy => ?_⟩⟩
  · have h := ht.2.2.2 (fun i => (x i, d₀)) j (fun _ => trivial) fun i hi => ⟨hx i hi, hd₀⟩
    rw [eval_prod] at h
    exact h.1
  · have h := ht.2.2.2 (fun i => (c₀, y i)) j (fun _ => trivial) fun i hi => ⟨hc₀, hy i hi⟩
    rw [eval_prod] at h
    exact h.2

end

/-- If `S` is a nonempty subalgebra and `C` is a central subuniverse of a finite idempotent
algebra `A` such that every nonempty intersection `U ∩ S` with a subalgebra `U ⊇ C` admits some
`a ∈ U ∩ S` whose cross subalgebra `(A.prod A).Subgen (({a} ×ˢ C) ∪ (C ×ˢ {a}))` meets
`(U ∩ S) ×ˢ (U ∩ S)`, then `(S ∩ C).Nonempty`. -/
theorem meets_of_cross {sig : AlgSig} {α : Type*} [Finite α]
    {A : IdemAlg sig α} {S C : Set α}
    (hS : A.IsSubalg S) (hSne : S.Nonempty) (hC : A.IsCentralSubalg C)
    (hcross : ∀ U : Set α, A.IsSubalg U → C ⊆ U → (U ∩ S).Nonempty →
      ∃ a ∈ U ∩ S, ∃ x ∈ U ∩ S, ∃ y ∈ U ∩ S,
        (x, y) ∈ (A.prod A).Subgen (({a} ×ˢ C) ∪ (C ×ˢ {a}))) :
    (S ∩ C).Nonempty := by
  classical
  have hex : ∃ n : ℕ, ∃ U : Set α, A.IsSubalg U ∧ C ⊆ U ∧ (U ∩ S).Nonempty ∧
      (U ∩ S).ncard = n :=
    ⟨(Set.univ ∩ S).ncard, Set.univ, isSubalg_univ A, Set.subset_univ C,
      by rwa [Set.univ_inter], rfl⟩
  obtain ⟨U, hU, hCU, hUSne, hUcard⟩ := Nat.find_spec hex
  let S' : Set α := U ∩ S
  have hS'sub : A.IsSubalg S' := hU.inter hS
  have hmin : ∀ V : Set α, A.IsSubalg V → C ⊆ V → (V ∩ S').Nonempty → S' ⊆ V := by
    intro V hV hCV hVS'
    by_contra hnot
    have hUVne : ((U ∩ V) ∩ S).Nonempty :=
      let ⟨z, hzV, hzU, hzS⟩ := hVS'; ⟨z, ⟨hzU, hzV⟩, hzS⟩
    have hss : (U ∩ V) ∩ S ⊂ S' := Set.ssubset_iff_subset_ne.mpr
      ⟨fun _ ⟨⟨hzU, _⟩, hzS⟩ => ⟨hzU, hzS⟩, fun heq => hnot fun z hz =>
        (show z ∈ (U ∩ V) ∩ S from heq.symm ▸ hz).1.2⟩
    exact Nat.find_min hex (hUcard ▸ Set.ncard_lt_ncard hss (Set.toFinite _))
      ⟨U ∩ V, hU.inter hV, Set.subset_inter hCU hCV, hUVne, rfl⟩
  obtain ⟨a, haS', x, hxS', y, hyS', hxy⟩ := hcross U hU hCU hUSne
  have haa := mem_cross_diag_of_min hS'sub hmin haS' hxS' hyS' hxy
  exact ⟨a, haS'.2, by_contra fun haC => hC.2 a haC haa⟩

/-- Every nonempty binary absorbing subalgebra of a finite idempotent algebra meets every nonempty
central subuniverse. -/
public theorem bin_meets_central {sig : AlgSig} {α : Type*} [Finite α]
    {A : IdemAlg sig α} {B C : Set α}
    (hB : A.IsBinAbsorbing B) (hBne : B.Nonempty)
    (hC : A.IsCentralSubalg C) (hCne : C.Nonempty) :
    (B ∩ C).Nonempty := by
  obtain ⟨s, hs⟩ := hB
  obtain ⟨c, hc⟩ := hCne
  refine meets_of_cross hs.1 hBne hC fun U hU hCU ⟨a, haU, haB⟩ => ?_
  let x := A.eval s ![a, c]
  let y := A.eval s ![c, a]
  have hxy : (x, y) ∈ (A.prod A).Subgen (({a} ×ˢ C) ∪ (C ×ˢ {a})) := by
    have h := (isSubalg_subgen (A.prod A) (({a} ×ˢ C) ∪ (C ×ˢ {a}))).eval_mem s
      (x := ![(a, c), (c, a)]) (fun i => by
        fin_cases i
        · exact mem_subgen (Or.inl ⟨rfl, hc⟩)
        · exact mem_subgen (Or.inr ⟨hc, rfl⟩))
    simpa only [eval_prod, x, y, show Prod.fst ∘ ![(a, c), (c, a)] = ![a, c] from
        funext fun i => by fin_cases i <;> rfl,
      show Prod.snd ∘ ![(a, c), (c, a)] = ![c, a] from
        funext fun i => by fin_cases i <;> rfl] using h
  refine ⟨a, ⟨haU, haB⟩, x, ⟨hU.eval_mem s fun i => by fin_cases i <;> [exact haU; exact hCU hc],
      hs.2.2.2 ![a, c] 1 (fun _ => trivial) fun i hi => by
        fin_cases i
        · exact haB
        · exact absurd rfl hi⟩,
    y, ⟨hU.eval_mem s fun i => by fin_cases i <;> [exact hCU hc; exact haU],
      hs.2.2.2 ![c, a] 0 (fun _ => trivial) fun i hi => by
        fin_cases i
        · exact absurd rfl hi
        · exact haB⟩, hxy⟩

public section

/-- A binary-absorbing subset `Y₁ ⊆ X₁` and a central subset `Y₂ ⊆ X₂` of subalgebras of a finite
idempotent algebra `A` that each meet the other's parent subalgebra must intersect. -/
theorem inter_nonempty_of_binAbs_central {sig : AlgSig} {α : Type*} [Finite α]
    {A : IdemAlg sig α} {X₁ Y₁ X₂ Y₂ : Set α} (hX₁ : A.IsSubalg X₁) (hX₂ : A.IsSubalg X₂)
    (hY₁ : Y₁ ⊆ X₁) (hY₂ : Y₂ ⊆ X₂) (h12 : (Y₁ ∩ X₂).Nonempty) (h21 : (X₁ ∩ Y₂).Nonempty)
    (hba : hX₁.subtypeAlg.IsBinAbsorbing (Subtype.val ⁻¹' Y₁))
    (hc : hX₂.subtypeAlg.IsCentralSubalg (Subtype.val ⁻¹' Y₂)) : (Y₁ ∩ Y₂).Nonempty := by
  obtain ⟨u, hu1, hu2⟩ := h12
  obtain ⟨v, hv1, hv2⟩ := h21
  obtain ⟨x, hx1, hx2⟩ := bin_meets_central (A := (hX₁.inter hX₂).subtypeAlg)
    (hba.preimage (fun x : ↥(X₁ ∩ X₂) => (⟨x.val, x.property.1⟩ : X₁)) fun _ _ => rfl)
    ⟨⟨u, hY₁ hu1, hu2⟩, hu1⟩
    (hc.preimage (fun x : ↥(X₁ ∩ X₂) => (⟨x.val, x.property.2⟩ : X₂)) fun _ _ => rfl)
    ⟨⟨v, hv1, hY₂ hv2⟩, hv2⟩
  exact ⟨x.val, hx1, hx2⟩

/-- The forward image of a central subuniverse along a right-total subalgebra relation from a
finite idempotent algebra is a central subuniverse of the codomain. -/
theorem central_image {sig : AlgSig} {α β : Type*} [Finite α]
    {A : IdemAlg sig α} {B : IdemAlg sig β}
    {R : SetRel α β} (hR : (A.prod B).IsSubalg R) (hR2 : ∀ b : β, ∃ a : α, (a, b) ∈ R)
    {C : Set α} (hC : A.IsCentralSubalg C) :
    B.IsCentralSubalg {b : β | ∃ c ∈ C, (c, b) ∈ R} := by
  let D : Set β := {b : β | ∃ c ∈ C, (c, b) ∈ R}
  refine ⟨isAbsorbing_image_right hR hR2 hC.1, fun b₀ hb₀ hdiag => ?_⟩
  let S : Set α := {a : α | (a, b₀) ∈ R}
  have hS : A.IsSubalg S := fun _ f x hx => by
    simpa only [S, Set.mem_ofPred_eq, prod_op, Function.comp_def, B.op_idem] using
      hR.op_mem f (fun i => (x i, b₀)) hx
  obtain ⟨a₀, ha₀S, ha₀C⟩ := meets_of_cross hS (hR2 b₀) hC fun U hU hCU ⟨a, haU, haS⟩ => by
    let : sig.toLanguage.Structure (β × β) := (B.prod B).toStructure
    have hlift : ∀ p ∈ (B.prod B).Subgen (({b₀} ×ˢ D) ∪ (D ×ˢ {b₀})),
        ∃ x₁ x₂ : α, x₁ ∈ U ∧ x₂ ∈ U ∧ (x₁, p.1) ∈ R ∧ (x₂, p.2) ∈ R ∧
          (x₁, x₂) ∈ (A.prod A).Subgen (({a} ×ˢ C) ∪ (C ×ˢ {a})) := fun p hp => by
      refine Substructure.closure_induction
        (p := fun q => ∃ x₁ x₂ : α, x₁ ∈ U ∧ x₂ ∈ U ∧ (x₁, q.1) ∈ R ∧ (x₂, q.2) ∈ R ∧
          (x₁, x₂) ∈ (A.prod A).Subgen (({a} ×ˢ C) ∪ (C ×ˢ {a})))
        hp ?_ fun {k} g z ih => ?_
      · rintro ⟨_, _⟩ (⟨rfl, c, hcC, hcR⟩ | ⟨⟨c, hcC, hcR⟩, rfl⟩)
        · exact ⟨a, c, haU, hCU hcC, haS, hcR, mem_subgen (Or.inl ⟨rfl, hcC⟩)⟩
        · exact ⟨c, a, hCU hcC, haU, hcR, haS, mem_subgen (Or.inr ⟨hcC, rfl⟩)⟩
      · choose x₁ x₂ hx₁U hx₂U hx₁R hx₂R hxR using ih
        exact ⟨A.op g x₁, A.op g x₂, hU.op_mem g x₁ hx₁U, hU.op_mem g x₂ hx₂U,
          hR.op_mem g (fun i => (x₁ i, (z i).1)) hx₁R,
          hR.op_mem g (fun i => (x₂ i, (z i).2)) hx₂R,
          (isSubalg_subgen _ _).op_mem g (fun i => (x₁ i, x₂ i)) hxR⟩
    obtain ⟨x₁, x₂, hx₁U, hx₂U, hx₁R, hx₂R, hxR⟩ := hlift (b₀, b₀) hdiag
    exact ⟨a, ⟨haU, haS⟩, x₁, ⟨hx₁U, hx₁R⟩, x₂, ⟨hx₂U, hx₂R⟩, hxR⟩
  exact hb₀ ⟨a₀, ha₀C, ha₀S⟩

/-- Forward image of a central subuniverse under a surjective algebra homomorphism from a finite
algebra is central. -/
theorem isCentralSubalg_image_of_surjHom {sig : AlgSig} {α β : Type*} [Finite α]
    {A : IdemAlg sig α} {B : IdemAlg sig β} (f : α → β)
    (hf : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → α),
      f (A.op g x) = B.op g (f ∘ x))
    (hsurj : Function.Surjective f) {C : Set α} (hC : A.IsCentralSubalg C) :
    B.IsCentralSubalg (f '' C) :=
  central_image (R := {p : α × β | f p.1 = p.2})
    (fun _ g x hx => (hf g (Prod.fst ∘ x)).trans (congrArg (B.op g) (funext hx)))
    hsurj hC

/-- Pair-step lemma for a central terminal subuniverse `C` of `A`: if `f₁, f₂ : X → A` are
homomorphisms from a finite idempotent algebra `X`, `S ⊆ X` either binary-absorbs `X` or shares a
ternary absorbing term with `C`, `S` hits every `c ∈ C` under both `f₁` and `f₂`, and some
`x : γ` lands in `C ×ˢ C`, then some `x ∈ S` lands in `C ×ˢ C`. -/
theorem step_central_pair {sig : AlgSig} {α γ : Type*} [Finite γ]
    {A : IdemAlg sig α} {X : IdemAlg sig γ}
    (f₁ f₂ : γ → α)
    (hf₁ : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (u : Fin n → γ),
      f₁ (X.op g u) = A.op g (f₁ ∘ u))
    (hf₂ : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (u : Fin n → γ),
      f₂ (X.op g u) = A.op g (f₂ ∘ u))
    {C : Set α} (hC : A.IsCentralSubalg C)
    {S : Set γ}
    (hS : X.IsBinAbsorbing S ∨
      ∃ t : sig.toLanguage.Term (Fin 3),
        X.IsAbsorbingInBy t S Set.univ ∧ A.IsAbsorbingInBy t C Set.univ)
    (hcov₁ : ∀ c ∈ C, ∃ x ∈ S, f₁ x = c)
    (hcov₂ : ∀ c ∈ C, ∃ x ∈ S, f₂ x = c)
    (hpair : ∃ x : γ, f₁ x ∈ C ∧ f₂ x ∈ C) :
    ∃ x ∈ S, f₁ x ∈ C ∧ f₂ x ∈ C := by
  obtain ⟨x₀, hx₀1, hx₀2⟩ := hpair
  rcases hS with hSbin | ⟨t, hSt, hCt⟩
  · obtain ⟨x₁, hx₁S, _⟩ := hcov₁ (f₁ x₀) hx₀1
    have hC' : X.IsCentralSubalg ((f₁ ⁻¹' C) ∩ (f₂ ⁻¹' C)) :=
      central_inter (hC.preimage f₁ hf₁) (hC.preimage f₂ hf₂)
    obtain ⟨x, hxS, hx1, hx2⟩ := bin_meets_central hSbin ⟨x₁, hx₁S⟩ hC' ⟨x₀, hx₀1, hx₀2⟩
    exact ⟨x, hxS, hx1, hx2⟩
  · obtain ⟨x₁, hx₁S, hx₁eq⟩ := hcov₁ (f₁ x₀) hx₀1
    obtain ⟨x₂, hx₂S, hx₂eq⟩ := hcov₂ (f₂ x₀) hx₀2
    refine ⟨X.eval t ![x₁, x₂, x₀], hSt.2.2.2 ![x₁, x₂, x₀] 2 (fun _ => trivial) fun i hi => by
        fin_cases i
        · exact hx₁S
        · exact hx₂S
        · exact absurd rfl hi, ?_, ?_⟩
    · rw [map_eval f₁ hf₁]
      refine hCt.2.2.2 (f₁ ∘ ![x₁, x₂, x₀]) 1 (fun _ => trivial) fun i hi => by
        fin_cases i
        · exact show f₁ x₁ ∈ C from hx₁eq.symm ▸ hx₀1
        · exact absurd rfl hi
        · exact hx₀1
    · rw [map_eval f₂ hf₂]
      refine hCt.2.2.2 (f₂ ∘ ![x₁, x₂, x₀]) 0 (fun _ => trivial) fun i hi => by
        fin_cases i
        · exact absurd rfl hi
        · exact show f₂ x₂ ∈ C from hx₂eq.symm ▸ hx₀2
        · exact hx₀2

end

/-! ### Non-vacuity and boundary witnesses -/

/-- Type 1 non-vacuity witness: the 2-element Boolean semilattice `(Bool, &&)` is a special WNU
algebra of arity `2` with proper nonempty binary absorbing subalgebra `{false}`. -/
private example :
    let A : IdemAlg (wnuSig 2) Bool :=
      wnuAlg 2 (fun x => x 0 && x 1) (fun a => Bool.and_self a)
    A.IsSpecialWNUTerm (wnuTerm 2) ∧
      ({false} : Set Bool).Nonempty ∧ ({false} : Set Bool) ≠ Set.univ ∧
      A.IsBinAbsorbing {false} := by
  intro A
  refine ⟨⟨⟨le_rfl, fun x y i j => ?_⟩, fun x y i => ?_⟩, ⟨false, rfl⟩, fun hU => ?_,
    ⟨wnuTerm 2, isSubalg_singleton A false, isSubalg_univ A, Set.subset_univ _,
      fun x j _ hx => ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> simp only [A, eval_wnuTerm, wnuAlg_op] <;>
      cases x <;> cases y <;> decide
  · fin_cases i <;> simp only [A, eval_wnuTerm, wnuAlg_op] <;> cases x <;> cases y <;> decide
  · exact Bool.noConfusion (show true = false from Set.eq_univ_iff_forall.mp hU true)
  · fin_cases j
    · rw [eval_wnuTerm, wnuAlg_op, hx 1 (by decide), Bool.and_false]; rfl
    · rw [eval_wnuTerm, wnuAlg_op, hx 0 (by decide), Bool.false_and]; rfl

/-- Type 2 non-vacuity witness: the 3-element `maj_0` algebra on `Fin 3` (majority when two inputs
agree, `0` when all three are distinct) is a special WNU algebra of arity `3` with proper nonempty
central subuniverse `{0}` and is binary-absorption-free. -/
private example :
    let maj0 : (Fin 3 → Fin 3) → Fin 3 := fun x =>
      if x 0 = x 1 then x 0 else if x 0 = x 2 then x 0 else if x 1 = x 2 then x 1 else 0
    let A : IdemAlg (wnuSig 3) (Fin 3) := wnuAlg 3 maj0 (fun a => by simp [maj0])
    A.IsSpecialWNUTerm (wnuTerm 3) ∧
      ({(0 : Fin 3)} : Set (Fin 3)).Nonempty ∧ ({(0 : Fin 3)} : Set (Fin 3)) ≠ Set.univ ∧
      A.IsCentralSubalg {0} ∧ A.IsBinAbsFree := by
  intro maj0 A
  have htwo (a : Fin 3) (u : Fin 3 → Fin 3)
      (h : (u 0 = a ∧ u 1 = a) ∨ (u 0 = a ∧ u 2 = a) ∨ (u 1 = a ∧ u 2 = a)) : maj0 u = a := by
    dsimp only [maj0]
    split_ifs <;> grind
  have hupd (x y : Fin 3) (i : Fin 3) : maj0 (Function.update (fun _ => x) i y) = x := by
    fin_cases i <;> fin_cases x <;> fin_cases y <;> decide
  have hbin_proj (t : (wnuSig 3).toLanguage.Term (Fin 2)) :
      ∃ j : Fin 2, ∀ x : Fin 2 → Fin 3, A.eval t x = x j := by
    induction t with
    | var i => exact ⟨i, fun _ => rfl⟩
    | @func _ f args ih =>
      cases f.down
      choose c hc using ih
      refine ⟨if c 0 = c 1 then c 0 else c 2, fun x => htwo _ (fun i => A.eval (args i) x) ?_⟩
      have h012 : ∀ i : Fin 3, c i = 0 ∨ c i = 1 := fun i => by omega
      rcases h012 0 with h0 | h0 <;> rcases h012 1 with h1 | h1 <;> rcases h012 2 with h2 | h2 <;>
        simp [hc, h0, h1, h2]
  refine ⟨⟨⟨by decide, fun x y i j => (hupd x y i).trans (hupd x y j).symm⟩,
      fun x y i => (hupd x _ i).trans (hupd x y i).symm⟩,
    ⟨0, rfl⟩, fun hU => absurd (Set.eq_univ_iff_forall.mp hU 1) (by decide),
    ⟨⟨3, wnuTerm 3, isSubalg_singleton A 0, isSubalg_univ A, Set.subset_univ _,
        fun x j _ hx => ?_⟩, fun a ha => ?_⟩,
    fun B ⟨b₀, hb₀⟩ hBneU ⟨t, ht⟩ => ?_⟩
  · have hxupd : x = Function.update (fun _ => (0 : Fin 3)) j (x j) := funext fun i =>
      if hi : i = j then by rw [hi, Function.update_self]
      else (hx i hi).trans (Function.update_of_ne hi (x j) (fun _ => (0 : Fin 3))).symm
    exact (congrArg maj0 hxupd).trans (hupd 0 (x j) j)
  · let S : Set (Fin 3 × Fin 3) := {p | p.1 = 0 ∨ p.2 = 0}
    have hS : (A.prod A).IsSubalg S := by
      intro _ f x hx
      cases f.down
      dsimp only [S, Set.mem_ofPred_eq] at hx
      have hmaj : ((x 0).1 = 0 ∧ (x 1).1 = 0 ∨ (x 0).1 = 0 ∧ (x 2).1 = 0 ∨
            (x 1).1 = 0 ∧ (x 2).1 = 0) ∨
          ((x 0).2 = 0 ∧ (x 1).2 = 0 ∨ (x 0).2 = 0 ∧ (x 2).2 = 0 ∨
            (x 1).2 = 0 ∧ (x 2).2 = 0) := by
        have := hx 0
        have := hx 1
        have := hx 2
        tauto
      exact hmaj.elim (fun h => Or.inl (htwo 0 _ h)) (fun h => Or.inr (htwo 0 _ h))
    have hgen : (({a} ×ˢ ({0} : Set (Fin 3))) ∪ (({0} : Set (Fin 3)) ×ˢ {a})) ⊆ S := by
      rintro ⟨_, _⟩ (⟨_, rfl⟩ | ⟨rfl, _⟩)
      · exact Or.inr rfl
      · exact Or.inl rfl
    exact fun haa => (subgen_subset hS hgen haa).elim ha ha
  · obtain ⟨c, hc⟩ : ∃ c : Fin 3, c ∉ B := by
      by_contra hall
      push Not at hall
      exact hBneU (Set.eq_univ_of_forall hall)
    obtain ⟨j, hj⟩ := hbin_proj t
    have hmem := ht.2.2.2 (Function.update (fun _ => b₀) j c) j (fun _ => trivial)
      fun i hi => by simpa only [Function.update_of_ne hi] using hb₀
    rw [hj, Function.update_self] at hmem
    exact hc hmem

/-- Type 3 non-vacuity witness: the 3-element dual discriminator
`d(x, y, z) = if y = z then y else x` on `Fin 3` is a special WNU algebra of arity `3` and is
polynomially complete. -/
private example :
    let dualDisc : (Fin 3 → Fin 3) → Fin 3 := fun x => if x 1 = x 2 then x 1 else x 0
    let A : IdemAlg (wnuSig 3) (Fin 3) := wnuAlg 3 dualDisc (fun a => by simp [dualDisc])
    A.IsSpecialWNUTerm (wnuTerm 3) ∧ A.IsPolynomiallyComplete := by
  intro dualDisc A
  have hdd_upd (x y : Fin 3) (i : Fin 3) : dualDisc (Function.update (fun _ => x) i y) = x := by
    fin_cases i <;> fin_cases x <;> fin_cases y <;> decide
  let d {k : ℕ} (t₀ t₁ t₂ : (wnuSig 3).toLanguage.Term (Fin k ⊕ Fin 3)) :
      (wnuSig 3).toLanguage.Term (Fin k ⊕ Fin 3) :=
    .func (wnuOp 3) ![t₀, t₁, t₂]
  have hd_eval {k : ℕ} (t₀ t₁ t₂ : (wnuSig 3).toLanguage.Term (Fin k ⊕ Fin 3))
      (v : Fin k ⊕ Fin 3 → Fin 3) :
      A.eval (d t₀ t₁ t₂) v = if A.eval t₁ v = A.eval t₂ v then A.eval t₁ v else A.eval t₀ v := rfl
  have hite {k : ℕ} (a : Fin 3) (p u v : (wnuSig 3).toLanguage.Term (Fin k ⊕ Fin 3)) :
      ∃ w : (wnuSig 3).toLanguage.Term (Fin k ⊕ Fin 3), ∀ x : Fin k → Fin 3,
        A.eval w (Sum.elim x id) =
          if A.eval p (Sum.elim x id) = a then A.eval u (Sum.elim x id)
          else A.eval v (Sum.elim x id) := by
    let b : Fin 3 := a + 1
    let c : Fin 3 := a + 2
    refine ⟨d v (d u (d (.var (.inr b)) p (.var (.inr a))) (.var (.inr b)))
        (d u (d (.var (.inr c)) p (.var (.inr a))) (.var (.inr c))), fun x => ?_⟩
    have hab : a ≠ b := by fin_cases a <;> decide
    have hac : a ≠ c := by fin_cases a <;> decide
    have hbc : b ≠ c := by fin_cases a <;> decide
    repeat rw [hd_eval]
    by_cases hp : A.eval p (Sum.elim x id) = a
    · simp only [eval, Term.realize_var, Sum.elim_inr, id_eq, hp, ↓reduceIte, hab, hac]
    · simp only [eval, Term.realize_var, Sum.elim_inr, id_eq, hp, ↓reduceIte, hbc]
  refine ⟨⟨⟨by decide, fun x y i j => (hdd_upd x y i).trans (hdd_upd x y j).symm⟩,
      fun x y i => (hdd_upd x _ i).trans (hdd_upd x y i).symm⟩, fun k => ?_⟩
  induction k with
  | zero =>
    exact fun f => ⟨.var (Sum.inr (f Fin.elim0)), fun x => congrArg f (funext fun i => Fin.elim0 i)⟩
  | succ k ih =>
    intro f
    obtain ⟨t₀, ht₀⟩ := ih (fun y => f (Fin.cons 0 y))
    obtain ⟨t₁, ht₁⟩ := ih (fun y => f (Fin.cons 1 y))
    obtain ⟨t₂, ht₂⟩ := ih (fun y => f (Fin.cons 2 y))
    let lift (t : (wnuSig 3).toLanguage.Term (Fin k ⊕ Fin 3)) :=
      t.subst (Sum.elim (fun i => .var (Sum.inl i.succ)) (fun c => .var (Sum.inr c)))
    have hlift (t : (wnuSig 3).toLanguage.Term (Fin k ⊕ Fin 3)) (x : Fin (k + 1) → Fin 3) :
        A.eval (lift t) (Sum.elim x id) = A.eval t (Sum.elim (Fin.tail x) id) := by
      let _ := A.toStructure
      simp only [lift, eval, Term.realize_subst]
      exact congrArg (Term.realize · t) (funext fun s => by cases s <;> rfl)
    obtain ⟨w₁₂, hw₁₂⟩ := hite 1 (.var (Sum.inl 0)) (lift t₁) (lift t₂)
    obtain ⟨w, hw⟩ := hite 0 (.var (Sum.inl 0)) (lift t₀) w₁₂
    refine ⟨w, fun x => ?_⟩
    rw [hw, hw₁₂, hlift, hlift, hlift, ht₀, ht₁, ht₂]
    have hcons (c : Fin 3) (hc : x 0 = c) : f (Fin.cons c (Fin.tail x)) = f x :=
      congrArg f (hc ▸ Fin.cons_self_tail x)
    have hx0 : x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2 := by
      have := (x 0).isLt
      omega
    rcases hx0 with h0 | h0 | h0
    · simpa only [eval, Term.realize_var, Sum.elim_inl, h0, ↓reduceIte] using hcons 0 h0
    · simpa only [eval, Term.realize_var, Sum.elim_inl, h0, show (1 : Fin 3) ≠ 0 by decide,
        ↓reduceIte] using hcons 1 h0
    · simpa only [eval, Term.realize_var, Sum.elim_inl, h0, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte] using hcons 2 h0

/-- Type 4 non-vacuity witness: `ZMod 2` with ternary sum `x 0 + x 1 + x 2` is a special WNU
algebra of arity `3` satisfying `IsPrimeLinearWNU`. -/
private example :
    let A : IdemAlg (wnuSig 3) (ZMod 2) :=
      wnuAlg 3 (fun x => x 0 + x 1 + x 2) (fun a => by fin_cases a <;> rfl)
    A.IsSpecialWNUTerm (wnuTerm 3) ∧ A.IsPrimeLinearWNU := by
  intro A
  refine ⟨⟨⟨by decide, fun x y i j => ?_⟩, fun x y i => ?_⟩,
    ⟨by decide, 2, Nat.prime_two, Equiv.refl (ZMod 2), fun x => ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> simp only [A, eval_wnuTerm, wnuAlg_op] <;>
      fin_cases x <;> fin_cases y <;> decide
  · fin_cases i <;> simp only [A, eval_wnuTerm, wnuAlg_op] <;>
      fin_cases x <;> fin_cases y <;> decide
  · change x 0 + x 1 + x 2 = ∑ i : Fin 3, x i
    rw [Fin.sum_univ_three]

/-- Boundary witness: on subsingleton (`Unit`) and empty (`Empty`) carriers, `HasSpecialWNUTerm`,
`IsBinAbsFree`, `IsCentralFree`, and `IsPolynomiallyComplete` hold while `IsPrimeLinearWNU` fails
(no prime `p` has `Unit ≃ ZMod p` or `Empty ≃ ZMod p`), and at `m = 1` both
`IsSpecialWNUTerm (wnuTerm 1)` and `IsPrimeLinearWNU` fail. -/
private example :
    let A : IdemAlg (wnuSig 2) Unit := wnuAlg 2 (fun _ => ()) (fun _ => rfl)
    let AE : IdemAlg (wnuSig 2) Empty := wnuAlg 2 (fun x => x 0) (fun a => a.elim)
    let A1 : IdemAlg (wnuSig 1) Bool := wnuAlg 1 (fun x => x 0) (fun _ => rfl)
    A.HasSpecialWNUTerm ∧ A.IsBinAbsFree ∧ A.IsCentralFree ∧ A.IsPolynomiallyComplete ∧
      ¬ A.IsPrimeLinearWNU ∧
    AE.HasSpecialWNUTerm ∧ AE.IsBinAbsFree ∧ AE.IsCentralFree ∧ AE.IsPolynomiallyComplete ∧
      ¬ AE.IsPrimeLinearWNU ∧
    ¬ A1.IsSpecialWNUTerm (wnuTerm 1) ∧ ¬ A1.IsPrimeLinearWNU := by
  intro A AE A1
  refine ⟨⟨2, wnuTerm 2, ⟨by decide, fun _ _ _ _ => rfl⟩, fun _ _ _ => rfl⟩,
    fun B ⟨b, hb⟩ hneU _ => hneU (Set.eq_univ_of_forall fun a => Subsingleton.elim a b ▸ hb),
    fun C ⟨c, hc⟩ hneU _ => hneU (Set.eq_univ_of_forall fun a => Subsingleton.elim a c ▸ hc),
    fun _ _ => ⟨.var (Sum.inr ()), fun _ => rfl⟩,
    fun ⟨_, p, hp, e, _⟩ => ?_,
    ⟨2, wnuTerm 2, ⟨by decide, fun x => x.elim⟩, fun x => x.elim⟩,
    fun _ ⟨b, _⟩ => b.elim,
    fun _ ⟨c, _⟩ => c.elim,
    fun k f => match k with
      | 0 => (f Fin.elim0).elim
      | _ + 1 => ⟨.var (Sum.inl 0), fun x => (x 0).elim⟩,
    fun ⟨_, p, hp, e, _⟩ => ?_,
    fun h => absurd h.1.1 (by decide),
    fun h => absurd h.1 (by decide)⟩
  · have : NeZero p := ⟨hp.ne_zero⟩
    have hcard : Fintype.card Unit = Fintype.card (ZMod p) := Fintype.card_congr e
    rw [Fintype.card_unit, ZMod.card] at hcard
    exact hp.ne_one hcard.symm
  · have : NeZero p := ⟨hp.ne_zero⟩
    exact (e.symm 0).elim

end Cslib.Logic.Polymorphism.IdemAlg
