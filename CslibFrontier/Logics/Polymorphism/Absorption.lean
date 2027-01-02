/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.IdemAlg
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.Rel

import CslibFrontier.Logics.Polymorphism.Absorption.Taylor
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Absorbing Subalgebras, the Barto–Kozik Absorption Theorem, and Taylor Characterization

This module defines the algebra-independent relational-power and linkedness primitives (`relPow`,
`IsSubdirect`, `IsLinked`, and their generic subdirect-linkedness reductions
`eq_univ_of_two_linked`, `eq_univ_of_isLinked`, `exists_common_neighbor_succ_of_center`), reused by
`CslibFrontier.Logics.Polymorphism.SymmetricAbsorption`, together with term absorption for general
idempotent algebras (`IdemAlg.IsAbsorbingInBy`, `IdemAlg.IsAbsorbingIn`, `IdemAlg.IsAbsorbing`,
`IdemAlg.IsAbsFree`), transitivity and binary intersection of absorption via `IdemAlg.star`
([Barto and Kozik][BartoKozik2012], Section 2.2 Proposition 2.4), the general Barto–Kozik
Absorption Theorem for finite idempotent algebras in a common Taylor variety
([Barto and Kozik][BartoKozik2012], Section 2.2 Theorem 2.11 (forward direction of Section 2.1
Theorem 2.3; the converse is not formalized)), and the Taylor / 2-element projection-quotient
characterization ([Barto and Kozik][BartoKozik2012], Section 1.3 Theorem 1.2;
[Bodirsky][Bodirsky2026], Section 42.3 Corollary 42.16 and Section 49.5 Theorem 49.16 &
Remark 49.17; cf. [Barto, Krokhin, and Willard][BartoKrokhinWillard2017], Section 4.4 Definition 39
and Theorem 40).

Scope: this module covers general idempotent algebra absorption, the Barto–Kozik Absorption Theorem
([BartoKozik2012], Section 2.2 Theorem 2.11 (forward direction of Section 2.1 Theorem 2.3; the
converse is not formalized)), and the Taylor / 2-element projection-quotient equivalence; the Smooth
Theorem ([BartoKozik2012], Section 3 Theorem 3.1), smooth-digraph retraction and algebraic-length-1
loop theorems ([BartoKozik2012], Section 3.2 Theorems 3.4–3.6), the Cyclic Term Theorem
([BartoKozik2012], Section 4 Theorem 4.1), WNU/cyclic/Siggers equivalences
([BartoKrokhinWillard2017], Section 4.4 Theorem 41), and CSP NP-completeness
([BartoKrokhinWillard2017], Section 4.4 Corollary 42) are out of scope here.

## Main definitions

* `Cslib.Logic.Polymorphism.relPow`, `Cslib.Logic.Polymorphism.IsSubdirect`,
  `Cslib.Logic.Polymorphism.IsLinked`, `Cslib.Logic.Polymorphism.linkedRel`: relational powers
  (over `SetRel.comp`/`SetRel.id`), subdirectness, uniform linkedness, and left-linkedness
  equivalence closure [Barto and Kozik][BartoKozik2012].
* `Cslib.Logic.Polymorphism.IdemAlg.IsAbsorbingInBy`,
  `Cslib.Logic.Polymorphism.IdemAlg.IsAbsorbingIn`,
  `Cslib.Logic.Polymorphism.IdemAlg.IsAbsorbing`: term absorption `B ◁ Q` and `B ◁ A` inside an
  `IdemAlg` [Barto and Kozik][BartoKozik2012], Section 2.1 Definition 2.1.
* `Cslib.Logic.Polymorphism.IdemAlg.IsAbsFree`, `Cslib.Logic.Polymorphism.IdemAlg.IsMinAbs`:
  absence of proper nonempty absorbing subalgebras, and minimal nonempty absorbing subalgebras
  [Barto and Kozik][BartoKozik2012], Section 2.3 Definition 2.14.

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.IsAbsorbingInBy.image_right`,
  `Cslib.Logic.Polymorphism.IdemAlg.isAbsorbing_image_right`: forward image of an absorbing
  subalgebra along a right-total subalgebra relation absorbs the codomain
  [Barto and Kozik][BartoKozik2012], Section 2.2 Lemma 2.5.
* `Cslib.Logic.Polymorphism.IdemAlg.isAbsorbingIn_trans`: transitivity of absorption via
  star-composition [Barto and Kozik][BartoKozik2012], Section 2.2 Proposition 2.4.
* `Cslib.Logic.Polymorphism.IdemAlg.isAbsorbingIn_inter`: closure of absorption under binary
  intersection via star-composition [Barto and Kozik][BartoKozik2012], Section 2.2 Proposition 2.4.
* `Cslib.Logic.Polymorphism.IdemAlg.left_center_isAbsorbing`: auxiliary left-center absorption step
  on a finite Taylor algebra for a left-total subalgebra relation into an absorption-free algebra
  [Barto and Kozik][BartoKozik2012], Section 2.2.
* `Cslib.Logic.Polymorphism.IdemAlg.subdirect_linked_eq_univ`: every linked subdirect subalgebra
  relation between finite absorption-free Taylor algebras equals `Set.univ`.
* `Cslib.Logic.Polymorphism.IdemAlg.exists_proper_absorbing_of_subdirect_linked`: the Barto–Kozik
  Absorption Theorem for finite idempotent algebras in a common Taylor variety
  [Barto and Kozik][BartoKozik2012], Section 2.2 Theorem 2.11 (forward direction of Section 2.1
  Theorem 2.3; the converse is not formalized).
* `Cslib.Logic.Polymorphism.IdemAlg.not_hasTaylorTerm_iff_exists_projQuotient`: a finite
  idempotent algebra lacks a Taylor term if and only if some finite subpower (concretely `F_2(A)`)
  admits a surjective 2-element projection quotient [Barto and Kozik][BartoKozik2012], Section 1.3
  Theorem 1.2; [Bodirsky][Bodirsky2026], Section 42.3 Corollary 42.16 and Section 49.5 Theorem 49.16
  (cf. [Barto, Krokhin, and Willard][BartoKrokhinWillard2017], Section 4.4 Definition 39 and
  Theorem 40).

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
* [M. Bodirsky, *Graph Homomorphisms and Universal Algebra*][Bodirsky2026]
-/

namespace Cslib.Logic.Polymorphism

open FirstOrder.Language

universe u v

/-! ### Algebra-independent relational powers and linkedness -/

public section

/-- `n`-th relational power of a homogeneous relation `R : SetRel α α` (`Set (α × α)`), with
`relPow R 0 = SetRel.id` and `relPow R (n + 1) = (relPow R n).comp R`. -/
@[expose] def relPow {α : Type u} (R : SetRel α α) : ℕ → SetRel α α
  | 0 => SetRel.id
  | n + 1 => (relPow R n).comp R

theorem inv_relPow {α : Type*} {R : SetRel α α} (hR : R.inv = R) :
    ∀ n : ℕ, (relPow R n).inv = relPow R n
  | 0 => SetRel.inv_id
  | n + 1 => by
    have hcomm : ∀ k, R.comp (relPow R k) = relPow R (k + 1) := by
      intro k; induction k with
      | zero => simp [relPow]
      | succ k ih =>
        change R.comp ((relPow R k).comp R) = (relPow R (k + 1)).comp R
        rw [← SetRel.comp_assoc, ih]
    change ((relPow R n).comp R).inv = relPow R (n + 1)
    rw [SetRel.inv_comp, hR, inv_relPow hR n, hcomm n]

theorem relPow_add {α : Type*} (R : SetRel α α) (m n : ℕ) :
    (relPow R m).comp (relPow R n) = relPow R (m + n) := by
  induction n with
  | zero => simp [relPow]
  | succ n ih =>
    change (relPow R m).comp ((relPow R n).comp R) = (relPow R (m + n)).comp R
    rw [← SetRel.comp_assoc, ih]

theorem relPow_mono_of_refl {α : Type*} {R : SetRel α α} (hrefl : ∀ a, (a, a) ∈ R)
    {m n : ℕ} (hmn : m ≤ n) : relPow R m ⊆ relPow R n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k ih => exact fun p hp => ⟨p.2, ih (Nat.le_add_right m k) hp, hrefl p.2⟩

/-- A binary relation `R ⊆ α × β` is subdirect if both coordinate projections are surjective
[Barto and Kozik][BartoKozik2012]. -/
@[expose] def IsSubdirect {α : Type u} {β : Type v} (R : Set (α × β)) : Prop :=
  (∀ a : α, ∃ b : β, (a, b) ∈ R) ∧ (∀ b : β, ∃ a : α, (a, b) ∈ R)

/-- Subdirectness is preserved by all relational powers `relPow R n`. -/
theorem isSubdirect_relPow {α : Type u} {R : SetRel α α} (hR : IsSubdirect R) (n : ℕ) :
    IsSubdirect (relPow R n) := by
  induction n with
  | zero => exact ⟨fun a => ⟨a, rfl⟩, fun b => ⟨b, rfl⟩⟩
  | succ n ih =>
    exact ⟨fun a => let ⟨b, hab⟩ := ih.1 a; let ⟨c, hbc⟩ := hR.1 b; ⟨c, b, hab, hbc⟩,
      fun c => let ⟨b, hbc⟩ := hR.2 c; let ⟨a, hab⟩ := ih.2 b; ⟨a, b, hab, hbc⟩⟩

/-- For a finite left carrier, linkedness is witnessed by one positive power of `R.comp R.inv`
covering every pair [Barto and Kozik][BartoKozik2012]. On an infinite left carrier this
uniform diameter condition could be stronger than connectivity. -/
@[expose] def IsLinked {α : Type u} {β : Type v} (R : Set (α × β)) : Prop :=
  ∃ d : ℕ, 0 < d ∧ relPow (SetRel.comp R (SetRel.inv R)) d = Set.univ

/-- Left-linkedness equivalence closure of a binary relation `R : SetRel α β`: the reflexive
transitive closure of `R.comp R.inv` [Barto and Kozik][BartoKozik2012]. -/
@[expose] def linkedRel {α : Type u} {β : Type v} (R : SetRel α β) : SetRel α α :=
  {p | ∃ m : ℕ, p ∈ relPow (R.comp R.inv) m}

theorem linkedRel_refl {α : Type u} {β : Type v} (R : SetRel α β) (a : α) :
    (a, a) ∈ linkedRel R :=
  ⟨0, rfl⟩

theorem linkedRel_symm {α : Type u} {β : Type v} {R : SetRel α β} {a b : α}
    (h : (a, b) ∈ linkedRel R) : (b, a) ∈ linkedRel R := by
  obtain ⟨m, hm⟩ := h
  have hrev : (R.comp R.inv).inv = R.comp R.inv := by rw [SetRel.inv_comp, SetRel.inv_inv]
  exact ⟨m, by rwa [← inv_relPow hrev m]⟩

theorem linkedRel_trans {α : Type u} {β : Type v} {R : SetRel α β} {a b c : α}
    (hab : (a, b) ∈ linkedRel R) (hbc : (b, c) ∈ linkedRel R) : (a, c) ∈ linkedRel R := by
  obtain ⟨m, hm⟩ := hab
  obtain ⟨n, hn⟩ := hbc
  exact ⟨m + n, by rw [← relPow_add]; exact ⟨b, hm, hn⟩⟩

/-- On a finite left carrier, a left-total binary relation whose left-linkedness closure is
`Set.univ` is uniformly linked (`IsLinked`). -/
theorem isLinked_of_linkedRel_eq_univ {α : Type u} {β : Type v} [Finite α] {R : SetRel α β}
    (hR1 : ∀ a : α, ∃ b : β, (a, b) ∈ R) (hu : linkedRel R = Set.univ) :
    IsLinked R := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hrefl : ∀ a, (a, a) ∈ R.comp R.inv := fun a => let ⟨b, hb⟩ := hR1 a; ⟨b, hb, hb⟩
  have hall : ∀ p : α × α, ∃ m : ℕ, p ∈ relPow (R.comp R.inv) m := fun p =>
    show p ∈ linkedRel R from hu.symm ▸ trivial
  choose m hm using hall
  exact ⟨max 1 (Finset.univ.sup m), by omega, Set.eq_univ_of_forall fun p =>
    relPow_mono_of_refl hrefl
      ((Finset.le_sup (Finset.mem_univ p)).trans (le_max_right _ _)) (hm p)⟩

/-- If `R : SetRel α β` is `2`-linked on a finite left carrier `α`, admits a common-neighbor
arity-extension step for every `k ≥ 2`, and has no proper nonempty right center, then
`R = Set.univ`. -/
theorem eq_univ_of_two_linked {α : Type u} {β : Type v} [Finite α] {R : SetRel α β}
    (h2 : SetRel.comp R (SetRel.inv R) = Set.univ)
    (hstep : ∀ {k : ℕ}, 2 ≤ k →
      (∀ s : Fin k → α, ∃ b : β, ∀ i, (s i, b) ∈ R) →
      ∀ s : Fin (k + 1) → α, ∃ b : β, ∀ i, (s i, b) ∈ R)
    (hcenter : {b : β | ∀ a : α, (a, b) ∈ R}.Nonempty →
      {b : β | ∀ a : α, (a, b) ∈ R} = Set.univ) :
    R = Set.univ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  by_cases hαEmpty : IsEmpty α
  · ext ⟨a, _⟩; exact hαEmpty.elim a
  have h2_init : ∀ s : Fin 2 → α, ∃ b : β, ∀ i, (s i, b) ∈ R := fun s => by
    have ⟨b, hb0, hb1⟩ : (s 0, s 1) ∈ SetRel.comp R (SetRel.inv R) := by rw [h2]; trivial
    exact ⟨b, fun i => by fin_cases i <;> assumption⟩
  have hfor_all : ∀ d, ∀ s : Fin (2 + d) → α, ∃ b : β, ∀ i, (s i, b) ∈ R := fun d => by
    induction d with
    | zero => exact h2_init
    | succ d ih => exact hstep (Nat.le_add_right 2 d) ih
  have hne : {b : β | ∀ a : α, (a, b) ∈ R}.Nonempty := by
    by_cases hc : Fintype.card α ≤ 1
    · obtain ⟨a₀⟩ := not_isEmpty_iff.mp hαEmpty
      obtain ⟨b₀, hb₀⟩ := h2_init (fun _ => a₀)
      have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp hc
      exact ⟨b₀, fun a => Subsingleton.elim a a₀ ▸ hb₀ 0⟩
    · let e : Fin (2 + (Fintype.card α - 2)) ≃ α :=
        (finCongr (by omega)).trans (Fintype.equivFin α).symm
      obtain ⟨b₀, hb₀⟩ := hfor_all (Fintype.card α - 2) e
      exact ⟨b₀, fun a => by simpa only [Equiv.apply_symm_apply] using hb₀ (e.symm a)⟩
  exact Set.eq_univ_of_forall fun ⟨a, b⟩ => Set.eq_univ_iff_forall.mp (hcenter hne) b a

/-- If `R : SetRel α β` is linked, and `R` together with every subdirect power
`relPow (R.comp R.inv) n` equals `Set.univ` whenever it is `2`-linked, then `R = Set.univ`. -/
theorem eq_univ_of_isLinked {α : Type u} {β : Type v} {R : SetRel α β}
    (hLink : IsLinked R)
    (hR2 : SetRel.comp R (SetRel.inv R) = Set.univ → R = Set.univ)
    (hPow2 : ∀ n : ℕ, IsSubdirect (relPow (SetRel.comp R (SetRel.inv R)) n) →
      (relPow (SetRel.comp R (SetRel.inv R)) n).comp
        (relPow (SetRel.comp R (SetRel.inv R)) n).inv = Set.univ →
      relPow (SetRel.comp R (SetRel.inv R)) n = Set.univ) :
    R = Set.univ := by
  classical
  let RR : SetRel α α := SetRel.comp R (SetRel.inv R)
  have hRRrev : RR.inv = RR := (SetRel.inv_comp R R.inv).trans (by rw [SetRel.inv_inv])
  let d := Nat.find hLink
  have hd_spec : 0 < d ∧ relPow RR d = Set.univ := Nat.find_spec hLink
  have hRRrefl : ∀ a, (a, a) ∈ RR := fun a => by
    have haa : (a, a) ∈ relPow RR ((d - 1) + 1) := by
      rw [Nat.sub_add_cancel hd_spec.1, hd_spec.2]; trivial
    obtain ⟨_, _, b, _, hba⟩ := haa
    exact ⟨b, hba, hba⟩
  by_cases hd1 : d = 1
  · exact hR2 (by simpa only [relPow, hd1, SetRel.id_comp] using hd_spec.2)
  · have hQrefl : ∀ a, (a, a) ∈ relPow RR (d - 1) :=
      fun a => relPow_mono_of_refl hRRrefl (Nat.zero_le _) rfl
    have hQ2 : (relPow RR (d - 1)).comp (relPow RR (d - 1)).inv = Set.univ := by
      rw [inv_relPow hRRrev (d - 1), relPow_add]
      exact Set.eq_univ_of_subset
        (relPow_mono_of_refl hRRrefl (by omega : d ≤ (d - 1) + (d - 1))) hd_spec.2
    have hQuniv := hPow2 (d - 1) ⟨fun a => ⟨a, hQrefl a⟩, fun a => ⟨a, hQrefl a⟩⟩ hQ2
    exact (Nat.find_min hLink (by omega : d - 1 < d) ⟨by omega, hQuniv⟩).elim

/-- If every `k`-tuple (`k ≥ 2`) in `α` has a common right neighbor in `R : SetRel α β`, then a
`(k + 1)`-tuple `s` also has a common right neighbor provided the binary relation on `α` of sharing
a right `R`-neighbor with the prefix `s 0, …, s (k - 2)` has universal left center whenever it is
reflexive and its left center is nonempty. -/
theorem exists_common_neighbor_succ_of_center {α : Type u} {β : Type v} {R : SetRel α β}
    {k : ℕ} (hk : 2 ≤ k) (ih : ∀ t : Fin k → α, ∃ b : β, ∀ i, (t i, b) ∈ R)
    (s : Fin (k + 1) → α)
    (hcenter :
      let E : SetRel α α :=
        {p | ∃ b : β, (∀ i : Fin (k - 1), (s ⟨i.val, by omega⟩, b) ∈ R) ∧
          (p.1, b) ∈ R ∧ (p.2, b) ∈ R}
      (∀ a : α, (a, a) ∈ E) →
      {a : α | ∀ a' : α, (a, a') ∈ E}.Nonempty →
      {a : α | ∀ a' : α, (a, a') ∈ E} = Set.univ) :
    ∃ b : β, ∀ i, (s i, b) ∈ R := by
  have hpre : ∀ a : α, ∃ b : β,
      (∀ i : Fin (k - 1), (s ⟨i.val, by omega⟩, b) ∈ R) ∧ (a, b) ∈ R := fun a => by
    obtain ⟨b, hb⟩ := ih fun i => if i.val < k - 1 then s ⟨i.val, by omega⟩ else a
    exact ⟨b,
      fun i => by simpa only [i.isLt, ↓reduceIte] using hb ⟨i.val, by omega⟩,
      by simpa only [lt_irrefl, ↓reduceIte] using hb ⟨k - 1, by omega⟩⟩
  have huniv := hcenter
    (fun a => let ⟨b, h, ha⟩ := hpre a; ⟨b, h, ha, ha⟩)
    ⟨s ⟨0, by omega⟩, fun a => let ⟨b, h, ha⟩ := hpre a; ⟨b, h, h ⟨0, by omega⟩, ha⟩⟩
  obtain ⟨b, h, hk1, hk2⟩ :=
    Set.eq_univ_iff_forall.mp huniv (s ⟨k - 1, by omega⟩) (s ⟨k, by omega⟩)
  refine ⟨b, fun i => ?_⟩
  by_cases hi : i.val < k - 1
  · exact h ⟨i.val, hi⟩
  · by_cases hi' : i.val = k - 1
    · rwa [show i = ⟨k - 1, by omega⟩ from Fin.ext hi']
    · rwa [show i = ⟨k, by omega⟩ from Fin.ext (show i.val = k by omega)]

end

namespace IdemAlg

/-! ### Relational closure and term absorption definitions -/

public section

/-- Relational composition `SetRel.comp` preserves subalgebras of product `IdemAlg`s. -/
theorem isSubalg_comp {sig : AlgSig} {α β γ : Type*}
    {A : IdemAlg sig α} {B : IdemAlg sig β} {C : IdemAlg sig γ}
    {R : SetRel α β} {S : SetRel β γ}
    (hR : (A.prod B).IsSubalg R) (hS : (B.prod C).IsSubalg S) :
    (A.prod C).IsSubalg (R.comp S) := fun _ f x hx => by
  choose b hbR hbS using hx
  exact ⟨B.op f b, hR.op_mem f (fun i => ((x i).1, b i)) hbR,
    hS.op_mem f (fun i => (b i, (x i).2)) hbS⟩

/-- Relational converse `SetRel.inv` preserves subalgebras of product `IdemAlg`s. -/
theorem isSubalg_inv {sig : AlgSig} {α β : Type*}
    {A : IdemAlg sig α} {B : IdemAlg sig β} {R : SetRel α β}
    (hR : (A.prod B).IsSubalg R) :
    (B.prod A).IsSubalg R.inv :=
  fun _ f x hx => hR.op_mem f (fun i => ((x i).2, (x i).1)) hx

/-- Relational powers `relPow R n` preserve subalgebras of `A.prod A`. -/
theorem isSubalg_relPow {sig : AlgSig} {α : Type*} {A : IdemAlg sig α} {R : SetRel α α}
    (hR : (A.prod A).IsSubalg R) : ∀ n : ℕ, (A.prod A).IsSubalg (relPow R n)
  | 0 => fun _ f _ hx => congrArg (A.op f) (funext hx)
  | n + 1 => isSubalg_comp (isSubalg_relPow hR n) hR

/-- For any left-total subalgebra relation `R : SetRel α β` of `A.prod B`, the left-linkedness
closure `linkedRel R` is a subalgebra of `A.prod A`. -/
theorem isSubalg_linkedRel {sig : AlgSig} {α β : Type*} {A : IdemAlg sig α} {B : IdemAlg sig β}
    {R : SetRel α β} (hR : (A.prod B).IsSubalg R) (hR1 : ∀ a : α, ∃ b : β, (a, b) ∈ R) :
    (A.prod A).IsSubalg (linkedRel R) := fun _ f x hx => by
  classical
  choose m hm using hx
  let N : ℕ := Finset.univ.sup m
  have hrefl : ∀ a, (a, a) ∈ R.comp R.inv := fun a => let ⟨b, hb⟩ := hR1 a; ⟨b, hb, hb⟩
  exact ⟨N, (isSubalg_relPow (isSubalg_comp hR (isSubalg_inv hR)) N).op_mem f x fun i =>
    relPow_mono_of_refl hrefl (Finset.le_sup (Finset.mem_univ i)) (hm i)⟩

/-- `B` absorbs `Q` via the `k`-ary formal term `t` inside `A`: `B` and `Q` are subalgebras of `A`
with `B ⊆ Q`, and evaluating `t` on any tuple from `Q` with at most one entry outside `B` lands in
`B` [Barto and Kozik][BartoKozik2012], Section 2.1 Definition 2.1. -/
@[expose] def IsAbsorbingInBy {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) {k : ℕ}
    (t : sig.toLanguage.Term (Fin k)) (B Q : Set α) : Prop :=
  A.IsSubalg B ∧ A.IsSubalg Q ∧ B ⊆ Q ∧
    ∀ (x : Fin k → α) (j : Fin k), (∀ i, x i ∈ Q) → (∀ i ≠ j, x i ∈ B) → A.eval t x ∈ B

/-- `B` is an absorbing subalgebra of `Q` in `A` (`B ◁ Q`) if some formal term `t` witnesses
`A.IsAbsorbingInBy t B Q` [Barto and Kozik][BartoKozik2012], Definition 2.1. -/
@[expose] def IsAbsorbingIn {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) (B Q : Set α) : Prop :=
  ∃ (k : ℕ) (t : sig.toLanguage.Term (Fin k)), A.IsAbsorbingInBy t B Q

/-- `B` is an absorbing subalgebra of `A` (`B ◁ A`) if `B` absorbs `Set.univ` in `A`. -/
@[expose] def IsAbsorbing {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) (B : Set α) : Prop :=
  A.IsAbsorbingIn B Set.univ

/-- `A` is absorption-free if it has no proper nonempty absorbing subalgebra. -/
@[expose] def IsAbsFree {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) : Prop :=
  ∀ S : Set α, S.Nonempty → S ≠ Set.univ → ¬ A.IsAbsorbing S

/-- `B` is a minimal nonempty absorbing subalgebra of `A`
[Barto and Kozik][BartoKozik2012], Section 2.3 Definition 2.14 (p. 12). -/
@[expose] def IsMinAbs {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) (B : Set α) : Prop :=
  B.Nonempty ∧ A.IsAbsorbing B ∧ ∀ C : Set α, C.Nonempty → C ⊆ B → A.IsAbsorbing C → C = B

/-- Pulling back a `t`-absorbing subalgebra along an algebra homomorphism `f : A → B`. -/
theorem IsAbsorbingInBy.preimage {sig : AlgSig} {α β : Type*}
    {A : IdemAlg sig α} {B : IdemAlg sig β} (f : α → β)
    (hf : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → α),
      f (A.op g x) = B.op g (f ∘ x))
    {k : ℕ} {t : sig.toLanguage.Term (Fin k)} {T : Set β}
    (hT : B.IsAbsorbingInBy t T Set.univ) :
    A.IsAbsorbingInBy t (f ⁻¹' T) Set.univ :=
  ⟨fun n g z hz => by simpa only [Set.mem_preimage, hf] using hT.1 n g (f ∘ z) hz,
    isSubalg_univ _, Set.subset_univ _, fun z j _ hz => by
      simpa only [Set.mem_preimage, map_eval f hf] using hT.2.2.2 (f ∘ z) j (fun _ => trivial) hz⟩

/-- Forward image of a `t`-absorbing subalgebra along a right-total subalgebra relation is
`t`-absorbing in the codomain ([Barto and Kozik][BartoKozik2012], Section 2.2 Lemma 2.5). -/
theorem IsAbsorbingInBy.image_right {sig : AlgSig} {α β : Type*}
    {A : IdemAlg sig α} {B : IdemAlg sig β}
    {R : SetRel α β} (hR : (A.prod B).IsSubalg R) (hR2 : ∀ b : β, ∃ a : α, (a, b) ∈ R)
    {k : ℕ} {t : sig.toLanguage.Term (Fin k)} {C : Set α}
    (hC : A.IsAbsorbingInBy t C Set.univ) :
    B.IsAbsorbingInBy t {b : β | ∃ c ∈ C, (c, b) ∈ R} Set.univ := by
  obtain ⟨hCsub, _, _, hCabs⟩ := hC
  refine ⟨fun _ f y hy => ?_, isSubalg_univ B, Set.subset_univ _, fun y j _ hy => ?_⟩
  · choose c hcC hcR using hy
    exact ⟨A.op f c, hCsub.op_mem f c hcC, hR.op_mem f (fun i => (c i, y i)) hcR⟩
  · let x : Fin k → α := fun i =>
      if h : i = j then (hR2 (y i)).choose else (hy i h).choose
    have hmem : (A.prod B).eval t (fun i => (x i, y i)) ∈ R :=
      hR.eval_mem t fun i => by
        by_cases h : i = j
        · simpa only [x, dite_eq_left h] using (hR2 (y i)).choose_spec
        · simpa only [x, dite_eq_right h] using (hy i h).choose_spec.2
    rw [eval_prod] at hmem
    exact ⟨A.eval t x, hCabs x j (fun _ => trivial) fun i hi => by
      simpa only [x, dite_eq_right hi] using (hy i hi).choose_spec.1, hmem⟩

/-- Forward image of an absorbing subalgebra along a right-total subalgebra relation absorbs the
codomain ([Barto and Kozik][BartoKozik2012], Section 2.2 Lemma 2.5). -/
theorem isAbsorbing_image_right {sig : AlgSig} {α β : Type*}
    {A : IdemAlg sig α} {B : IdemAlg sig β}
    {R : SetRel α β} (hR : (A.prod B).IsSubalg R) (hR2 : ∀ b : β, ∃ a : α, (a, b) ∈ R)
    {C : Set α} (hC : A.IsAbsorbing C) :
    B.IsAbsorbing {b : β | ∃ c ∈ C, (c, b) ∈ R} :=
  let ⟨k, t, ht⟩ := hC; ⟨k, t, ht.image_right hR hR2⟩

/-- The direct product of two absorption-free idempotent algebras is absorption-free. -/
theorem IsAbsFree.prod {sig : AlgSig} {α : Type u} {β : Type v}
    {A : IdemAlg sig α} {B : IdemAlg sig β} (hA : A.IsAbsFree) (hB : B.IsAbsFree) :
    (A.prod B).IsAbsFree :=
  prod_free_of_preimage hA hB
    (fun b₀ ⟨k, t, hS⟩ => ⟨k, t, hS.preimage (fun a => (a, b₀))
      fun _ _ => Prod.ext rfl (B.op_idem _ b₀).symm⟩)
    (fun a₀ ⟨k, t, hS⟩ => ⟨k, t, hS.preimage (fun b => (a₀, b))
      fun _ _ => Prod.ext (A.op_idem _ a₀).symm rfl⟩)

/-- Pulling back a `t`-absorbing subalgebra of `A` along a subalgebra inclusion `S ⊆ α`. -/
theorem IsAbsorbingInBy.preimage_subtype {sig : AlgSig} {α : Type*} {A : IdemAlg sig α}
    {k : ℕ} {t : sig.toLanguage.Term (Fin k)} {B S : Set α}
    (hB : A.IsAbsorbingInBy t B Set.univ) (hS : A.IsSubalg S) :
    hS.subtypeAlg.IsAbsorbingInBy t (Subtype.val ⁻¹' B) Set.univ :=
  hB.preimage Subtype.val (fun _ _ => rfl)

/-- Pushing an absorbing subalgebra `J` of a subalgebra `S` forward along `Subtype.val` shows
that `Subtype.val '' J` absorbs `S` in `A`. -/
theorem IsAbsorbing.image_subtype {sig : AlgSig} {α : Type*} {A : IdemAlg sig α}
    {S : Set α} (hS : A.IsSubalg S) {J : Set S} (hJ : hS.subtypeAlg.IsAbsorbing J) :
    A.IsAbsorbingIn (Subtype.val '' J) S := by
  obtain ⟨k, t, hJsub, _, _, hJabs⟩ := hJ
  refine ⟨k, t, fun n f x hx => ?_, hS, by rintro _ ⟨y, _, rfl⟩; exact y.property,
    fun x j hxS hxJ => ?_⟩
  · choose y hyJ hyx using hx
    exact ⟨hS.subtypeAlg.op f y, hJsub n f y hyJ,
      by simpa only [IsSubalg.subtypeAlg_op_val, Function.comp_def] using
        congrArg (A.op f) (funext hyx)⟩
  · let y : Fin k → S := fun i => ⟨x i, hxS i⟩
    refine ⟨hS.subtypeAlg.eval t y, hJabs y j (fun _ => trivial) fun i hi => ?_,
      hS.subtypeAlg_eval_val t y⟩
    obtain ⟨z, hzJ, hzx⟩ := hxJ i hi
    rwa [show y i = z from Subtype.ext hzx.symm]

/-- Every finite indexed direct product `IdemAlg.pi B` of absorption-free idempotent algebras is
absorption-free. -/
theorem IsAbsFree.pi {sig : AlgSig} {r : ℕ} {β : Fin r → Type u}
    {B : ∀ i, IdemAlg sig (β i)} (hB : ∀ i, (B i).IsAbsFree) :
    (IdemAlg.pi B).IsAbsFree :=
  pi_free_of_hom_preimage (fun C S => C.IsAbsorbing S)
    (fun f hf ⟨k, t, hT⟩ => ⟨k, t, hT.preimage f hf⟩) hB

/-- Every finite direct power `A.pow m` of an absorption-free idempotent algebra is
absorption-free. -/
theorem IsAbsFree.pow {sig : AlgSig} {α : Type u} {A : IdemAlg sig α}
    (hA : A.IsAbsFree) (m : ℕ) : (A.pow m).IsAbsFree :=
  IsAbsFree.pi fun _ : Fin m => hA

/-- Absorption-freeness descends along every surjective `IdemAlg` homomorphism. -/
theorem isAbsFree_of_surjHom {sig : AlgSig} {γ δ : Type*}
    {A : IdemAlg sig γ} {B : IdemAlg sig δ} (f : γ → δ)
    (hf : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → γ),
      f (A.op g x) = B.op g (f ∘ x))
    (hsurj : Function.Surjective f) (hA : A.IsAbsFree) :
    B.IsAbsFree := by
  rintro S ⟨b, hb⟩ hSneU ⟨k, t, hT⟩
  obtain ⟨a, rfl⟩ := hsurj b
  refine hA (f ⁻¹' S) ⟨a, hb⟩ (fun hU => hSneU (Set.eq_univ_of_forall fun y => ?_))
    ⟨k, t, hT.preimage f hf⟩
  obtain ⟨x, rfl⟩ := hsurj y
  exact Set.eq_univ_iff_forall.mp hU x

/-- Every finite indexed direct product of idempotent algebras admitting Taylor terms admits a
Taylor term (transporting `HasTaylorTerm.pi` along `Finite.equivFin`). -/
theorem hasTaylorTerm_pi_of_finite {sig : AlgSig} {ι : Type u} [Finite ι]
    {α : ι → Type v} (A : ∀ i, IdemAlg sig (α i)) (ht : ∀ i, (A i).HasTaylorTerm) :
    (IdemAlg.pi A).HasTaylorTerm := by
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨k, t, hT⟩ := HasTaylorTerm.pi (fun j => ht (e.symm j))
  refine ⟨k, t, fun c => ?_⟩
  obtain ⟨u, v, huv, heq⟩ := hT c
  refine ⟨u, v, huv, fun x y => funext fun i => ?_⟩
  obtain ⟨s, rfl⟩ := e.symm.surjective i
  have h := congrFun (heq (fun j => x (e.symm j)) (fun j => y (e.symm j))) s
  simpa only [IdemAlg.eval_pi, apply_ite (fun f : ∀ j, α j => f (e.symm s)),
    apply_ite (fun f : ∀ j, α (e.symm j) => f s)] using h

/-- Binary intersection of subsets absorbed in `Q` by the same term `t`. -/
theorem IsAbsorbingInBy.inter {sig : AlgSig} {α : Type*} {A : IdemAlg sig α} {k : ℕ}
    {t : sig.toLanguage.Term (Fin k)} {B₁ B₂ Q : Set α}
    (h₁ : A.IsAbsorbingInBy t B₁ Q) (h₂ : A.IsAbsorbingInBy t B₂ Q) :
    A.IsAbsorbingInBy t (B₁ ∩ B₂) Q :=
  ⟨h₁.1.inter h₂.1, h₁.2.1, Set.inter_subset_left.trans h₁.2.2.1,
    fun x j hxQ hxB => ⟨h₁.2.2.2 x j hxQ (fun i hi => (hxB i hi).1),
      h₂.2.2.2 x j hxQ (fun i hi => (hxB i hi).2)⟩⟩

/-- Nonempty indexed intersection of subsets absorbed in `Q` by the same term `t`. -/
theorem isAbsorbingInBy_iInter {sig : AlgSig} {α : Type*} {ι : Sort*} {A : IdemAlg sig α}
    {k : ℕ} {t : sig.toLanguage.Term (Fin k)} {B : ι → Set α} {Q : Set α}
    (hB : ∀ i, A.IsAbsorbingInBy t (B i) Q) (hne : Nonempty ι) :
    A.IsAbsorbingInBy t (⋂ i, B i) Q := by
  obtain ⟨i₀⟩ := hne
  exact ⟨isSubalg_iInter fun i => (hB i).1, (hB i₀).2.1,
    (Set.iInter_subset B i₀).trans (hB i₀).2.2.1,
    fun x j hxQ hxB => Set.mem_iInter.mpr fun i =>
      (hB i).2.2.2 x j hxQ fun l hl => Set.mem_iInter.mp (hxB l hl) i⟩

/-- Explicit star-composition witness for transitivity of absorption
[Barto and Kozik][BartoKozik2012], Section 2.2 Proposition 2.4. -/
theorem IsAbsorbingInBy.star_trans {sig : AlgSig} {α : Type*} {A : IdemAlg sig α}
    {m n : ℕ} {s : sig.toLanguage.Term (Fin m)} {t : sig.toLanguage.Term (Fin n)} {C B Q : Set α}
    (hCB : A.IsAbsorbingInBy s C B) (hBQ : A.IsAbsorbingInBy t B Q) :
    A.IsAbsorbingInBy (star s t) C Q := by
  refine ⟨hCB.1, hBQ.2.1, hCB.2.2.1.trans hBQ.2.2.1, fun x j hxQ hxC => ?_⟩
  rw [eval_star]
  obtain ⟨⟨a₀, b₀⟩, rfl⟩ := finProdFinEquiv.surjective j
  refine hCB.2.2.2 _ a₀ (fun a => hBQ.2.2.2 _ b₀ (fun b => hxQ _) fun b hb => ?_)
    fun a ha => hCB.1.eval_mem t fun b => ?_
  · exact hCB.2.2.1 (hxC _ fun h => hb (congrArg Prod.snd (finProdFinEquiv.injective h)))
  · exact hxC _ fun h => ha (congrArg Prod.fst (finProdFinEquiv.injective h))

/-- Explicit star-composition witness for binary intersection of absorbing subalgebras
[Barto and Kozik][BartoKozik2012], Section 2.2 Proposition 2.4. -/
theorem IsAbsorbingInBy.star_inter {sig : AlgSig} {α : Type*} {A : IdemAlg sig α}
    {m n : ℕ} {s : sig.toLanguage.Term (Fin m)} {t : sig.toLanguage.Term (Fin n)}
    {B₁ B₂ Q : Set α} (h₁ : A.IsAbsorbingInBy s B₁ Q) (h₂ : A.IsAbsorbingInBy t B₂ Q) :
    A.IsAbsorbingInBy (star s t) (B₁ ∩ B₂) Q := by
  refine ⟨h₁.1.inter h₂.1, h₁.2.1, Set.inter_subset_left.trans h₁.2.2.1, fun x j hxQ hxB => ?_⟩
  rw [eval_star]
  obtain ⟨⟨a₀, b₀⟩, rfl⟩ := finProdFinEquiv.surjective j
  refine ⟨h₁.2.2.2 _ a₀ (fun a => h₁.2.1.eval_mem t fun b => hxQ _) fun a ha =>
    h₁.1.eval_mem t fun b =>
      (hxB _ fun h => ha (congrArg Prod.fst (finProdFinEquiv.injective h))).1,
    h₂.1.eval_mem s fun a => h₂.2.2.2 _ b₀ (fun b => hxQ _) fun b hb =>
      (hxB _ fun h => hb (congrArg Prod.snd (finProdFinEquiv.injective h))).2⟩

/-- **Transitivity of absorption** ([Barto and Kozik][BartoKozik2012], Section 2.2
Proposition 2.4): if `C` absorbs `B` and `B` absorbs `Q` in `A`, then `C` absorbs `Q` in `A`. -/
theorem isAbsorbingIn_trans {sig : AlgSig} {α : Type*} {A : IdemAlg sig α}
    {C B Q : Set α} (hCB : A.IsAbsorbingIn C B) (hBQ : A.IsAbsorbingIn B Q) :
    A.IsAbsorbingIn C Q := by
  obtain ⟨_, s, hs⟩ := hCB
  obtain ⟨_, t, ht⟩ := hBQ
  exact ⟨_, star s t, hs.star_trans ht⟩

/-- On a nonempty absorption-free algebra, `Set.univ` is minimal nonempty absorbing. -/
theorem isMinAbs_univ_of_isAbsFree {sig : AlgSig} {α : Type*} [Nonempty α]
    {A : IdemAlg sig α} (hA : A.IsAbsFree) : A.IsMinAbs Set.univ :=
  ⟨Set.univ_nonempty, ⟨1, .var 0, isSubalg_univ A, isSubalg_univ A, Set.Subset.rfl,
      fun _ _ _ _ => trivial⟩,
    fun C hCne _ hCabs => by_contra fun hneU => hA C hCne hneU hCabs⟩

/-- Pushing a minimal nonempty absorbing subalgebra forward along an absorbing subalgebra `S ◁ A`
yields a minimal nonempty absorbing subalgebra of `A`. -/
theorem IsMinAbs.image_subtype {sig : AlgSig} {α : Type*} {A : IdemAlg sig α} {S : Set α}
    (hS : A.IsSubalg S) (hSabs : A.IsAbsorbing S) {J : Set S}
    (hJ : hS.subtypeAlg.IsMinAbs J) : A.IsMinAbs (Subtype.val '' J) := by
  obtain ⟨⟨x₀, hx₀⟩, hJabs, hJmin⟩ := hJ
  refine ⟨⟨x₀.val, x₀, hx₀, rfl⟩, isAbsorbingIn_trans (hJabs.image_subtype hS) hSabs,
    fun C hCne hCJ hCabs => ?_⟩
  obtain ⟨c₀, hc₀⟩ := hCne
  obtain ⟨⟨_, _⟩, _, hc₀'⟩ := hCJ hc₀
  obtain ⟨m, s, hCs⟩ := hCabs
  have hpre_eq : Subtype.val ⁻¹' C = J := hJmin (Subtype.val ⁻¹' C) ⟨⟨c₀, hc₀' ▸ ‹_›⟩, hc₀⟩
    (fun y hy => let ⟨z, hzJ, hzy⟩ := hCJ hy; (Subtype.ext hzy : z = y) ▸ hzJ)
    ⟨m, s, hCs.preimage_subtype hS⟩
  exact Set.Subset.antisymm hCJ fun _ ⟨y, hyJ, hy⟩ => hy ▸
    Set.mem_preimage.mp (hpre_eq.symm ▸ hyJ)

/-- **Intersection of absorbing subalgebras** ([Barto and Kozik][BartoKozik2012], Section 2.2
Proposition 2.4): if `B₁` and `B₂` both absorb `Q` in `A`, then `B₁ ∩ B₂` absorbs `Q` in `A`. -/
theorem isAbsorbingIn_inter {sig : AlgSig} {α : Type*} {A : IdemAlg sig α}
    {B₁ B₂ Q : Set α} (h₁ : A.IsAbsorbingIn B₁ Q) (h₂ : A.IsAbsorbingIn B₂ Q) :
    A.IsAbsorbingIn (B₁ ∩ B₂) Q := by
  obtain ⟨m, s, hs⟩ := h₁
  obtain ⟨n, t, ht⟩ := h₂
  exact ⟨m * n, star s t, hs.star_inter ht⟩

/-! ### Internal Taylor center absorption machinery -/

/-- Right fiber `{b | (a, b) ∈ R}` of a binary relation `R ⊆ α × β` over `a`. -/
private def fiber {α β : Type*} (R : Set (α × β)) (a : α) : Set β :=
  {b | (a, b) ∈ R}

/-- Upper fiber cone `{x | fiber R a ⊆ fiber R x}` of elements whose fiber contains `fiber R a`. -/
private def upperFiber {α β : Type*} (R : Set (α × β)) (a : α) : Set α :=
  {x | fiber R a ⊆ fiber R x}

/-- Lower fiber cone `{x | fiber R x ⊆ fiber R a}` of elements whose fiber is contained in
`fiber R a`. -/
private def lowerFiber {α β : Type*} (R : Set (α × β)) (a : α) : Set α :=
  {x | fiber R x ⊆ fiber R a}

/-- Left center `{a | ∀ b, (a, b) ∈ R}` of a binary relation `R ⊆ α × β`. -/
private def leftCenter {α β : Type*} (R : Set (α × β)) : Set α :=
  {a | ∀ b, (a, b) ∈ R}

/-- Binary term obtained from an `m`-ary term `t` by substituting `.var 0` on `true` coordinates
of `u` and `.var 1` on `false` coordinates of `u`. -/
private def binTermOfMask {sig : AlgSig} {m : ℕ} (t : sig.toLanguage.Term (Fin m))
    (u : Fin m → Bool) : sig.toLanguage.Term (Fin 2) :=
  t.subst fun j => if u j then .var 0 else .var 1

private theorem isSubalg_fiber {sig : AlgSig} {α β : Type*} {A : IdemAlg sig α} {B : IdemAlg sig β}
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R) (a : α) :
    B.IsSubalg (fiber R a) := fun n f x hx => by
  simpa only [fiber, Set.mem_ofPred_eq, prod_op, Function.comp_def, A.op_idem] using
    hR n f (fun i => (a, x i)) hx

private theorem isSubalg_upperFiber {sig : AlgSig} {α β : Type*} {A : IdemAlg sig α}
    {B : IdemAlg sig β} {R : Set (α × β)} (hR : (A.prod B).IsSubalg R) (a : α) :
    A.IsSubalg (upperFiber R a) := fun n f x hx b hb => by
  simpa only [fiber, Set.mem_ofPred_eq, prod_op, Function.comp_def, B.op_idem] using
    hR n f (fun i => (x i, b)) (fun i => hx i hb)

private theorem isSubalg_leftCenter {sig : AlgSig} {α β : Type*} {A : IdemAlg sig α}
    {B : IdemAlg sig β} {R : Set (α × β)} (hR : (A.prod B).IsSubalg R) :
    A.IsSubalg (leftCenter R) := fun n f x hx b => by
  simpa only [prod_op, Function.comp_def, B.op_idem] using
    hR n f (fun i => (x i, b)) (fun i => hx i b)

/-- Restricting an off-diagonal membership condition along `finProdFinEquiv (a₀, b₀)` to rows
`a ≠ a₀` (evaluated under a term `t`) and to entries `b ≠ b₀` inside row `a₀`. -/
private theorem star_offDiag {sig : AlgSig} {α : Type*} {A : IdemAlg sig α} {S : Set α}
    (hS : A.IsSubalg S) {m n : ℕ} (t : sig.toLanguage.Term (Fin n))
    {x : Fin (m * n) → α} {a₀ : Fin m} {b₀ : Fin n}
    (hx : ∀ i ≠ finProdFinEquiv (a₀, b₀), x i ∈ S) :
    (∀ a ≠ a₀, A.eval t (fun b => x (finProdFinEquiv (a, b))) ∈ S) ∧
    (∀ b ≠ b₀, x (finProdFinEquiv (a₀, b)) ∈ S) :=
  ⟨fun _ ha => hS.eval_mem t fun _ =>
      hx _ fun h => ha (congrArg Prod.fst (finProdFinEquiv.injective h)),
    fun _ hb => hx _ fun h => hb (congrArg Prod.snd (finProdFinEquiv.injective h))⟩

/-- Specializing a Taylor term `t` of `A` against an absorption-free `B` yields, for each
`a ∉ leftCenter R`, a binary mask term `binTermOfMask t (u i)` strictly enlarging `fiber R a`
whenever one input is in `upperFiber R a` and the other is in `leftCenter R`. -/
private theorem exists_bin_strict_fiber {sig : AlgSig} {α β : Type*}
    {A : IdemAlg sig α} {B : IdemAlg sig β} (hB : B.IsAbsFree)
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R) (hR1 : ∀ a : α, ∃ b : β, (a, b) ∈ R)
    {m : ℕ} (t : sig.toLanguage.Term (Fin m)) (u v : Fin m → Fin m → Bool)
    (huv : ∀ i, u i i ≠ v i i)
    (heq : ∀ i (x y : α),
      A.eval t (fun j => if u i j then x else y) = A.eval t (fun j => if v i j then x else y))
    {a : α} (ha : a ∉ leftCenter R) :
    ∃ i : Fin m, ∀ (y : Fin 2 → α) (k : Fin 2),
      y k ∈ upperFiber R a → (∀ r ≠ k, y r ∈ leftCenter R) →
      fiber R a ⊂ fiber R (A.eval (binTermOfMask t (u i)) y) := by
  have hfa : ¬ ∀ (z : Fin m → β) (i : Fin m),
      (∀ j, z j ∈ Set.univ) → (∀ j ≠ i, z j ∈ fiber R a) → B.eval t z ∈ fiber R a :=
    fun h => hB (fiber R a) (hR1 a) (fun e => ha fun b => Set.eq_univ_iff_forall.mp e b)
      ⟨m, t, isSubalg_fiber hR a, isSubalg_univ B, Set.subset_univ _, h⟩
  simp only [not_forall] at hfa
  obtain ⟨z, i, _, hzj, hnot⟩ := hfa
  refine ⟨i, fun y k hyk hy => ?_⟩
  have hrun (w : Fin m → Bool) (hwi : w i = (k == 1)) :
      fiber R a ⊂ fiber R (A.eval t fun j => if w j then y 0 else y 1) := by
    have hyu : ∀ r, y r ∈ upperFiber R a := fun r =>
      if h : r = k then h ▸ hyk else fun _ _ => hy r h _
    refine ⟨(isSubalg_upperFiber hR a).eval_mem t fun j => by split_ifs <;> exact hyu _,
      fun hsub => hnot (hsub ?_)⟩
    have hm := hR.eval_mem t (x := fun j => (if w j then y 0 else y 1, z j)) fun j => by
      by_cases hji : j = i
      · subst hji
        fin_cases k
        · simpa [hwi] using hy 1 (by decide) (z j)
        · simpa [hwi] using hy 0 (by decide) (z j)
      · exact (by split_ifs <;> exact hyu _ : _ ∈ upperFiber R a) (hzj j hji)
    rwa [eval_prod] at hm
  have hm : A.eval (binTermOfMask t (u i)) y = A.eval t fun j => if u i j then y 0 else y 1 := by
    let : sig.toLanguage.Structure α := A.toStructure
    simp only [binTermOfMask, eval, Term.realize_subst, apply_ite (Term.realize y),
      Term.realize_var]
  rw [hm]
  by_cases h : u i i = (k == 1)
  · exact hrun (u i) h
  · rw [heq i]
    exact hrun (v i) ((by decide : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c) _ _ _ (huv i) h)

/-- Star-folding a list of binary terms strictly enlarges `fiber R a` whenever at least one term in
the list strictly enlarges `fiber R a` against `leftCenter R`. -/
private theorem starFold_strict_fiber {sig : AlgSig} {α β : Type*}
    {A : IdemAlg sig α} {B : IdemAlg sig β} {R : Set (α × β)} (hR : (A.prod B).IsSubalg R)
    {k : ℕ} (l : List (sig.toLanguage.Term (Fin k))) {a : α}
    (hp : ∃ p ∈ l, ∀ (y : Fin k → α) (u₀ : Fin k),
      y u₀ ∈ upperFiber R a → (∀ u ≠ u₀, y u ∈ leftCenter R) → fiber R a ⊂ fiber R (A.eval p y))
    (x : Fin (starFoldArity l) → α) (j : Fin (starFoldArity l))
    (hj : x j ∈ upperFiber R a) (hx : ∀ i ≠ j, x i ∈ leftCenter R) :
    fiber R a ⊂ fiber R (A.eval (starFold l) x) := by
  induction l with
  | nil => exact (List.not_mem_nil hp.choose_spec.1).elim
  | cons q ps ih =>
    obtain ⟨⟨u₀, b₀⟩, rfl⟩ := finProdFinEquiv.surjective j
    obtain ⟨hy_lc, hx_snd⟩ := star_offDiag (isSubalg_leftCenter hR) (starFold ps) hx
    rw [eval_starFold_cons]
    obtain ⟨p, hp_mem, hp_prop⟩ := hp
    rcases List.mem_cons.mp hp_mem with rfl | hps
    · exact hp_prop _ u₀ ((isSubalg_upperFiber hR a).eval_mem _ fun b =>
        if hb : b = b₀ then hb ▸ hj else fun _ _ => hx_snd b hb _) hy_lc
    · exact ssubset_of_ssubset_of_subset (ih ⟨p, hps, hp_prop⟩ _ b₀ hj hx_snd) <|
        (isSubalg_upperFiber hR _).eval_mem q fun u =>
          if hu : u = u₀ then hu ▸ Set.Subset.rfl else fun d _ => hy_lc u hu d

/-- Iterating a fiber-enlarging term `G` via `starPow` `n` times either lands in `leftCenter R` or
increases `(lowerFiber R (x j)).ncard` by at least `n`. -/
private theorem starPow_card_fiber {sig : AlgSig} {α β : Type*} [Finite α]
    {A : IdemAlg sig α} {B : IdemAlg sig β} {R : Set (α × β)} (hR : (A.prod B).IsSubalg R)
    {K : ℕ} (G : sig.toLanguage.Term (Fin K))
    (hG : ∀ a, a ∉ leftCenter R → ∀ (y : Fin K → α) (b : Fin K),
      y b = a → (∀ r ≠ b, y r ∈ leftCenter R) → fiber R a ⊂ fiber R (A.eval G y))
    (n : ℕ) (x : Fin (starPowArity K n) → α) (j : Fin (starPowArity K n))
    (hx : ∀ i ≠ j, x i ∈ leftCenter R) :
    A.eval (starPow G n) x ∈ leftCenter R ∨
      (lowerFiber R (x j)).ncard + n ≤ (lowerFiber R (A.eval (starPow G n) x)).ncard := by
  induction n with
  | zero => exact Or.inr (by rw [Fin.eq_zero j, Nat.add_zero]; exact le_rfl)
  | succ n ih =>
    obtain ⟨⟨r₀, c₀⟩, rfl⟩ := finProdFinEquiv.surjective j
    let y : Fin K → α := fun r => A.eval (starPow G n) fun c => x (finProdFinEquiv (r, c))
    obtain ⟨hy_ne, hc₀⟩ := star_offDiag (isSubalg_leftCenter hR) (starPow G n) hx
    rw [eval_starPow_succ]
    by_cases hy₀ : y r₀ ∈ leftCenter R
    · exact Or.inl ((isSubalg_leftCenter hR).eval_mem G fun r =>
        if hr : r = r₀ then hr ▸ hy₀ else hy_ne r hr)
    · have hcard := (ih _ c₀ hc₀).resolve_left hy₀
      have hst := hG (y r₀) hy₀ y r₀ rfl hy_ne
      have hlt : (lowerFiber R (y r₀)).ncard < (lowerFiber R (A.eval G y)).ncard :=
        Set.ncard_lt_ncard ⟨fun _ hw => hw.trans hst.1, fun h => hst.2 (h Set.Subset.rfl)⟩
          (Set.toFinite _)
      exact Or.inr (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hcard hlt))

/-! ### Left-center absorption step and Barto–Kozik Absorption Theorem -/

/-- Auxiliary left-center absorption step ([Barto and Kozik][BartoKozik2012], Section 2.2): if `A`
is finite and admits a Taylor term, `B` is absorption-free, and `R ⊆ α × β` is a subalgebra of
`A.prod B` with total left projection, then the left center `{a | ∀ b, (a, b) ∈ R}` absorbs `A`. -/
theorem left_center_isAbsorbing {sig : AlgSig} {α β : Type*} [Finite α]
    {A : IdemAlg sig α} {B : IdemAlg sig β}
    (htA : A.HasTaylorTerm) (hB : B.IsAbsFree)
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R) (hR1 : ∀ a : α, ∃ b : β, (a, b) ∈ R) :
    A.IsAbsorbing {a : α | ∀ b : β, (a, b) ∈ R} := by
  obtain ⟨m, t, ht⟩ := htA
  choose u v huv heq using ht
  let l : List (sig.toLanguage.Term (Fin 2)) := List.ofFn fun i : Fin m => binTermOfMask t (u i)
  have hG : ∀ a, a ∉ leftCenter R → ∀ (y : Fin (starFoldArity l) → α) (b : Fin (starFoldArity l)),
      y b = a → (∀ r ≠ b, y r ∈ leftCenter R) → fiber R a ⊂ fiber R (A.eval (starFold l) y) := by
    intro a ha y b hyb hy
    obtain ⟨i, hi⟩ := exists_bin_strict_fiber hB hR hR1 t u v huv heq ha
    exact starFold_strict_fiber hR l ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hi⟩
      y b (hyb ▸ Set.Subset.rfl) hy
  let n := Nat.card α + 1
  refine ⟨starPowArity (starFoldArity l) n, starPow (starFold l) n, isSubalg_leftCenter hR,
    isSubalg_univ A, Set.subset_univ _, fun x j _ hx =>
      (starPow_card_fiber hR (starFold l) hG n x j hx).resolve_right fun hcard => ?_⟩
  have hle : (lowerFiber R (A.eval (starPow (starFold l) n) x)).ncard ≤ Nat.card α := by
    simpa only [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  omega

/-- Every `2`-linked subdirect subalgebra relation `R ⊆ α × β` equals `Set.univ` whenever every
nonempty left center of a left-total subalgebra relation into `A` (from `A` or `B`) equals
`Set.univ`. -/
private theorem eq_univ_of_two_linked_leftCenter {sig : AlgSig}
    {α β : Type*} [Finite α]
    {A : IdemAlg sig α} {B : IdemAlg sig β}
    (hLCA : ∀ {Q : Set (α × α)}, (A.prod A).IsSubalg Q → (∀ a, ∃ a', (a, a') ∈ Q) →
      {a | ∀ a', (a, a') ∈ Q}.Nonempty → {a | ∀ a', (a, a') ∈ Q} = Set.univ)
    (hLCB : ∀ {Q : Set (β × α)}, (B.prod A).IsSubalg Q → (∀ b, ∃ a, (b, a) ∈ Q) →
      {b | ∀ a, (b, a) ∈ Q}.Nonempty → {b | ∀ a, (b, a) ∈ Q} = Set.univ)
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R) (hsub : IsSubdirect R)
    (h2 : SetRel.comp R (SetRel.inv R) = Set.univ) :
    R = Set.univ :=
  eq_univ_of_two_linked h2
    (fun hk ih s => exists_common_neighbor_succ_of_center hk ih s fun hrefl hne =>
      hLCA (fun _ f x hx => by
        choose b hbs hb1 hb2 using hx
        refine ⟨B.op f b, fun i => ?_,
          hR.op_mem f (fun j => ((x j).1, b j)) hb1, hR.op_mem f (fun j => ((x j).2, b j)) hb2⟩
        have hm := hR.op_mem f (fun j => (s ⟨i.val, by omega⟩, b j)) fun j => hbs j i
        simpa only [prod_op, Function.comp_def, A.op_idem] using hm)
        (fun a => ⟨a, hrefl a⟩) hne)
    (hLCB (isSubalg_inv hR) hsub.2)

/-- Abstract linked-subdirect collapse: if every nonempty left center of a left-total subalgebra
relation into `A` (from `A` or `B`) equals `Set.univ`, then every linked subdirect subalgebra
relation `R ⊆ α × β` equals `Set.univ`. -/
theorem subdirect_linked_eq_univ_of_leftCenter {sig : AlgSig}
    {α β : Type*} [Finite α]
    {A : IdemAlg sig α} {B : IdemAlg sig β}
    (hLCA : ∀ {Q : Set (α × α)}, (A.prod A).IsSubalg Q → (∀ a, ∃ a', (a, a') ∈ Q) →
      {a | ∀ a', (a, a') ∈ Q}.Nonempty → {a | ∀ a', (a, a') ∈ Q} = Set.univ)
    (hLCB : ∀ {Q : Set (β × α)}, (B.prod A).IsSubalg Q → (∀ b, ∃ a, (b, a) ∈ Q) →
      {b | ∀ a, (b, a) ∈ Q}.Nonempty → {b | ∀ a, (b, a) ∈ Q} = Set.univ)
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R)
    (hsub : IsSubdirect R) (hlink : IsLinked R) :
    R = Set.univ :=
  eq_univ_of_isLinked hlink (eq_univ_of_two_linked_leftCenter hLCA hLCB hR hsub)
    fun n => eq_univ_of_two_linked_leftCenter hLCA hLCA
      (isSubalg_relPow (isSubalg_comp hR (isSubalg_inv hR)) n)

/-- Contrapositive form of the Barto–Kozik Absorption Theorem: every linked subdirect subalgebra
relation between finite absorption-free Taylor algebras equals `Set.univ`
[Barto and Kozik][BartoKozik2012], Section 2.2 Theorem 2.11 (forward direction of Section 2.1
Theorem 2.3; the converse is not formalized). -/
theorem subdirect_linked_eq_univ {sig : AlgSig} {α β : Type*} [Finite α] [Finite β]
    {A : IdemAlg sig α} {B : IdemAlg sig β}
    (htA : A.HasTaylorTerm) (htB : B.HasTaylorTerm)
    (hA : A.IsAbsFree) (hB : B.IsAbsFree)
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R)
    (hsub : IsSubdirect R) (hlink : IsLinked R) :
    R = Set.univ :=
  subdirect_linked_eq_univ_of_leftCenter
    (fun hQ hQ1 hne => by_contra fun hneU => hA _ hne hneU (left_center_isAbsorbing htA hA hQ hQ1))
    (fun hQ hQ1 hne => by_contra fun hneU => hB _ hne hneU (left_center_isAbsorbing htB hA hQ hQ1))
    hR hsub hlink

/-- **Barto–Kozik Absorption Theorem** ([Barto and Kozik][BartoKozik2012], Section 2.2 Theorem 2.11
(forward direction of Section 2.1 Theorem 2.3; the converse is not formalized)): if `A` and `B` are
finite idempotent algebras in a common Taylor variety (witnessed by `(A.prod B).HasTaylorTerm`) and
`R` is a proper subdirect linked subalgebra of `A.prod B`, then either `A` or `B` has a proper
nonempty absorbing subalgebra. -/
theorem exists_proper_absorbing_of_subdirect_linked {sig : AlgSig}
    {α : Type*} {β : Type*} [Finite α] [Finite β]
    (A : IdemAlg sig α) (B : IdemAlg sig β)
    (ht : (A.prod B).HasTaylorTerm)
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R)
    (hsub : IsSubdirect R) (hlink : IsLinked R) (hne : R ≠ Set.univ) :
    (∃ S : Set α, S.Nonempty ∧ S ≠ Set.univ ∧ A.IsAbsorbing S) ∨
    (∃ T : Set β, T.Nonempty ∧ T ≠ Set.univ ∧ B.IsAbsorbing T) := by
  by_contra h
  obtain ⟨⟨a, b⟩, _⟩ := not_forall.mp (mt Set.eq_univ_of_forall hne)
  have : Nonempty α := ⟨a⟩
  have : Nonempty β := ⟨b⟩
  have hA : A.IsAbsFree := fun S hSn hSu hSa => h (Or.inl ⟨S, hSn, hSu, hSa⟩)
  have hB : B.IsAbsFree := fun T hTn hTu hTa => h (Or.inr ⟨T, hTn, hTu, hTa⟩)
  exact hne (subdirect_linked_eq_univ ht.of_prod_left ht.of_prod_right hA hB hR hsub hlink)

/-- **Taylor Term Characterization** ([Barto and Kozik][BartoKozik2012], Section 1.3 Theorem 1.2;
[Bodirsky][Bodirsky2026], Section 42.3 Corollary 42.16 and Section 49.5 Theorem 49.16; cf.
[Barto, Krokhin, and Willard][BartoKrokhinWillard2017], Section 4.4 Definition 39 and Theorem 40):
a finite idempotent algebra `A` fails to admit a Taylor term if and only if some finite subpower of
`A` (concretely the 2-generated free algebra `F_2(A)`) admits a surjective 2-element projection
quotient `AlgProjQuotient A`. -/
theorem not_hasTaylorTerm_iff_exists_projQuotient {sig : AlgSig} {α : Type*} [Finite α]
    (A : IdemAlg sig α) :
    ¬ A.HasTaylorTerm ↔ Nonempty (AlgProjQuotient A) := by
  exact ⟨exists_projQuotient_of_not_hasTaylorTerm A, not_hasTaylorTerm_of_projQuotient⟩

/-! ### Non-vacuity and boundary witnesses -/

/-- Non-vacuity witness for `IsAbsorbing` and `exists_proper_absorbing_of_subdirect_linked`: on
the 2-element Boolean semilattice `(Bool, &&)`, `{false}` is a proper nonempty absorbing
subalgebra, and `R = {(false, false), (false, true), (true, false)}` is a proper subdirect linked
subalgebra of `semilat.prod semilat` (with `(semilat.prod semilat).HasTaylorTerm`). -/
private example :
    let binSig : AlgSig.{0} :=
      ⟨⟨fun n => match n with | 2 => Unit | _ => PEmpty, fun _ => Empty⟩,
        fun _ => ⟨fun r => r.elim⟩, ⟨fun f => f.elim⟩⟩
    let semilat : IdemAlg binSig Bool :=
      ⟨fun {n} f x => match n, f with
          | 2, () => x ⟨0, Nat.zero_lt_two⟩ && x ⟨1, Nat.one_lt_two⟩,
        fun {n} f a => match n, f with | 2, () => Bool.and_self a⟩
    let R : Set (Bool × Bool) := {p | p.1 = false ∨ p.2 = false}
    (semilat.prod semilat).HasTaylorTerm ∧
      (semilat.prod semilat).IsSubalg R ∧
      IsSubdirect R ∧
      IsLinked R ∧
      R ≠ Set.univ ∧
      semilat.IsAbsorbing {false} := by
  intro binSig semilat R
  let f₂ : binSig.toLanguage.Functions 2 := ()
  refine ⟨⟨2, f₂.term, fun i => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨![true, false], ![false, true], by fin_cases i <;> decide, fun x y =>
      Prod.ext (Bool.and_comm x.1 y.1) (Bool.and_comm x.2 y.2)⟩
  · intro n f x hx
    match n, f with
    | 2, () =>
      rcases hx ⟨0, Nat.zero_lt_two⟩ with h0 | h0
      · exact Or.inl (by simp only [prod_op, semilat, Function.comp_apply, h0, Bool.false_and])
      · exact Or.inr (by simp only [prod_op, semilat, Function.comp_apply, h0, Bool.false_and])
  · exact ⟨fun _ => ⟨false, Or.inr rfl⟩, fun _ => ⟨false, Or.inl rfl⟩⟩
  · refine ⟨1, Nat.zero_lt_one, Set.eq_univ_of_forall fun p => ?_⟩
    exact ⟨p.1, rfl, ⟨false, Or.inr rfl, Or.inr rfl⟩⟩
  · intro hU
    have hmem : (true, true) ∈ R := by rw [hU]; trivial
    rcases hmem with h | h <;> exact Bool.noConfusion h
  · refine ⟨2, f₂.term, isSubalg_singleton semilat false,
      isSubalg_univ semilat, Set.subset_univ _, fun x j _ hx => ?_⟩
    change (x ⟨0, Nat.zero_lt_two⟩ && x ⟨1, Nat.one_lt_two⟩) = false
    fin_cases j
    · rw [hx ⟨1, Nat.one_lt_two⟩ (by decide), Bool.and_false]
    · rw [hx ⟨0, Nat.zero_lt_two⟩ (by decide), Bool.false_and]

end

end IdemAlg

end Cslib.Logic.Polymorphism
