/-
Copyright (c) 2026 Edward Lockhart, Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.Absorption
public import Mathlib.Data.Fintype.Defs

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# Binary Absorption and Center-Edge Acyclicity for Idempotent Algebras

This module defines binary absorbing subalgebras (`IdemAlg.IsBinAbsorbing`) and
binary-absorption-freeness (`IdemAlg.IsBinAbsFree`) for general idempotent algebras `IdemAlg sig α`,
proves homomorphism pullback and binary-product closure (`IdemAlg.IsBinAbsorbing.preimage`,
`IdemAlg.IsBinAbsFree.prod`), and develops the center-edge digraph (`IdemAlg.centerGen`,
`IdemAlg.centerEdge`) together with its acyclicity theorem (`IdemAlg.not_centerEdge_long_path`) for
left centers of left-total subalgebra relations into binary-absorption-free algebras
[Barto and Kozik][BartoKozik2012].

## Main definitions

* `Cslib.Logic.Polymorphism.IdemAlg.IsBinAbsorbing`: binary (`2`-ary) term absorption in `A`.
* `Cslib.Logic.Polymorphism.IdemAlg.IsBinAbsFree`: absence of proper nonempty binary absorbing
  subalgebras.
* `Cslib.Logic.Polymorphism.IdemAlg.centerGen`, `Cslib.Logic.Polymorphism.IdemAlg.centerEdge`:
  generating set `(C ×ˢ C) ∪ (C ×ˢ {a}) ∪ ({a} ×ˢ C)` and directed edge relation on `α \ C`
  witnessing `(a', a') ∈ (A.prod A).Subgen (centerGen C a)`.

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.IsBinAbsorbing.preimage`,
  `Cslib.Logic.Polymorphism.IdemAlg.isBinAbsorbing_image_of_surjHom`: pullback and surjective
  forward image of binary absorbing subalgebras along algebra homomorphisms.
* `Cslib.Logic.Polymorphism.IdemAlg.IsBinAbsFree.of_surjHom`: descent of `IsBinAbsFree` along
  surjective algebra homomorphisms.
* `Cslib.Logic.Polymorphism.IdemAlg.IsBinAbsFree.prod`: closure of `IsBinAbsFree` under binary
  direct products.
* `Cslib.Logic.Polymorphism.IdemAlg.exists_diag_mem_of_isBinAbsorbing_refl`: every nonempty binary
  absorbing subalgebra of a reflexive subalgebra on a finite idempotent algebra meets the
  diagonal.
* `Cslib.Logic.Polymorphism.IdemAlg.not_centerEdge_cycle`,
  `Cslib.Logic.Polymorphism.IdemAlg.not_centerEdge_long_path`: for any subalgebra relation
  `R ⊆ α × β` into a binary-absorption-free algebra `B`, `centerEdge` on the complement of the left
  center admits no nonempty cycle starting at a vertex with nonempty `R`-fiber (and, when `R` is
  left-total on a finite `α`, no walk of length `Fintype.card α`).

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
-/

namespace Cslib.Logic.Polymorphism.IdemAlg

open FirstOrder.Language

universe u v

public section

/-- `B` is a binary absorbing subalgebra of `A` if some binary term witnesses
`A.IsAbsorbingInBy t B Set.univ`. -/
@[expose] def IsBinAbsorbing {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) (B : Set α) : Prop :=
  ∃ t : sig.toLanguage.Term (Fin 2), A.IsAbsorbingInBy t B Set.univ

/-- `A` is binary-absorption-free if it has no proper nonempty binary absorbing subalgebra. -/
@[expose] def IsBinAbsFree {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) : Prop :=
  ∀ B : Set α, B.Nonempty → B ≠ Set.univ → ¬ A.IsBinAbsorbing B

/-- Pulling back a binary absorbing subalgebra along an algebra homomorphism `f : A → B`. -/
theorem IsBinAbsorbing.preimage {sig : AlgSig} {α β : Type*}
    {A : IdemAlg sig α} {B : IdemAlg sig β} (f : α → β)
    (hf : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → α),
      f (A.op g x) = B.op g (f ∘ x))
    {T : Set β} (hT : B.IsBinAbsorbing T) :
    A.IsBinAbsorbing (f ⁻¹' T) :=
  let ⟨t, ht⟩ := hT
  ⟨t, ht.preimage f hf⟩

/-- Forward image of a binary absorbing subalgebra under a surjective algebra homomorphism is
binary absorbing. -/
theorem isBinAbsorbing_image_of_surjHom {sig : AlgSig} {α β : Type*}
    {A : IdemAlg sig α} {B : IdemAlg sig β} (f : α → β)
    (hf : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → α),
      f (A.op g x) = B.op g (f ∘ x))
    (hsurj : Function.Surjective f) {C : Set α} (hC : A.IsBinAbsorbing C) :
    B.IsBinAbsorbing (f '' C) := by
  obtain ⟨t, ht⟩ := hC
  exact ⟨t, ht.image_right (R := {p | f p.1 = p.2})
    (fun _ g x hx => (hf g (Prod.fst ∘ x)).trans (congrArg (B.op g) (funext hx)))
    hsurj⟩

/-- Binary-absorption-freeness descends along every surjective `IdemAlg` homomorphism. -/
theorem IsBinAbsFree.of_surjHom {sig : AlgSig} {α β : Type*}
    {A : IdemAlg sig α} {B : IdemAlg sig β} (f : α → β)
    (hf : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → α),
      f (A.op g x) = B.op g (f ∘ x))
    (hsurj : Function.Surjective f) (hA : A.IsBinAbsFree) :
    B.IsBinAbsFree := fun _ hv hnu hba =>
  hA _ (hv.preimage hsurj)
    (fun hu => hnu (hsurj.preimage_injective (hu.trans Set.preimage_univ.symm)))
    (hba.preimage f hf)

/-- The direct product of two binary-absorption-free idempotent algebras is
binary-absorption-free. -/
theorem IsBinAbsFree.prod {sig : AlgSig} {α : Type u} {β : Type v}
    {A : IdemAlg sig α} {B : IdemAlg sig β} (hA : A.IsBinAbsFree) (hB : B.IsBinAbsFree) :
    (A.prod B).IsBinAbsFree :=
  prod_free_of_preimage hA hB
    (fun b₀ hS => hS.preimage (fun a => (a, b₀)) fun _ _ => Prod.ext rfl (B.op_idem _ b₀).symm)
    (fun a₀ hS => hS.preimage (fun b => (a₀, b)) fun _ _ => Prod.ext (A.op_idem _ a₀).symm rfl)

/-- Every nonempty binary-absorbing subalgebra `Q` of a reflexive subalgebra `P` on a finite
idempotent algebra intersects the diagonal (`∃ a, (a, a) ∈ Q`). -/
theorem exists_diag_mem_of_isBinAbsorbing_refl {sig : AlgSig} {α : Type*} [Finite α]
    (A : IdemAlg sig α) {P Q : SetRel α α}
    (hrefl : ∀ a : α, (a, a) ∈ P) {t : sig.toLanguage.Term (Fin 2)}
    (hQ : (A.prod A).IsAbsorbingInBy t Q P) (hQne : Q.Nonempty) :
    ∃ a : α, (a, a) ∈ Q := by
  induction hn : Nat.card α using Nat.strong_induction_on generalizing α with
  | _ n ih =>
    obtain ⟨⟨a₀, b₀⟩, hab₀⟩ := hQne
    by_cases haa : (a₀, a₀) ∈ Q
    · exact ⟨a₀, haa⟩
    · classical
      have : Fintype α := Fintype.ofFinite α
      let U : Set α := {b | (a₀, b) ∈ Q}
      have hU_sub : A.IsSubalg U := fun _ f x hx => by
        simpa only [U, Set.mem_ofPred_eq, prod_op, Function.comp_def, A.op_idem] using
          hQ.1.op_mem f (fun i => (a₀, x i)) hx
      let ι : U × U → α × α := fun p => (p.1.val, p.2.val)
      have hQ' : (hU_sub.subtypeAlg.prod hU_sub.subtypeAlg).IsAbsorbingInBy t (ι ⁻¹' Q) (ι ⁻¹' P) :=
        ⟨hQ.1.preimage ι fun _ _ => rfl, hQ.2.1.preimage ι fun _ _ => rfl,
          fun _ h => hQ.2.2.1 h, fun x j hxP hxQ => by
            rw [Set.mem_preimage, map_eval (A := hU_sub.subtypeAlg.prod hU_sub.subtypeAlg)
              (B := A.prod A) ι fun _ _ => rfl]
            exact hQ.2.2.2 (ι ∘ x) j hxP hxQ⟩
      have hstep_r : (A.eval t ![a₀, b₀], b₀) ∈ Q := by
        simpa only [eval_prod, show Prod.snd ∘ ![(a₀, b₀), (b₀, b₀)] = fun _ => b₀ from
            funext fun | 0 | 1 => rfl, A.eval_const,
          show Prod.fst ∘ ![(a₀, b₀), (b₀, b₀)] = ![a₀, b₀] from funext fun | 0 | 1 => rfl] using
          hQ.2.2.2 ![(a₀, b₀), (b₀, b₀)] 1 (fun | 0 => hQ.2.2.1 hab₀ | 1 => hrefl b₀)
            (fun | 0 => fun _ => hab₀ | 1 => fun h => (h rfl).elim)
      have hstep_l : (a₀, A.eval t ![a₀, b₀]) ∈ Q := by
        simpa only [eval_prod, show Prod.fst ∘ ![(a₀, a₀), (a₀, b₀)] = fun _ => a₀ from
            funext fun | 0 | 1 => rfl, A.eval_const,
          show Prod.snd ∘ ![(a₀, a₀), (a₀, b₀)] = ![a₀, b₀] from funext fun | 0 | 1 => rfl] using
          hQ.2.2.2 ![(a₀, a₀), (a₀, b₀)] 0 (fun | 0 => hrefl a₀ | 1 => hQ.2.2.1 hab₀)
            (fun | 0 => fun h => (h rfl).elim | 1 => fun _ => hab₀)
      obtain ⟨⟨c, _⟩, hc⟩ := ih (Nat.card U)
        (by rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
            exact Fintype.card_subtype_lt haa)
        hU_sub.subtypeAlg (fun a => hrefl a.val) hQ'
        ⟨(⟨A.eval t ![a₀, b₀], hstep_l⟩, ⟨b₀, hab₀⟩), hstep_r⟩ rfl
      exact ⟨c, hc⟩

/-- Generating set `(C ×ˢ C) ∪ (C ×ˢ {a}) ∪ ({a} ×ˢ C)` for the center-edge digraph on `α \ C`. -/
@[expose] def centerGen {α : Type u} (C : Set α) (a : α) : Set (α × α) :=
  (C ×ˢ C) ∪ (C ×ˢ {a}) ∪ ({a} ×ˢ C)

/-- Directed edge relation on `α \ C` witnessing diagonal generation from `centerGen C a`. -/
@[expose] def centerEdge {sig : AlgSig} {α : Type u} (A : IdemAlg sig α) (C : Set α)
    (a a' : α) : Prop :=
  a ∉ C ∧ a' ∉ C ∧ (a', a') ∈ (A.prod A).Subgen (centerGen C a)

end

/-- Every pair `(u, v)` in the subalgebra generated by `centerGen C a` yields a binary term sending
`β × D(a)` into `D(u)` and `D(a) × β` into `D(v)`, where `D(x) = {b | (x, b) ∈ R}`. -/
private theorem exists_binary_term_of_subgen_centerGen {sig : AlgSig} {α : Type u} {β : Type v}
    {A : IdemAlg sig α} {B : IdemAlg sig β} {R : Set (α × β)} (hR : (A.prod B).IsSubalg R)
    {a u v : α} (huv : (u, v) ∈ (A.prod A).Subgen (centerGen {x | ∀ b, (x, b) ∈ R} a)) :
    ∃ f : sig.toLanguage.Term (Fin 2),
      (∀ x y : β, (a, y) ∈ R → (u, B.eval f ![x, y]) ∈ R) ∧
      (∀ x y : β, (a, x) ∈ R → (v, B.eval f ![x, y]) ∈ R) := by
  let : sig.toLanguage.Structure (α × α) := (A.prod A).toStructure
  refine Substructure.closure_induction
    (p := fun p => ∃ f : sig.toLanguage.Term (Fin 2),
      (∀ x y : β, (a, y) ∈ R → (p.1, B.eval f ![x, y]) ∈ R) ∧
      (∀ x y : β, (a, x) ∈ R → (p.2, B.eval f ![x, y]) ∈ R))
    huv ?_ fun {r} g x ih => ?_
  · rintro ⟨_, _⟩ hx
    rcases hx with (⟨huC, hvC⟩ | ⟨huC, hEq⟩) | ⟨hEq, hvC⟩
    · exact ⟨.var 0, fun x _ _ => huC x, fun x _ _ => hvC x⟩
    · cases hEq
      exact ⟨.var 0, fun x _ _ => huC x, fun _ _ hxD => hxD⟩
    · cases hEq
      exact ⟨.var 1, fun _ _ hyD => hyD, fun _ y _ => hvC y⟩
  · choose fs hfs1 hfs2 using ih
    refine ⟨.func g fs, fun x₀ y₀ hyD => ?_, fun x₀ y₀ hxD => ?_⟩
    · exact hR.op_mem g (fun i => ((x i).1, B.eval (fs i) ![x₀, y₀])) fun i => hfs1 i x₀ y₀ hyD
    · exact hR.op_mem g (fun i => ((x i).2, B.eval (fs i) ![x₀, y₀])) fun i => hfs2 i x₀ y₀ hxD

public section

/-- For any subalgebra relation `R ⊆ α × β` into a binary-absorption-free algebra `B`,
`centerEdge A {x | ∀ b, (x, b) ∈ R}` admits no nonempty cycle starting at a vertex with nonempty
`R`-fiber. -/
theorem not_centerEdge_cycle {sig : AlgSig} {α : Type u} {β : Type v}
    {A : IdemAlg sig α} {B : IdemAlg sig β} (hB : B.IsBinAbsFree)
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R)
    {m : ℕ} (hm : 0 < m) (cyc : Fin m → α) (hR0 : ∃ b : β, (cyc ⟨0, hm⟩, b) ∈ R) :
    ¬ ∀ t : Fin m, centerEdge A {x | ∀ b, (x, b) ∈ R} (cyc t)
        (cyc ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩) := by
  intro hcyc
  let D : α → Set β := fun a => {b | (a, b) ∈ R}
  choose f hfR hfL using fun t : Fin m =>
    exists_binary_term_of_subgen_centerGen hR (hcyc t).2.2
  let F : ℕ → sig.toLanguage.Term (Fin 2) :=
    Nat.rec (f ⟨0, hm⟩) fun k acc => (f ⟨(k + 1) % m, Nat.mod_lt _ hm⟩).subst ![acc, .var 1]
  have hF : ∀ r (x y : β),
      (y ∈ D (cyc ⟨0, hm⟩) → B.eval (F r) ![x, y] ∈ D (cyc ⟨(r + 1) % m, Nat.mod_lt _ hm⟩)) ∧
      (x ∈ D (cyc ⟨0, hm⟩) → B.eval (F r) ![x, y] ∈ D (cyc ⟨(r + 1) % m, Nat.mod_lt _ hm⟩)) := by
    intro r; induction r with
    | zero => exact fun x y => ⟨hfR ⟨0, hm⟩ x y, hfL ⟨0, hm⟩ x y⟩
    | succ k ih =>
      intro x y
      have hmod : (⟨((k + 1) % m + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) =
          ⟨(k + 1 + 1) % m, Nat.mod_lt _ hm⟩ :=
        Fin.ext (by dsimp only; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod])
      have hstep : B.eval (F k) ![x, y] ∈ D (cyc ⟨(k + 1) % m, Nat.mod_lt _ hm⟩) →
          B.eval (F (k + 1)) ![x, y] ∈ D (cyc ⟨(k + 1 + 1) % m, Nat.mod_lt _ hm⟩) := fun hmem => by
        change B.eval ((f _).subst ![F k, .var 1]) ![x, y] ∈ _
        simp only [Term.realize_subst]
        rw [← hmod,
          show (fun l : Fin 2 => B.eval (![F k, .var 1] l) ![x, y]) = ![B.eval (F k) ![x, y], y]
            from funext fun l => by fin_cases l <;> rfl]
        exact hfL ⟨(k + 1) % m, Nat.mod_lt _ hm⟩ _ y hmem
      exact ⟨fun hy => hstep ((ih x y).1 hy), fun hx => hstep ((ih x y).2 hx)⟩
  have hm_idx : (⟨(m - 1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨0, hm⟩ :=
    Fin.ext (by dsimp only; rw [show m - 1 + 1 = m by omega, Nat.mod_self])
  have hDsub : B.IsSubalg (D (cyc ⟨0, hm⟩)) := fun _ g y hy => by
    simpa only [D, Set.mem_ofPred_eq, prod_op, Function.comp_def, A.op_idem] using
      hR.op_mem g (fun l => (cyc ⟨0, hm⟩, y l)) hy
  refine hB (D (cyc ⟨0, hm⟩)) hR0
    (fun hU => (hcyc ⟨0, hm⟩).1 fun b => Set.eq_univ_iff_forall.mp hU b)
    ⟨F (m - 1), hDsub, isSubalg_univ _, Set.subset_univ _, fun x l _ hx => ?_⟩
  rw [show x = ![x 0, x 1] from funext fun r => by fin_cases r <;> rfl]
  have hFm := hm_idx ▸ hF (m - 1) (x 0) (x 1)
  fin_cases l
  · exact hFm.1 (hx 1 (by decide))
  · exact hFm.2 (hx 0 (by decide))

/-- If `B` is binary-absorption-free and `R ⊆ α × β` is a left-total subalgebra of `A.prod B`,
then `centerEdge A {x | ∀ b, (x, b) ∈ R}` admits no walk of length `Fintype.card α`: any
pigeonhole cycle composes to a binary absorbing term for a proper nonempty fiber `{b | (a, b) ∈ R}`
in `B`. -/
theorem not_centerEdge_long_path {sig : AlgSig} {α : Type u} {β : Type v} [Fintype α]
    {A : IdemAlg sig α} {B : IdemAlg sig β} (hB : B.IsBinAbsFree)
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R) (hR1 : ∀ a : α, ∃ b : β, (a, b) ∈ R)
    (path : Fin (Fintype.card α + 1) → α) :
    ¬ ∀ i : Fin (Fintype.card α),
        centerEdge A {x | ∀ b, (x, b) ∈ R} (path i.castSucc) (path i.succ) := by
  intro hpath
  obtain ⟨i, j, hlt, hEq⟩ : ∃ i j : Fin (Fintype.card α + 1), i.val < j.val ∧ path i = path j := by
    obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt path (by simp)
    exact hij.lt_or_gt.elim (fun hl => ⟨i, j, hl, h⟩) (fun hg => ⟨j, i, hg, h.symm⟩)
  let m : ℕ := j.val - i.val
  have hm : 0 < m := Nat.sub_pos_of_lt hlt
  let cyc : Fin m → α := fun t => path ⟨i.val + t.val, by omega⟩
  refine not_centerEdge_cycle hB hR hm cyc (hR1 _) fun t => ?_
  have hij : j.val ≤ Fintype.card α := Nat.lt_succ_iff.mp j.isLt
  have hnext : cyc ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩ = path ⟨i.val + t.val + 1, by omega⟩ := by
    dsimp only [cyc]
    by_cases h1 : t.val + 1 < m
    · have hmod : (t.val + 1) % m = t.val + 1 := Nat.mod_eq_of_lt h1
      exact congrArg path (Fin.ext (by dsimp only; omega))
    · have hmod : (t.val + 1) % m = 0 := by rw [show t.val + 1 = m by omega, Nat.mod_self]
      exact (congrArg path (Fin.ext (by dsimp only; omega))).trans
        (hEq.trans (congrArg path (Fin.ext (by dsimp only; omega))))
  exact hnext.symm ▸ hpath ⟨i.val + t.val, by omega⟩

end

end Cslib.Logic.Polymorphism.IdemAlg
