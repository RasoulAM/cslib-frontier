/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.Absorption
public import CslibFrontier.Logics.Polymorphism.SymmetricAlgebra

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Term Absorption and Linked Subdirect Universality for Symmetric-Operation Algebras

This module formalizes fixed-arity term absorption (`IsAbsorbingBy`, `IsAbsorbing`, built on
`IdemAlg.IsAbsorbingInBy`), binary and ternary absorption-freeness (`IsBinAbsFree`, `IsAbsFree23`),
linkedness congruences (`linkedCongL`, `linkedCongR`, reusing `relPow`, `IsSubdirect`, `IsLinked`,
and `IdemAlg.isSubalg_{comp,inv,relPow}` from `CslibFrontier.Logics.Polymorphism.Absorption`), and
the Barto–Kozik Absorption Theorem for finite idempotent algebras carrying symmetric
(permutation-invariant) operations of every positive arity (`SymAlg`)
[Barto and Kozik][BartoKozik2012].

For arbitrary Taylor varieties, a proper linked subdirect subuniverse yields an absorbing
subuniverse of some positive arity [Barto and Kozik][BartoKozik2012]. In the variety of `SymAlg`s
(corresponding to basic-LP polymorphism algebras
[Kun et al.][KunODonnellTamakiYoshidaZhou2012]), the
binary symmetric operation `SymAlg.op2` sharpens the absorbing arities to `2` and `3`: starting
from a complete binary-tree term of arity `2 ^ |α|` and iterating a `(k ↦ k - 1)` arity-reduction
step down to arity `3`, every left center of a left-total subalgebra relation into a
binary-absorption-free algebra is ternary absorbing (`left_center_ternary_absorbing_of_no_binabs`),
so every linked subdirect subalgebra relation between finite `IsAbsFree23` algebras is full
(`subdirect_linked_eq_univ`), and `IsAbsFree23` is preserved by finite products (`IsAbsFree23.prod`,
`IsAbsFree23.pi`).

## Main definitions

* `Cslib.Logic.Polymorphism.IsAbsorbingBy`, `Cslib.Logic.Polymorphism.IsAbsorbing`: fixed-arity
  `k`-ary term absorption inside a `SymAlg`, delegating to `IdemAlg.IsAbsorbingInBy`
  [Barto and Kozik][BartoKozik2012].
* `Cslib.Logic.Polymorphism.IsBinAbsFree`, `Cslib.Logic.Polymorphism.IsAbsFree23`: absence of
  proper nonempty binary (respectively, binary or ternary) absorbing subalgebras.
* `Cslib.Logic.Polymorphism.linkedCongL`, `Cslib.Logic.Polymorphism.linkedCongR`: left and right
  linkedness congruences of a subdirect subalgebra relation.

## Main results

* `Cslib.Logic.Polymorphism.left_center_ternary_absorbing_of_no_binabs`: if `B` is binary-absorption
  free and `R ⊆ α × β` is a subalgebra of `A × B` with total left projection and finite `α`, then
  the left center `{a | ∀ b, (a, b) ∈ R}` is `3`-ary absorbing in `A` (trivially when empty or
  universal, and otherwise via balanced `SymAlg.op2` binary-tree terms and iterative arity
  reduction down to `3`).
* `Cslib.Logic.Polymorphism.subdirect_linked_eq_univ`: every linked subdirect subalgebra relation
  between finite `IsAbsFree23` algebras is `Set.univ` (the `(2, 3)`-arity specialization of the
  Absorption Theorem [Barto and Kozik][BartoKozik2012]).
* `Cslib.Logic.Polymorphism.IsAbsFree23.prod`, `Cslib.Logic.Polymorphism.IsAbsFree23.pi`: closure
  of `IsAbsFree23` under binary and finite indexed products.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [G. Kun, R. O'Donnell, S. Tamaki, Y. Yoshida, and Y. Zhou, *Linear Programming, Width-1 CSPs,
  and Robust Satisfaction*][KunODonnellTamakiYoshidaZhou2012]
-/

@[expose] public section

namespace Cslib.Logic.Polymorphism

open FirstOrder.Language

universe u v w

/-! ### Term absorption and absorption-freeness -/

/-- `B` absorbs the whole algebra `A` via the `k`-ary term `t`. -/
def IsAbsorbingBy {α : Type u} {k : ℕ} (A : SymAlg α) (t : symSig.toLanguage.Term (Fin k))
    (B : Set α) : Prop :=
  A.IsAbsorbingInBy t B Set.univ

/-- `B` is a `k`-ary absorbing subalgebra of `A` if `IsAbsorbingBy A t B` for some
`t : symSig.toLanguage.Term (Fin k)`. -/
def IsAbsorbing {α : Type u} (A : SymAlg α) (k : ℕ) (B : Set α) : Prop :=
  ∃ t : symSig.toLanguage.Term (Fin k), IsAbsorbingBy A t B

/-- `A` is binary-absorption-free if no nonempty proper subset is `2`-ary absorbing in `A`. -/
def IsBinAbsFree {α : Type u} (A : SymAlg α) : Prop :=
  ∀ B : Set α, B.Nonempty → B ≠ Set.univ → ¬ IsAbsorbing A 2 B

/-- `A` is `(2, 3)`-absorption-free if no nonempty proper subset is `2`-ary or `3`-ary absorbing in
`A`. -/
def IsAbsFree23 {α : Type u} (A : SymAlg α) : Prop :=
  ∀ k : ℕ, k = 2 ∨ k = 3 → ∀ B : Set α, B.Nonempty → B ≠ Set.univ → ¬ IsAbsorbing A k B

theorem IsAbsFree23.isBinAbsFree {α : Type u} {A : SymAlg α} (hA : IsAbsFree23 A) :
    IsBinAbsFree A :=
  hA 2 (Or.inl rfl)

theorem IsAbsorbingBy.preimage {α : Type u} {β : Type v} {A : SymAlg α} {B : SymAlg β}
    (f : SymHom A B) {k : ℕ} {t : symSig.toLanguage.Term (Fin k)} {S : Set β}
    (hS : IsAbsorbingBy B t S) :
    IsAbsorbingBy A t (f.toFun ⁻¹' S) := by
  refine ⟨f.isSubalg_preimage hS.1, IdemAlg.isSubalg_univ _, Set.subset_univ _, fun x j _ hx => ?_⟩
  change f.toFun (A.eval t x) ∈ S
  rw [f.map_eval]
  exact hS.2.2.2 (f.toFun ∘ x) j (fun _ => trivial) hx

theorem IsAbsorbingBy.image {α : Type u} {β : Type v} {A : SymAlg α} {B : SymAlg β}
    (f : SymHom A B) (hf : Function.Surjective f.toFun)
    {k : ℕ} {t : symSig.toLanguage.Term (Fin k)} {S : Set α} (hS : IsAbsorbingBy A t S) :
    IsAbsorbingBy B t (f.toFun '' S) := by
  refine ⟨f.isSubalg_image hS.1, IdemAlg.isSubalg_univ _, Set.subset_univ _, fun y j _ hy => ?_⟩
  have hex : ∀ i : Fin k, ∃ a : α, f.toFun a = y i ∧ (i ≠ j → a ∈ S) := fun i => by
    by_cases hi : i = j
    · exact let ⟨a, ha⟩ := hf (y i); ⟨a, ha, fun h => (h hi).elim⟩
    · exact let ⟨a, haS, haf⟩ := hy i hi; ⟨a, haf, fun _ => haS⟩
  choose a haf haS using hex
  refine ⟨A.eval t a, hS.2.2.2 a j (fun _ => trivial) haS, ?_⟩
  rw [f.map_eval]
  congr 1; funext i; exact haf i

/-- Pulling back a proper nonempty `k`-ary absorbing subset along a surjective homomorphism yields
a proper nonempty `k`-ary absorbing subset. -/
private theorem not_isAbsorbing_of_surj {α : Type u} {β : Type v} {A : SymAlg α} {B : SymAlg β}
    (f : SymHom A B) (hf : Function.Surjective f.toFun) {k : ℕ}
    (hA : ∀ T : Set α, T.Nonempty → T ≠ Set.univ → ¬ IsAbsorbing A k T)
    (S : Set β) (hSne : S.Nonempty) (hSneU : S ≠ Set.univ) : ¬ IsAbsorbing B k S := by
  rintro ⟨t, ht⟩
  obtain ⟨b, hb⟩ := hSne
  obtain ⟨a, rfl⟩ := hf b
  refine hA (f.toFun ⁻¹' S) ⟨a, hb⟩ (fun hU => hSneU ?_) ⟨t, ht.preimage f⟩
  refine Set.eq_univ_of_forall fun b' => ?_
  obtain ⟨a', rfl⟩ := hf b'
  have : a' ∈ f.toFun ⁻¹' S := by rw [hU]; trivial
  exact this

theorem IsBinAbsFree.of_surj {α : Type u} {β : Type v} {A : SymAlg α} {B : SymAlg β}
    (f : SymHom A B) (hf : Function.Surjective f.toFun) (hA : IsBinAbsFree A) :
    IsBinAbsFree B :=
  not_isAbsorbing_of_surj f hf hA

theorem IsAbsFree23.of_surj {α : Type u} {β : Type v} {A : SymAlg α} {B : SymAlg β}
    (f : SymHom A B) (hf : Function.Surjective f.toFun) (hA : IsAbsFree23 A) :
    IsAbsFree23 B :=
  fun k hk => not_isAbsorbing_of_surj f hf (hA k hk)

theorem IsAbsFree23.of_subsingleton {α : Type u} [Subsingleton α] (A : SymAlg α) :
    IsAbsFree23 A :=
  fun _ _ _ ⟨b, hb⟩ hneU _ => hneU (Set.eq_univ_of_forall fun a => Subsingleton.elim a b ▸ hb)

private abbrev symOp2 {k : ℕ} (t₁ t₂ : symSig.toLanguage.Term (Fin k)) :
    symSig.toLanguage.Term (Fin k) :=
  Functions.apply₂ (L := symSig.toLanguage) ⟨Nat.zero_lt_two⟩ t₁ t₂

private theorem isSubalg_op2 {α : Type u} {A : SymAlg α} {S : Set α} (hS : A.IsSubalg S)
    {a b : α} (ha : a ∈ S) (hb : b ∈ S) : A.op2 a b ∈ S :=
  hS.op_mem ⟨Nat.zero_lt_two⟩ ![a, b] (fun i => by fin_cases i <;> assumption)

/-! ### Left-center ternary absorption theorem -/

/-- Complete binary tree term of arity `2 ^ n` built from `symOp2`. -/
private def binTree : (n : ℕ) → symSig.toLanguage.Term (Fin (2 ^ n))
  | 0 => .var ⟨0, by decide⟩
  | n + 1 =>
    have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    symOp2
      ((binTree n).subst fun i => .var ⟨i.val, by omega⟩)
      ((binTree n).subst fun i => .var ⟨2 ^ n + i.val, by omega⟩)

/-- Generating set `(C × C) ∪ (C × {a}) ∪ ({a} × C)` for the center absorption digraph. -/
private def centerGen {α : Type u} (C : Set α) (a : α) : Set (α × α) :=
  (C ×ˢ C) ∪ (C ×ˢ {a}) ∪ ({a} ×ˢ C)

/-- Directed edge relation on `α \ C` witnessing diagonal generation from `centerGen C a`. -/
private def centerEdge {α : Type u} (A : SymAlg α) (C : Set α) (a a' : α) : Prop :=
  a ∉ C ∧ a' ∉ C ∧ (a', a') ∈ (A.prod A).Subgen (centerGen C a)

private theorem subgen_centerGen_swap {α : Type u} {A : SymAlg α} {C : Set α} {a : α}
    {p : α × α} (hp : p ∈ (A.prod A).Subgen (centerGen C a)) :
    (p.2, p.1) ∈ (A.prod A).Subgen (centerGen C a) := by
  let : symSig.toLanguage.Structure (α × α) := (A.prod A).toStructure
  refine Substructure.closure_induction hp (fun _ h => ?_) fun f x ih =>
    (IdemAlg.isSubalg_subgen _ _).op_mem f (fun i => ((x i).2, (x i).1)) ih
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · exact IdemAlg.mem_subgen (Or.inl (Or.inl ⟨h2, h1⟩))
  · exact IdemAlg.mem_subgen (Or.inr ⟨h2, h1⟩)
  · exact IdemAlg.mem_subgen (Or.inl (Or.inr ⟨h2, h1⟩))

private theorem centerEdge_op2_of_mem {α : Type u} {A : SymAlg α} {C : Set α} (hC : A.IsSubalg C)
    {a c : α} (hc : c ∈ C) (hres : A.op2 a c ∉ C) : centerEdge A C a (A.op2 a c) := by
  refine ⟨fun ha => hres (isSubalg_op2 hC ha hc), hres, ?_⟩
  have h1 : (a, c) ∈ (A.prod A).Subgen (centerGen C a) := IdemAlg.mem_subgen (Or.inr ⟨rfl, hc⟩)
  have hop := isSubalg_op2 (A := A.prod A) (IdemAlg.isSubalg_subgen _ _) h1
    (subgen_centerGen_swap h1)
  rwa [SymAlg.prod_op2, A.op2_comm c a] at hop

/-- Every pair `(u, v)` in the subalgebra generated by `centerGen C a` yields a binary term sending
`β × D(a)` into `D(u)` and `D(a) × β` into `D(v)`, where `D(x) = {b | (x, b) ∈ R}`. -/
private theorem exists_binary_term_of_subgen_centerGen {α : Type u} {β : Type v}
    {A : SymAlg α} {B : SymAlg β} {R : Set (α × β)} (hR : (A.prod B).IsSubalg R)
    {a u v : α} (huv : (u, v) ∈ (A.prod A).Subgen (centerGen {a | ∀ b, (a, b) ∈ R} a)) :
    ∃ f : symSig.toLanguage.Term (Fin 2),
      (∀ x y : β, (a, y) ∈ R → (u, B.eval f ![x, y]) ∈ R) ∧
      (∀ x y : β, (a, x) ∈ R → (v, B.eval f ![x, y]) ∈ R) := by
  let : symSig.toLanguage.Structure (α × α) := (A.prod A).toStructure
  refine Substructure.closure_induction
    (p := fun p => ∃ f : symSig.toLanguage.Term (Fin 2),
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

/-- If `B` is binary-absorption-free, `centerEdge A C` admits no walk of length `|α|`: any
pigeonhole cycle composes to a binary absorbing term for a proper nonempty fiber `{b | (a, b) ∈ R}`
in `B`. -/
private theorem not_centerEdge_long_path {α : Type u} {β : Type v} [Fintype α]
    {A : SymAlg α} {B : SymAlg β} (hB : IsBinAbsFree B)
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R) (hR1 : ∀ a : α, ∃ b : β, (a, b) ∈ R)
    (path : Fin (Fintype.card α + 1) → α) :
    ¬ ∀ i : Fin (Fintype.card α),
        centerEdge A {a | ∀ b, (a, b) ∈ R} (path i.castSucc) (path i.succ) := by
  intro hpath
  let C : Set α := {a | ∀ b, (a, b) ∈ R}
  let D : α → Set β := fun a => {b | (a, b) ∈ R}
  obtain ⟨i, j, hlt, hEq⟩ : ∃ i j : Fin (Fintype.card α + 1), i.val < j.val ∧ path i = path j := by
    obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt path (by simp)
    exact hij.lt_or_gt.elim (fun hl => ⟨i, j, hl, h⟩) (fun hg => ⟨j, i, hg, h.symm⟩)
  let m : ℕ := j.val - i.val
  have hm : 0 < m := Nat.sub_pos_of_lt hlt
  let cyc : Fin m → α := fun t => path ⟨i.val + t.val, by omega⟩
  have hcyc : ∀ t : Fin m, centerEdge A C (cyc t) (cyc ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩) :=
    fun t => by
      have hij : j.val ≤ Fintype.card α := Nat.lt_succ_iff.mp j.isLt
      have ht : centerEdge A C (path ⟨i.val + t.val, by omega⟩)
          (path ⟨i.val + t.val + 1, by omega⟩) := hpath ⟨i.val + t.val, by omega⟩
      by_cases h1 : t.val + 1 < m
      · have hmod : (t.val + 1) % m = t.val + 1 := Nat.mod_eq_of_lt h1
        have hidx : (⟨i.val + (t.val + 1) % m, by omega⟩ : Fin (Fintype.card α + 1)) =
            ⟨i.val + t.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        simpa only [cyc, hidx] using ht
      · have hmod : (t.val + 1) % m = 0 := by rw [show t.val + 1 = m by omega, Nat.mod_self]
        have hidx : (⟨i.val + (t.val + 1) % m, by omega⟩ : Fin (Fintype.card α + 1)) = i :=
          Fin.ext (by dsimp only; omega)
        have hsucc : (⟨i.val + t.val + 1, by omega⟩ : Fin (Fintype.card α + 1)) = j :=
          Fin.ext (by dsimp only; omega)
        simpa only [cyc, hidx, hEq, ← hsucc] using ht
  choose f hfR hfL using fun t : Fin m =>
    exists_binary_term_of_subgen_centerGen hR (hcyc t).2.2
  let F : ℕ → symSig.toLanguage.Term (Fin 2) :=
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
    have h := hR.op_mem g (fun l => (cyc ⟨0, hm⟩, y l)) hy
    change (A.op g (fun _ => cyc ⟨0, hm⟩), B.op g y) ∈ R at h
    rwa [A.op_idem] at h
  have hDneU : D (cyc ⟨0, hm⟩) ≠ Set.univ := fun hU =>
    (hcyc ⟨0, hm⟩).1 fun b => show b ∈ D (cyc ⟨0, hm⟩) by rw [hU]; trivial
  refine hB (D (cyc ⟨0, hm⟩)) (hR1 _) hDneU
    ⟨F (m - 1), hDsub, IdemAlg.isSubalg_univ _, Set.subset_univ _, fun x l _ hx => ?_⟩
  rw [show x = ![x 0, x 1] from funext fun r => by fin_cases r <;> rfl]
  have hFm := hF (m - 1) (x 0) (x 1)
  rw [hm_idx] at hFm
  fin_cases l
  · exact hFm.1 (hx 1 (by decide))
  · exact hFm.2 (hx 0 (by decide))

/-- Append one `centerEdge` step `u → A.op2 u c` (with `c ∈ C`) to a path ending at `u`. -/
private theorem extend_centerEdge_path {α : Type u} {A : SymAlg α} {C : Set α} (hC : A.IsSubalg C)
    {n : ℕ} {a₀ u c res : α} (hc : c ∈ C) (hres_eq : res = A.op2 u c)
    (hp : u ∈ C ∨ ∃ p : Fin (n + 1) → α,
      p ⟨0, by omega⟩ = a₀ ∧ p ⟨n, by omega⟩ = u ∧
      ∀ i : Fin n, centerEdge A C (p i.castSucc) (p i.succ)) :
    res ∈ C ∨ ∃ q : Fin (n + 2) → α,
      q ⟨0, by omega⟩ = a₀ ∧ q ⟨n + 1, by omega⟩ = res ∧
      ∀ i : Fin (n + 1), centerEdge A C (q i.castSucc) (q i.succ) := by
  subst hres_eq
  rcases hp with huC | ⟨p, hp0, hpn, hpEdge⟩
  · exact Or.inl (isSubalg_op2 hC huC hc)
  · by_cases hres : A.op2 u c ∈ C
    · exact Or.inl hres
    · refine Or.inr ⟨fun k => if hk : k.val ≤ n then p ⟨k.val, by omega⟩ else A.op2 u c,
        by simp only [Nat.zero_le, ↓reduceDIte, hp0], by simp, fun i => ?_⟩
      by_cases hi : i.val < n
      · have h1 : i.castSucc.val ≤ n := by dsimp only [Fin.val_castSucc]; omega
        have h2 : i.succ.val ≤ n := by dsimp only [Fin.val_succ]; omega
        simp only [h1, h2, ↓reduceDIte]
        exact hpEdge ⟨i.val, hi⟩
      · have h1 : i.castSucc.val ≤ n := by dsimp only [Fin.val_castSucc]; omega
        have h2 : ¬ i.succ.val ≤ n := by dsimp only [Fin.val_succ]; omega
        simp only [h1, h2, ↓reduceDIte,
          show (⟨i.castSucc.val, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ from
            Fin.ext (by dsimp only [Fin.val_castSucc]; omega), hpn]
        exact centerEdge_op2_of_mem hC hc hres

/-- Evaluating `binTree n` on a tuple with all entries except `j` in `C` either lands in `C` or
produces a `centerEdge` walk of length `n` starting at `x j`. -/
private theorem binTree_eval_mem_or_path {α : Type u} {A : SymAlg α} {C : Set α}
    (hC : A.IsSubalg C) :
    ∀ (n : ℕ) (x : Fin (2 ^ n) → α) (j : Fin (2 ^ n)), (∀ i ≠ j, x i ∈ C) →
      A.eval (binTree n) x ∈ C ∨
        ∃ p : Fin (n + 1) → α, p ⟨0, by omega⟩ = x j ∧ p ⟨n, by omega⟩ = A.eval (binTree n) x ∧
          ∀ i : Fin n, centerEdge A C (p i.castSucc) (p i.succ)
  | 0, x, j, _ => by
    have hj0 : j = ⟨0, by decide⟩ := Fin.ext (by have := j.isLt; omega)
    subst hj0
    by_cases hj : x ⟨0, by decide⟩ ∈ C
    · exact Or.inl hj
    · exact Or.inr ⟨fun _ => x ⟨0, by decide⟩, rfl, rfl, fun i => Fin.elim0 i⟩
  | n + 1, x, j, hx => by
    have hmul : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    let xL : Fin (2 ^ n) → α := fun i => x ⟨i.val, by omega⟩
    let xR : Fin (2 ^ n) → α := fun i => x ⟨2 ^ n + i.val, by omega⟩
    have heval : A.eval (binTree (n + 1)) x =
        A.op2 (A.eval (binTree n) xL) (A.eval (binTree n) xR) := by
      simp only [binTree, symOp2, Term.realize_functions_apply₂, Term.realize_subst,
        Term.realize_var]
      rfl
    by_cases hside : j.val < 2 ^ n
    · have hRC : A.eval (binTree n) xR ∈ C := hC.eval_mem (binTree n) fun i =>
        hx _ fun hEq => by have := congrArg Fin.val hEq; dsimp only at this; omega
      have hLx : ∀ i ≠ (⟨j.val, hside⟩ : Fin (2 ^ n)), xL i ∈ C := fun i hi =>
        hx _ fun hEq => hi (Fin.ext (by have := congrArg Fin.val hEq; dsimp only at this ⊢; omega))
      exact extend_centerEdge_path hC hRC heval
        (binTree_eval_mem_or_path hC n xL ⟨j.val, hside⟩ hLx)
    · have hjlt : j.val < 2 ^ n + 2 ^ n := hmul ▸ j.isLt
      have hLC : A.eval (binTree n) xL ∈ C := hC.eval_mem (binTree n) fun i =>
        hx _ fun hEq => by have := congrArg Fin.val hEq; dsimp only at this; omega
      have hjR : j.val - 2 ^ n < 2 ^ n := by omega
      have hRx : ∀ i ≠ (⟨j.val - 2 ^ n, hjR⟩ : Fin (2 ^ n)), xR i ∈ C := fun i hi =>
        hx _ fun hEq => hi (Fin.ext (by have := congrArg Fin.val hEq; dsimp only at this ⊢; omega))
      have hxRj : xR ⟨j.val - 2 ^ n, hjR⟩ = x j := congrArg x (Fin.ext (by dsimp only; omega))
      refine extend_centerEdge_path hC hLC (heval.trans (A.op2_comm _ _)) ?_
      simpa only [hxRj] using binTree_eval_mem_or_path hC n xR ⟨j.val - 2 ^ n, hjR⟩ hRx

/-- One-step candidate `(k - 1)`-ary term constructed from a `k`-ary absorbing term `f` (`k ≥ 4`):
absorbs at every nonzero coordinate and advances along `centerEdge A C` at coordinate `0`. -/
private theorem exists_arity_step_term {α : Type u} {A : SymAlg α} {C : Set α}
    {k : ℕ} (hk : 4 ≤ k) {f : symSig.toLanguage.Term (Fin k)} (hf : IsAbsorbingBy A f C) :
    ∃ h0 : symSig.toLanguage.Term (Fin (k - 1)),
      (∀ (x : Fin (k - 1) → α) (j : Fin (k - 1)), j.val ≠ 0 → (∀ i ≠ j, x i ∈ C) →
        A.eval h0 x ∈ C) ∧
      (∀ x : Fin (k - 1) → α, (∀ i : Fin (k - 1), i.val ≠ 0 → x i ∈ C) →
        x ⟨0, by omega⟩ ∉ C →
        A.eval h0 x ∈ C ∨ centerEdge A C (x ⟨0, by omega⟩) (A.eval h0 x)) := by
  let m := k - 1
  let s1 : Fin k → symSig.toLanguage.Term (Fin m) := fun i =>
    if _ : i.val < 2 then .var ⟨0, by omega⟩ else .var ⟨i.val - 1, by omega⟩
  let s2 : Fin k → symSig.toLanguage.Term (Fin m) := fun i =>
    if _ : i.val = 0 then .var ⟨1, by omega⟩
    else if _ : i.val = 1 then .var ⟨2, by omega⟩
    else if _ : i.val < 4 then .var ⟨0, by omega⟩
    else .var ⟨i.val - 1, by omega⟩
  refine ⟨symOp2 (f.subst s1) (f.subst s2), fun x j hj0 hx => ?_, fun x hx haC => ?_⟩
  · simp only [symOp2, Term.realize_functions_apply₂]
    have hf1 : A.eval (f.subst s1) x ∈ C := by
      simp only [Term.realize_subst]
      refine hf.2.2.2 _ ⟨j.val + 1, by omega⟩ (fun _ => trivial) fun i hi => ?_
      dsimp only [s1]
      split_ifs with hlt2
      · exact hx ⟨0, by omega⟩ fun h => hj0 (congrArg Fin.val h).symm
      · exact hx ⟨i.val - 1, by omega⟩ fun h =>
          hi (Fin.ext (by have := congrArg Fin.val h; dsimp only at this ⊢; omega))
    have hf2 : A.eval (f.subst s2) x ∈ C := by
      simp only [Term.realize_subst]
      let j' : Fin k := if j.val = 1 then ⟨0, by omega⟩
        else if j.val = 2 then ⟨1, by omega⟩ else ⟨j.val + 1, by omega⟩
      refine hf.2.2.2 _ j' (fun _ => trivial) fun i hi => ?_
      dsimp only [s2]
      split_ifs with h0i h1i h2i
      · exact hx ⟨1, by omega⟩ fun h =>
          hi (Fin.ext (by simp [j', (congrArg Fin.val h).symm, h0i]))
      · exact hx ⟨2, by omega⟩ fun h =>
          hi (Fin.ext (by simp [j', (congrArg Fin.val h).symm, h1i]))
      · exact hx ⟨0, by omega⟩ fun h => hj0 (congrArg Fin.val h).symm
      · refine hx ⟨i.val - 1, by omega⟩ fun h => hi (Fin.ext ?_)
        have hjv : j.val = i.val - 1 := (congrArg Fin.val h).symm
        simp [j', show j.val ≠ 1 by omega, show j.val ≠ 2 by omega]; omega
    exact isSubalg_op2 hf.1 hf1 hf2
  · by_cases hres : A.eval (symOp2 (f.subst s1) (f.subst s2)) x ∈ C
    · exact Or.inl hres
    · refine Or.inr ⟨haC, hres, ?_⟩
      have huv : (A.eval (f.subst s1) x, A.eval (f.subst s2) x) ∈
          (A.prod A).Subgen (centerGen C (x ⟨0, by omega⟩)) := by
        rw [show (A.eval (f.subst s1) x, A.eval (f.subst s2) x) =
            (A.toIdemAlg.prod A.toIdemAlg).eval f
              (fun i => (A.eval (s1 i) x, A.eval (s2 i) x)) from by
          rw [IdemAlg.eval_prod]
          simp only [Function.comp_def, Term.realize_subst]]
        refine (IdemAlg.isSubalg_subgen _ _).eval_mem f fun i => IdemAlg.mem_subgen ?_
        dsimp only [s1, s2]
        by_cases h0i : i.val = 0
        · simp only [h0i, show (0 : ℕ) < 2 by omega, ↓reduceDIte, Term.realize_var]
          exact Or.inr ⟨rfl, hx ⟨1, by omega⟩ one_ne_zero⟩
        · by_cases h1i : i.val = 1
          · simp only [h1i, show (1 : ℕ) < 2 by omega, one_ne_zero, ↓reduceDIte, Term.realize_var]
            exact Or.inr ⟨rfl, hx ⟨2, by omega⟩ (by simp)⟩
          · have hlt2 : ¬ i.val < 2 := by omega
            have hprev : x ⟨i.val - 1, by omega⟩ ∈ C := hx _ (by dsimp only; omega)
            by_cases h2i : i.val < 4
            · simp only [hlt2, h0i, h1i, h2i, ↓reduceDIte, Term.realize_var]
              exact Or.inl (Or.inr ⟨hprev, rfl⟩)
            · simp only [hlt2, h0i, h1i, h2i, ↓reduceDIte, Term.realize_var]
              exact Or.inl (Or.inl ⟨hprev, hprev⟩)
      have hop := isSubalg_op2 (A := A.prod A) (IdemAlg.isSubalg_subgen _ _)
        huv (subgen_centerGen_swap huv)
      rw [SymAlg.prod_op2, A.op2_comm (A.eval (f.subst s2) x)] at hop
      simp only [symOp2, Term.realize_functions_apply₂]
      exact hop

/-- Arity-reduction step `k ↦ k - 1` (`k ≥ 4`): iterating `exists_arity_step_term` `|α|` times in
the `0`-th variable eliminates the remaining non-absorbing coordinate whenever `centerEdge A C` has
no walk of length `|α|`. -/
private theorem isAbsorbing_pred_of_no_long_path {α : Type u} [Fintype α] {A : SymAlg α}
    {C : Set α} (hno : ∀ path : Fin (Fintype.card α + 1) → α,
      ¬ ∀ i : Fin (Fintype.card α), centerEdge A C (path i.castSucc) (path i.succ))
    {k : ℕ} (hk : 4 ≤ k) (habs : IsAbsorbing A k C) : IsAbsorbing A (k - 1) C := by
  obtain ⟨f, hf⟩ := habs
  obtain ⟨h0, hh0_pos, hh0_zero⟩ := exists_arity_step_term hk hf
  let m := k - 1
  let p : ℕ → symSig.toLanguage.Term (Fin m) :=
    Nat.rec (.var ⟨0, by omega⟩) fun _ acc =>
      h0.subst fun i : Fin m => if i.val = 0 then acc else .var i
  have hp_pos : ∀ r (x : Fin m → α) (j : Fin m), j.val ≠ 0 → (∀ i ≠ j, x i ∈ C) →
      A.eval (p r) x ∈ C := by
    intro r
    induction r with
    | zero => exact fun x j hj0 hx => hx ⟨0, by omega⟩ fun h => hj0 (congrArg Fin.val h).symm
    | succ r ih =>
      intro x j hj0 hx
      change A.eval (h0.subst fun i : Fin m => if i.val = 0 then p r else .var i) x ∈ C
      simp only [Term.realize_subst]
      refine hh0_pos _ j hj0 fun i hi => ?_
      by_cases hi0 : i.val = 0
      · simpa only [hi0, ↓reduceIte] using ih x j hj0 hx
      · simpa only [hi0, ↓reduceIte, Term.realize_var] using hx i hi
  have hp_zero : ∀ x : Fin m → α, (∀ i : Fin m, i.val ≠ 0 → x i ∈ C) →
      A.eval (p (Fintype.card α)) x ∈ C := fun x hx => by
    by_contra hnotC
    have hallNotC : ∀ r ≤ Fintype.card α, A.eval (p r) x ∉ C := fun r hr hmem => by
      have hstay : ∀ d, A.eval (p (r + d)) x ∈ C := by
        intro d
        induction d with
        | zero => simpa only [Nat.add_zero] using hmem
        | succ d ihd =>
          rw [← Nat.add_assoc]
          change A.eval (h0.subst fun i : Fin m => if i.val = 0 then p (r + d) else .var i) x ∈ C
          simp only [Term.realize_subst]
          refine hf.1.eval_mem h0 fun i => ?_
          by_cases hi0 : i.val = 0
          · simpa only [hi0, ↓reduceIte] using ihd
          · simpa only [hi0, ↓reduceIte, Term.realize_var] using hx i hi0
      exact hnotC (show r + (Fintype.card α - r) = Fintype.card α by omega ▸
        hstay (Fintype.card α - r))
    refine hno (fun r => A.eval (p r.val) x) fun r => ?_
    have hstep : A.eval (p (r.val + 1)) x =
        A.eval h0 (fun i : Fin m => if i.val = 0 then A.eval (p r.val) x else x i) := by
      change A.eval (h0.subst fun i : Fin m => if i.val = 0 then p r.val else .var i) x = _
      simp only [Term.realize_subst]
      exact congrArg (A.eval h0) (funext fun i => by split_ifs <;> rfl)
    have hres := hh0_zero (fun i : Fin m => if i.val = 0 then A.eval (p r.val) x else x i)
      (fun i hi0 => by simp [hi0, hx i hi0]) (by simpa using hallNotC r.val (by omega))
    rw [← hstep] at hres
    exact hres.resolve_left (hallNotC (r.val + 1) (by omega))
  refine ⟨p (Fintype.card α), hf.1, IdemAlg.isSubalg_univ _, Set.subset_univ _, fun x j _ hx => ?_⟩
  by_cases hj0 : j.val = 0
  · exact hp_zero x fun i hi0 => hx i fun h => hi0 (hj0 ▸ congrArg Fin.val h)
  · exact hp_pos (Fintype.card α) x j hj0 hx

/-- **Left-center ternary absorption theorem**: if `B` is binary-absorption-free and `R ⊆ α × β` is
a subalgebra of `A × B` with finite `α` and total left projection, then its left center
`C = {a | ∀ b, (a, b) ∈ R}` is `3`-ary absorbing in `A` (trivially via a projection when `C = ∅` or
`C = Set.univ`, and otherwise via a balanced `SymAlg.op2` binary-tree term of arity `2 ^ |α|` and
iterative `(k ↦ k - 1)` arity reduction down to `3`). -/
theorem left_center_ternary_absorbing_of_no_binabs {α : Type u} {β : Type v}
    [Finite α] {A : SymAlg α} {B : SymAlg β}
    (hB : IsBinAbsFree B) {R : Set (α × β)} (hR : (A.prod B).IsSubalg R)
    (hR1 : ∀ a : α, ∃ b : β, (a, b) ∈ R) :
    IsAbsorbing A 3 {a : α | ∀ b : β, (a, b) ∈ R} := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let C : Set α := {a | ∀ b, (a, b) ∈ R}
  have hCsub : A.IsSubalg C := fun _ g x hx b => by
    have h := hR.op_mem g (fun i => (x i, b)) fun i => hx i b
    change (A.op g x, B.op g (fun _ => b)) ∈ R at h
    rwa [B.op_idem] at h
  by_cases hCne : ¬ C.Nonempty
  · exact ⟨.var ⟨0, by decide⟩, hCsub, IdemAlg.isSubalg_univ _, Set.subset_univ _, fun x j _ hx =>
      (hCne ⟨x (j + 1), hx (j + 1) (by fin_cases j <;> decide)⟩).elim⟩
  by_cases hCneU : C = Set.univ
  · exact ⟨.var ⟨0, by decide⟩, hCsub, IdemAlg.isSubalg_univ _, Set.subset_univ _,
      fun _ _ _ _ => hCneU.symm ▸ Set.mem_univ _⟩
  have hno := not_centerEdge_long_path hB hR hR1
  have hbase : IsAbsorbing A (2 ^ Fintype.card α) C :=
    ⟨binTree (Fintype.card α), hCsub, IdemAlg.isSubalg_univ _, Set.subset_univ _, fun x j _ hx =>
      (binTree_eval_mem_or_path hCsub (Fintype.card α) x j hx).resolve_right
        fun ⟨path, _, _, hpath⟩ => hno path hpath⟩
  have hcard2 : 2 ≤ Fintype.card α := by
    obtain ⟨c, hc⟩ := not_not.mp hCne
    have ⟨a, ha⟩ : ∃ a, a ∉ C := by
      by_contra hall; push Not at hall; exact hCneU (Set.eq_univ_of_forall hall)
    have : Nontrivial α := ⟨⟨a, c, fun h => ha (h ▸ hc)⟩⟩
    exact Fintype.one_lt_card
  have hpow4 : 4 ≤ 2 ^ Fintype.card α := Nat.pow_le_pow_right (by decide : 0 < 2) hcard2
  have hdown : ∀ d, IsAbsorbing A (3 + d) C → IsAbsorbing A 3 C := by
    intro d; induction d with
    | zero => exact id
    | succ d ih => exact fun h => ih (isAbsorbing_pred_of_no_long_path hno (by omega) h)
  exact hdown (2 ^ Fintype.card α - 3)
    (by rwa [show 3 + (2 ^ Fintype.card α - 3) = 2 ^ Fintype.card α by omega])

/-! ### Linked subdirect universality for `IsAbsFree23` symmetric-operation algebras -/

/-- Inductive arity extension of common right neighbors when `A` is `IsAbsFree23`: if every
`k`-tuple in `α` (`k ≥ 2`) shares a right `R`-neighbor, then so does every `(k + 1)`-tuple. -/
private theorem exists_common_neighbor_succ {α : Type u} {β : Type v} [Finite α]
    {A : SymAlg α} {B : SymAlg β} (hA : IsAbsFree23 A)
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R) {k : ℕ} (hk : 2 ≤ k)
    (ih : ∀ s : Fin k → α, ∃ b : β, ∀ i, (s i, b) ∈ R)
    (s : Fin (k + 1) → α) : ∃ b : β, ∀ i, (s i, b) ∈ R := by
  refine exists_common_neighbor_succ_of_center hk ih s fun hrefl hne =>
    by_contra fun hneU => hA 3 (Or.inr rfl) _ hne hneU
      (left_center_ternary_absorbing_of_no_binabs hA.isBinAbsFree ?_ fun a => ⟨a, hrefl a⟩)
  intro _ g x hx
  choose b hb1 hb2 hb3 using hx
  refine ⟨B.op g b, fun i => ?_,
    hR.op_mem g (fun j => ((x j).1, b j)) hb2, hR.op_mem g (fun j => ((x j).2, b j)) hb3⟩
  have h := hR.op_mem g (fun j => (s ⟨i.val, by omega⟩, b j)) fun j => hb1 j i
  change (A.op g (fun _ => s ⟨i.val, by omega⟩), B.op g b) ∈ R at h
  rwa [A.op_idem] at h

/-- Every `2`-linked (`R.comp R.inv = Set.univ`) subdirect subalgebra relation between finite
`IsAbsFree23` algebras is `Set.univ`. -/
private theorem full_of_two_linked {α : Type u} {β : Type v} [Finite α] [Finite β]
    {A : SymAlg α} {B : SymAlg β} (hA : IsAbsFree23 A) (hB : IsAbsFree23 B)
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R) (hSub : IsSubdirect R)
    (h2 : SetRel.comp R (SetRel.inv R) = Set.univ) :
    R = Set.univ :=
  eq_univ_of_two_linked h2 (fun hk ih => exists_common_neighbor_succ hA hR hk ih)
    fun hCne => by_contra fun hCneU =>
      hB 3 (Or.inr rfl) _ hCne hCneU
        (left_center_ternary_absorbing_of_no_binabs hA.isBinAbsFree
          (IdemAlg.isSubalg_inv (A := A.toIdemAlg) (B := B.toIdemAlg) hR) hSub.2)

/-- **Barto–Kozik Absorption Theorem for `IsAbsFree23` symmetric-operation algebras**: every linked
subdirect subalgebra relation `R ⊆ α × β` between finite `IsAbsFree23` algebras equals `Set.univ`
[Barto and Kozik][BartoKozik2012]. (Strictly sharper hypothesis than
`IdemAlg.subdirect_linked_eq_univ`, requiring only `IsAbsFree23` rather than `IdemAlg.IsAbsFree`.)
-/
theorem subdirect_linked_eq_univ {α : Type u} {β : Type v} [Finite α] [Finite β]
    {A : SymAlg α} {B : SymAlg β} (hA : IsAbsFree23 A) (hB : IsAbsFree23 B)
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R) (hSub : IsSubdirect R)
    (hLink : IsLinked R) :
    R = Set.univ :=
  eq_univ_of_isLinked hLink (full_of_two_linked hA hB hR hSub)
    fun n => full_of_two_linked hA hA
      (IdemAlg.isSubalg_relPow (IdemAlg.isSubalg_comp hR (IdemAlg.isSubalg_inv hR)) n)

/-! ### Linkedness congruences and closure of `IsAbsFree23` under finite products -/

/-- Linkedness congruence of a subdirect subalgebra relation `R ⊆ α × β` on the left factor `A`
[Barto and Kozik][BartoKozik2012]. -/
def linkedCongL {α : Type u} {β : Type v} {A : SymAlg α} {B : SymAlg β}
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R) (hSub : IsSubdirect R) : SymCong A where
  r x y := ∃ n : ℕ, (x, y) ∈ relPow (SetRel.comp R (SetRel.inv R)) n
  refl _ := ⟨0, rfl⟩
  symm := fun ⟨n, hn⟩ => by
    have hrev : (SetRel.comp R (SetRel.inv R)).inv = SetRel.comp R (SetRel.inv R) := by
      rw [SetRel.inv_comp, SetRel.inv_inv]
    exact ⟨n, by rwa [← inv_relPow hrev n]⟩
  trans := fun ⟨m, hm⟩ ⟨n, hn⟩ => ⟨m + n, by rw [← relPow_add]; exact ⟨_, hm, hn⟩⟩
  op_rel g x y h := by
    classical
    choose n hn using h
    let N : ℕ := Finset.univ.sup n
    have hrefl : ∀ a, (a, a) ∈ SetRel.comp R (SetRel.inv R) := fun a =>
      let ⟨b, hb⟩ := hSub.1 a; ⟨b, hb, hb⟩
    exact ⟨N, (IdemAlg.isSubalg_relPow (IdemAlg.isSubalg_comp hR (IdemAlg.isSubalg_inv hR))
        N).op_mem g (fun i => (x i, y i)) fun i =>
        relPow_mono_of_refl hrefl (Finset.le_sup (Finset.mem_univ i)) (hn i)⟩

/-- Linkedness congruence of a subdirect subalgebra relation `R ⊆ α × β` on the right factor `B`. -/
def linkedCongR {α : Type u} {β : Type v} {A : SymAlg α} {B : SymAlg β}
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R) (hSub : IsSubdirect R) : SymCong B :=
  linkedCongL (IdemAlg.isSubalg_inv (A := A.toIdemAlg) (B := B.toIdemAlg) hR) ⟨hSub.2, hSub.1⟩

@[simp]
theorem linkedCongL_r {α : Type u} {β : Type v} {A : SymAlg α} {B : SymAlg β}
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R) (hSub : IsSubdirect R) (a₁ a₂ : α) :
    (linkedCongL hR hSub).r a₁ a₂ ↔
      ∃ n : ℕ, (a₁, a₂) ∈ relPow (SetRel.comp R (SetRel.inv R)) n := Iff.rfl

@[simp]
theorem linkedCongR_r {α : Type u} {β : Type v} {A : SymAlg α} {B : SymAlg β}
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R) (hSub : IsSubdirect R) (b₁ b₂ : β) :
    (linkedCongR hR hSub).r b₁ b₂ ↔
      ∃ n : ℕ, (b₁, b₂) ∈ relPow (SetRel.comp (SetRel.inv R) R) n := Iff.rfl

theorem linkedCongL_top_iff_isLinked {α : Type u} {β : Type v} [Finite α]
    {A : SymAlg α} {B : SymAlg β} {R : Set (α × β)}
    (hR : (A.prod B).IsSubalg R) (hSub : IsSubdirect R) :
    linkedCongL hR hSub = SymCong.top A ↔ IsLinked R := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hrefl : ∀ a, (a, a) ∈ SetRel.comp R (SetRel.inv R) := fun a =>
    let ⟨b, hb⟩ := hSub.1 a; ⟨b, hb, hb⟩
  refine ⟨fun htop => ?_, fun ⟨d, _, hd⟩ => ?_⟩
  · have hall : ∀ p : α × α, ∃ n : ℕ, p ∈ relPow (SetRel.comp R (SetRel.inv R)) n := fun p =>
      show (linkedCongL hR hSub).r p.1 p.2 by rw [htop, SymCong.top_r]; trivial
    choose n hn using hall
    refine ⟨max 1 (Finset.univ.sup n), by omega, Set.eq_univ_of_forall fun p =>
      relPow_mono_of_refl hrefl
        ((Finset.le_sup (Finset.mem_univ p)).trans (le_max_right _ _)) (hn p)⟩
  · ext x y
    exact ⟨fun _ => trivial, fun _ => ⟨d, by rw [hd]; trivial⟩⟩

private theorem relPow_link_step {α : Type u} {β : Type v} {R : Set (α × β)} :
    ∀ (n : ℕ) {x₁ x₂ : α} {y₁ y₂ : β}, (x₁, y₁) ∈ R → (x₂, y₂) ∈ R →
      (x₁, x₂) ∈ relPow (SetRel.comp R (SetRel.inv R)) n →
      (y₁, y₂) ∈ relPow (SetRel.comp (SetRel.inv R) R) (n + 1)
  | 0, _, _, y₁, _, h₁, h₂, h => by cases h; exact ⟨y₁, rfl, ⟨_, h₁, h₂⟩⟩
  | n + 1, _, x₂, _, _, h₁, h₂, ⟨_, hx', ⟨y', hy'1, hy'2⟩⟩ =>
    ⟨y', relPow_link_step n h₁ hy'1 hx', ⟨x₂, hy'2, h₂⟩⟩

theorem linkedCongL_iff_linkedCongR {α : Type u} {β : Type v}
    {A : SymAlg α} {B : SymAlg β} {R : Set (α × β)}
    (hR : (A.prod B).IsSubalg R) (hSub : IsSubdirect R)
    {a₁ a₂ : α} {b₁ b₂ : β} (h₁ : (a₁, b₁) ∈ R) (h₂ : (a₂, b₂) ∈ R) :
    (linkedCongL hR hSub).r a₁ a₂ ↔ (linkedCongR hR hSub).r b₁ b₂ :=
  ⟨fun ⟨n, hn⟩ => ⟨n + 1, relPow_link_step n h₁ h₂ hn⟩,
    fun ⟨n, hn⟩ => ⟨n + 1, relPow_link_step (R := SetRel.inv R) n h₁ h₂ hn⟩⟩

/-- The direct product of two finite `IsAbsFree23` algebras is `IsAbsFree23`. -/
theorem IsAbsFree23.prod {α : Type u} {β : Type v} [Finite α] [Finite β]
    {A : SymAlg α} {B : SymAlg β} (hA : IsAbsFree23 A) (hB : IsAbsFree23 B) :
    IsAbsFree23 (A.prod B) := by
  intro k hk S hSne hSneU ⟨t, ht⟩
  obtain ⟨⟨a₀, b₀⟩, hab₀⟩ := hSne
  have : Nonempty α := ⟨a₀⟩
  have : Nonempty β := ⟨b₀⟩
  have hSub : IsSubdirect S :=
    ⟨fun a => by
       have hS1 : (SymHom.fst A B).toFun '' S = Set.univ := by
         by_contra hne
         exact hA k hk ((SymHom.fst A B).toFun '' S) ⟨a₀, ⟨(a₀, b₀), hab₀, rfl⟩⟩ hne
           ⟨t, ht.image (SymHom.fst A B) Prod.fst_surjective⟩
       obtain ⟨⟨_, b⟩, hab, rfl⟩ : a ∈ Prod.fst '' S := by
         rw [← SymHom.fst_toFun A B, hS1]; trivial
       exact ⟨b, hab⟩,
     fun b => by
       have hS2 : (SymHom.snd A B).toFun '' S = Set.univ := by
         by_contra hne
         exact hB k hk ((SymHom.snd A B).toFun '' S) ⟨b₀, ⟨(a₀, b₀), hab₀, rfl⟩⟩ hne
           ⟨t, ht.image (SymHom.snd A B) Prod.snd_surjective⟩
       obtain ⟨⟨a, _⟩, hab, rfl⟩ : b ∈ Prod.snd '' S := by
         rw [← SymHom.snd_toFun A B, hS2]; trivial
       exact ⟨a, hab⟩⟩
  by_cases hlink : IsLinked S
  · exact hSneU (subdirect_linked_eq_univ hA hB ht.1 hSub hlink)
  · let θ := linkedCongL ht.1 hSub
    let η := linkedCongR ht.1 hSub
    have hηne : η ≠ SymCong.top B := fun htop =>
      hlink <| (linkedCongL_top_iff_isLinked ht.1 hSub).mp <| by
        ext a₁ a₂
        exact ⟨fun _ => trivial, fun _ => by
          obtain ⟨b₁, hb₁⟩ := hSub.1 a₁
          obtain ⟨b₂, hb₂⟩ := hSub.1 a₂
          exact (linkedCongL_iff_linkedCongR ht.1 hSub hb₁ hb₂).mpr
            (by rw [show linkedCongR ht.1 hSub = SymCong.top B from htop]; trivial)⟩
    let qHom : SymHom (A.prod B) (θ.quotAlg.prod η.quotAlg) :=
      { toFun := fun p => (θ.mkHom.toFun p.1, η.mkHom.toFun p.2)
        map_op := fun hr x =>
          Prod.ext (θ.mkHom.map_op hr (Prod.fst ∘ x)) (η.mkHom.map_op hr (Prod.snd ∘ x)) }
    have hSq : IsAbsorbingBy (θ.quotAlg.prod η.quotAlg) t (qHom.toFun '' S) :=
      ht.image qHom fun ⟨qa, qb⟩ =>
        let ⟨a, ha⟩ := θ.mkHom_surjective qa
        let ⟨b, hb⟩ := η.mkHom_surjective qb
        ⟨(a, b), Prod.ext ha hb⟩
    let qb₀ := η.mkHom.toFun b₀
    have hsing_abs : IsAbsorbing η.quotAlg k {qb₀} := by
      refine ⟨t, IdemAlg.isSubalg_singleton _ qb₀, IdemAlg.isSubalg_univ _, Set.subset_univ _,
        fun y j _ hy => ?_⟩
      have hmem := hSq.2.2.2 (fun i => (θ.mkHom.toFun a₀, y i)) j (fun _ => trivial)
        fun i hi => ⟨(a₀, b₀), hab₀, Prod.ext rfl (hy i hi).symm⟩
      rw [show (θ.quotAlg.prod η.quotAlg).eval t _ = _ from
        IdemAlg.eval_prod θ.quotAlg.toIdemAlg η.quotAlg.toIdemAlg t _] at hmem
      change (θ.quotAlg.eval t (fun _ => θ.mkHom.toFun a₀), η.quotAlg.eval t y) ∈ _ at hmem
      rw [IdemAlg.eval_const] at hmem
      obtain ⟨⟨a', b'⟩, hab', hEq⟩ := hmem
      have hηeq := (linkedCongL_iff_linkedCongR ht.1 hSub hab' hab₀).mp
        (θ.mkHom_eq_iff.mp (congrArg Prod.fst hEq))
      exact (congrArg Prod.snd hEq).symm.trans (η.mkHom_eq_iff.mpr hηeq)
    have hneU_sing : ({qb₀} : Set (Quotient η.toSetoid)) ≠ Set.univ := fun hU => hηne <| by
      ext b₁ b₂
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      have hmem : ∀ b, η.mkHom.toFun b = qb₀ := fun b =>
        show η.mkHom.toFun b ∈ ({qb₀} : Set _) from hU.symm ▸ trivial
      exact η.mkHom_eq_iff.mp ((hmem b₁).trans (hmem b₂).symm)
    exact (hB.of_surj η.mkHom η.mkHom_surjective) k hk {qb₀} ⟨qb₀, rfl⟩ hneU_sing hsing_abs

/-- Every finite indexed product of finite `IsAbsFree23` algebras is `IsAbsFree23`. -/
theorem IsAbsFree23.pi {ι : Type u} [Finite ι] {β : ι → Type v}
    [∀ i, Finite (β i)] {F : ∀ i, SymAlg (β i)} (hF : ∀ i, IsAbsFree23 (F i)) :
    IsAbsFree23 (SymAlg.pi F) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hfin : ∀ s : Finset ι, IsAbsFree23 (SymAlg.pi fun i : ↥s => F i.val) := by
    intro s; induction s using Finset.induction with
    | empty =>
      have : Subsingleton (∀ i : ↥(∅ : Finset ι), β i.val) :=
        ⟨fun _ _ => funext fun i => (Finset.notMem_empty i.val i.property).elim⟩
      exact IsAbsFree23.of_subsingleton _
    | @insert a s _ ih =>
      have : ∀ i : ↥s, Fintype (β i.val) := fun _ => Fintype.ofFinite _
      have : Finite (∀ i : ↥s, β i.val) := Fintype.finite inferInstance
      let φ : SymHom ((F a).prod (SymAlg.pi fun i : ↥s => F i.val))
          (SymAlg.pi fun i : ↥(insert a s) => F i.val) :=
        { toFun := fun p i =>
            if h : i.val = a then Eq.rec (motive := fun x _ => β x) p.1 h.symm
            else p.2 ⟨i.val, (Finset.mem_insert.mp i.property).resolve_left h⟩
          map_op := fun g x => funext fun ⟨iv, hi⟩ => by
            by_cases h : iv = a
            · subst h; simp [SymAlg.prod, SymAlg.pi]; rfl
            · simp [h, SymAlg.prod, SymAlg.pi] }
      have hφ_surj : Function.Surjective φ.toFun := fun z =>
        ⟨(z ⟨a, Finset.mem_insert_self a s⟩,
          fun i => z ⟨i.val, Finset.mem_insert_of_mem i.property⟩),
          funext fun ⟨iv, hi⟩ => by
            by_cases h : iv = a
            · subst h; simp [φ]
            · simp [φ, h]⟩
      exact ((hF a).prod ih).of_surj φ hφ_surj
  let ψ : SymHom (SymAlg.pi fun i : ↥(Finset.univ : Finset ι) => F i.val) (SymAlg.pi F) :=
    { toFun := fun z i => z ⟨i, Finset.mem_univ i⟩
      map_op := fun _ _ => rfl }
  exact (hfin Finset.univ).of_surj ψ fun z => ⟨fun i => z i.val, rfl⟩

end Cslib.Logic.Polymorphism
