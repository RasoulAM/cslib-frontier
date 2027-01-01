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

/-!
# Typed Global Strong Subalgebras: Anchored Bridge Transfer

Internal submodule (imported privately by `CslibFrontier.Logics.Polymorphism.StrongSubalgTypes`,
never re-exported) implementing the anchored-bridge and Mal'cev-identity route for propagating
linearity across congruence bridges on finite Taylor algebras, together with the self-bridge
cover and dissenter properties (`linear_cover`, `linear_dissenter`).

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.linear_cover`
* `Cslib.Logic.Polymorphism.IdemAlg.linear_dissenter`
* `Cslib.Logic.Polymorphism.IdemAlg.isLinearCong_of_anchoredBridge`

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

/-! ### Unswapped bridge relations and anchored construction (file-local) -/

/-- A congruence-bridge-like relation without the coordinate-swap symmetry axiom, used during
anchoring and cover restriction before resymmetrizing into a full `IsCongBridge`. -/
structure RawBridge {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    (A : IdemAlg sig α) (B : IdemAlg sig β) (s : SetRel α α) (t : SetRel β β)
    (D : SetRel (α × α) (β × β)) : Prop where
  sub : ((A.prod A).prod (B.prod B)).IsSubalg D
  sat : ∀ a b i j c d k l, ((a, b), (c, d)) ∈ D → (a, i) ∈ s → (b, j) ∈ s →
    (c, k) ∈ t → (d, l) ∈ t → ((i, j), (k, l)) ∈ D
  mem : ∀ a b c d, ((a, b), (c, d)) ∈ D → ((a, b) ∈ s ↔ (c, d) ∈ t)
  dl : ∀ a, ∃ c, ((a, a), (c, c)) ∈ D
  dr : ∀ c, ∃ a, ((a, a), (c, c)) ∈ D
  ne : ∃ a b c d, ((a, b), (c, d)) ∈ D ∧ (a, b) ∉ s

/-- Forget swap symmetry of a congruence bridge. -/
theorem rawBridge_of_isCongBridge {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    {A : IdemAlg sig α} {B : IdemAlg sig β} {s : SetRel α α} {t : SetRel β β}
    {D : SetRel (α × α) (β × β)} (h : IsCongBridge A B s t D) : RawBridge A B s t D :=
  ⟨h.isSubalg, h.saturated, h.mem_iff, h.diag_left, h.diag_right, h.nontrivial⟩

/-- Reverse a `RawBridge` by swapping its left and right pair blocks. -/
theorem RawBridge.reverse {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    {A : IdemAlg sig α} {B : IdemAlg sig β} {s : SetRel α α} {t : SetRel β β}
    {D : SetRel (α × α) (β × β)} (h : RawBridge A B s t D) : RawBridge B A t s D.inv := by
  obtain ⟨a, b, c, d, u, v⟩ := h.ne
  exact ⟨isSubalg_inv h.sub,
    fun _ _ _ _ _ _ _ _ r i j k l => h.sat _ _ _ _ _ _ _ _ r k l i j,
    fun _ _ _ _ r => (h.mem _ _ _ _ r).symm, h.dr, h.dl,
    ⟨c, d, a, b, u, fun e => v ((h.mem _ _ _ _ u).mpr e)⟩⟩

/-- Every pair in `A.irredCongCover s` lies in the left projection of a `RawBridge`. -/
theorem RawBridge.proj {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    {A : IdemAlg sig α} {B : IdemAlg sig β} {s : SetRel α α} {t : SetRel β β}
    {D : SetRel (α × α) (β × β)} (h : RawBridge A B s t D)
    (hs : ∀ a, (a, a) ∈ s) (ht : ∀ b, (b, b) ∈ t)
    {a b : α} (hab : (a, b) ∈ A.irredCongCover s) : ∃ z, ((a, b), z) ∈ D := by
  apply Set.sInter_subset_of_mem (t := {p | ∃ z, (p, z) ∈ D}) ?_ hab
  refine ⟨fun _ f x hx => ?_, fun _ _ _ _ ⟨⟨c, d⟩, u⟩ e f =>
      ⟨(c, d), h.sat _ _ _ _ _ _ _ _ u e f (ht _) (ht _)⟩, fun ⟨i, j⟩ hij => ?_, fun w => ?_⟩
  · choose z hz using hx
    exact ⟨_, h.sub.op_mem f (fun i => (x i, z i)) hz⟩
  · obtain ⟨k, u⟩ := h.dl i
    exact ⟨(k, k), h.sat _ _ _ _ _ _ _ _ u (hs _) hij (ht _) (ht _)⟩
  · obtain ⟨i, j, k, l, u, v⟩ := h.ne
    exact v (w ⟨(k, l), u⟩)

/-- Restrict the left pair of a `RawBridge` to `A.irredCongCover s`. -/
theorem RawBridge.cut {sig : AlgSig.{w}} {α : Type u} {β : Type v} [Finite α]
    {A : IdemAlg sig α} {B : IdemAlg sig β} {s : SetRel α α} {t : SetRel β β}
    {D : SetRel (α × α) (β × β)} (h : RawBridge A B s t D)
    (hs : A.IsIrredCong s) (ht : B.IsCong t) :
    RawBridge A B s t {p | p ∈ D ∧ p.1 ∈ A.irredCongCover s} := by
  obtain ⟨hc, hstab, hss, _⟩ := irredCongCover_spec hs
  obtain ⟨⟨a, b⟩, u, v⟩ := Set.exists_of_ssubset hss
  obtain ⟨⟨c, d⟩, r⟩ := h.proj hs.1.1.refl ht.1.refl u
  exact ⟨fun _ f x hx => ⟨h.sub.op_mem f x (fun i => (hx i).1),
      hc.op_mem f (fun i => (x i).1) (fun i => (hx i).2)⟩,
    fun _ _ _ _ _ _ _ _ w i j k l =>
      ⟨h.sat _ _ _ _ _ _ _ _ w.1 i j k l, hstab _ _ _ _ w.2 i j⟩,
    fun _ _ _ _ w => h.mem _ _ _ _ w.1,
    fun x => let ⟨y, z⟩ := h.dl x; ⟨y, z, hss.subset (hs.1.1.refl _)⟩,
    fun y => let ⟨x, z⟩ := h.dr y; ⟨x, z, hss.subset (hs.1.1.refl _)⟩,
    ⟨a, b, c, d, ⟨r, u⟩, v⟩⟩

/-- When `bridgeDiag D` is single-valued modulo `t`, extract a `RawBridge` anchored to
`bridgeDiag D` on the first entries of each pair. -/
theorem anchor_rawBridge {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    {A : IdemAlg sig α} {B : IdemAlg sig β} {s : SetRel α α} {t : SetRel β β}
    {D : SetRel (α × α) (β × β)} (hs : A.IsCong s) (ht : B.IsCong t)
    (h : IsCongBridge A B s t D)
    (hu : ∀ a c d, (a, c) ∈ bridgeDiag D → (a, d) ∈ bridgeDiag D → (c, d) ∈ t) :
    ∃ R, RawBridge A B s t R ∧ ∀ a b c d, ((a, b), (c, d)) ∈ R → (a, c) ∈ bridgeDiag D := by
  have hd : (A.prod B).IsSubalg (bridgeDiag D) := fun _ g x hx =>
    h.isSubalg.op_mem g (fun i => (((x i).1, (x i).1), ((x i).2, (x i).2))) hx
  have st : ∀ a c i k, (a, c) ∈ bridgeDiag D → (a, i) ∈ s → (c, k) ∈ t →
      (i, k) ∈ bridgeDiag D :=
    fun _ _ _ _ u v w => h.saturated _ _ _ _ _ _ _ _ u v v w w
  by_cases hit : ∃ a b c d, ((a, b), (c, d)) ∈ D ∧ (a, c) ∈ bridgeDiag D ∧ (a, b) ∉ s
  · obtain ⟨a, b, c, d, u, v, w⟩ := hit
    refine ⟨{p | p ∈ D ∧ (p.1.1, p.2.1) ∈ bridgeDiag D}, ⟨?_, ?_, fun _ _ _ _ r =>
      h.mem_iff _ _ _ _ r.1, fun i => let ⟨j, z⟩ := h.diag_left i; ⟨j, z, z⟩,
      fun j => let ⟨i, z⟩ := h.diag_right j; ⟨i, z, z⟩, ⟨a, b, c, d, ⟨u, v⟩, w⟩⟩,
      fun _ _ _ _ r => r.2⟩
    · exact fun _ g x hx => ⟨h.isSubalg.op_mem g x (fun i => (hx i).1),
        hd.op_mem g (fun i => ((x i).1.1, (x i).2.1)) (fun i => (hx i).2)⟩
    · exact fun _ _ _ _ _ _ _ _ r i j k l =>
        ⟨h.saturated _ _ _ _ _ _ _ _ r.1 i j k l, st _ _ _ _ r.2 i k⟩
  obtain ⟨a, b, c, d, u, v⟩ := h.nontrivial
  obtain ⟨e, w⟩ := h.diag_left a
  refine ⟨{p | (p.1.1, p.2.1) ∈ bridgeDiag D ∧ ∃ z, (p.1, (p.2.2, z)) ∈ D},
    ⟨?_, ?_, ?_, fun i => let ⟨j, z⟩ := h.diag_left i; ⟨j, z, j, z⟩,
    fun j => let ⟨i, z⟩ := h.diag_right j; ⟨i, z, j, z⟩, ⟨a, b, e, c, ⟨w, d, u⟩, v⟩⟩,
    fun _ _ _ _ r => r.1⟩
  · intro _ g x hx; choose z hz using fun i => (hx i).2
    exact ⟨hd.op_mem g (fun i => ((x i).1.1, (x i).2.1)) (fun i => (hx i).1), B.op g z,
      h.isSubalg.op_mem g (fun i => ((x i).1, ((x i).2.2, z i))) hz⟩
  · rintro _ _ _ _ _ _ _ _ ⟨j, z, r⟩ e₁ e₂ e₃ e₄
    exact ⟨st _ _ _ _ j e₁ e₃, z, h.saturated _ _ _ _ _ _ _ _ r e₁ e₂ e₄ (ht.1.refl _)⟩
  · rintro i j k l ⟨g, z, r⟩
    refine ⟨fun ij => hu i k l g (h.saturated i j i i l z l l r (hs.1.refl i) (hs.1.symm ij)
        (ht.1.refl l) (ht.1.symm ((h.mem_iff _ _ _ _ r).mp ij))),
      fun kl => Classical.byContradiction fun ne =>
        hit ⟨i, j, l, z, r, st i k i l g (hs.1.refl i) kl, ne⟩⟩

/-- Uniqueness of the fourth entry modulo `t` for an anchored relation preserved by a ternary
operation satisfying the Mal'cev identity on the left modulo `s`. -/
theorem anchored_unique {α : Type u} {β : Type v} {s : SetRel α α} {t : SetRel β β}
    (hs : Equivalence fun x y => (x, y) ∈ s)
    (ht : Equivalence fun x y => (x, y) ∈ t)
    (R : α → α → β → β → Prop)
    (mem : ∀ a b c d, R a b c d → ((a, b) ∈ s ↔ (c, d) ∈ t))
    (anchor : ∀ a b c d, R a b c d → R a a c c)
    (rev : ∀ a b c d, R a b c d → ∃ x y, R x y d c)
    (sat : ∀ a b c d i j, R a b c d → (c, i) ∈ t → (d, j) ∈ t → R a b i j)
    (p : α → α → α → α) (q : β → β → β → β)
    (hp : ∀ a b c d, R a b c d → (p b b a, a) ∈ s ∧ (p a b b, a) ∈ s)
    (hq : ∀ x, q x x x = x)
    (op : ∀ {a b c d e f g h i j k l}, R a b c d → R e f g h → R i j k l →
      R (p a e i) (p b f j) (q c g k) (q d h l)) :
    ∀ a b c d e, R a b c d → R a b c e → (d, e) ∈ t := by
  have law (a b c d) (h : R a b c d) : (q d d c, c) ∈ t ∧ (q c d d, c) ∈ t := by
    have u := anchor a b c d h
    have v := (mem _ _ _ _ (op h h u)).mp
    have z := (mem _ _ _ _ (op u h h)).mp
    have hh := hp a a c c u
    rw [hq c] at v z
    exact ⟨ht.symm (v (hs.trans hh.1 (hs.symm (hp a b c d h).1))),
      ht.symm (z (hs.trans hh.1 (hs.symm (hp a b c d h).2)))⟩
  intro a b c d e hd he
  obtain ⟨x, y, hx⟩ := rev a b c d hd
  have hz := anchor x y d c hx
  have hcd := (law _ _ _ _ hx).1
  have hed : (q e d d, e) ∈ t := by
    obtain ⟨u, v, hu⟩ := rev a b c e he
    have h := op hx (anchor a b c d hd) he
    obtain ⟨r, z, hr⟩ := rev _ _ d e (sat _ _ _ _ d e h (law _ _ _ _ hx).2 (law _ _ _ _ hu).1)
    exact (law _ _ _ _ hr).2
  have h₁ := mem _ _ _ _ (op hd hd hz)
  have h₂ := mem _ _ _ _ (op he hd hz)
  rw [hq d] at h₁
  exact ht.trans (ht.symm hcd) (ht.trans (h₂.mp (h₁.mpr hcd)) hed)

/-- Resymmetrize a reflexive, saturated, `t`-separating 4-ary subalgebra `T` into a self-bridge
on `(B, t)` whose diagonal trace strictly contains `t`. -/
theorem selfBridge_of_symmCore {sig : AlgSig.{w}} {β : Type v}
    {B : IdemAlg sig β} {t : SetRel β β} {T : SetRel (β × β) (β × β)}
    (hT : ((B.prod B).prod (B.prod B)).IsSubalg T)
    (ts : ∀ c d i j y, ((c, d), y) ∈ T → (c, i) ∈ t → (d, j) ∈ t → ((i, j), y) ∈ T)
    (tm : ∀ c d e f, ((c, d), (e, f)) ∈ T → ((c, d) ∈ t ↔ (e, f) ∈ t))
    (td : ∀ c, ((c, c), (c, c)) ∈ T)
    {c d : β} (hn : (c, d) ∉ t)
    (hl₁ : ∃ r, ((c, d), r) ∈ T)
    (hl₂ : ∃ r, ((d, c), r) ∈ T)
    (cross : ((c, c), (d, d)) ∈ T) :
    ∃ D : SetRel (β × β) (β × β), IsCongBridge B B t t D ∧ t ⊂ bridgeDiag D := by
  let S := T.comp T.inv
  let D : SetRel (β × β) (β × β) := {p | p ∈ S ∧ (p.1.swap, p.2.swap) ∈ S}
  have hS := isSubalg_comp hT (isSubalg_inv hT)
  have ss : ∀ c d e f i j k l, ((c, d), (e, f)) ∈ S → (c, i) ∈ t → (d, j) ∈ t →
      (e, k) ∈ t → (f, l) ∈ t → ((i, j), (k, l)) ∈ S := by
    rintro _ _ _ _ _ _ _ _ ⟨y, u, v⟩ h₁ h₂ h₃ h₄
    exact ⟨y, ts _ _ _ _ _ u h₁ h₂, ts _ _ _ _ _ v h₃ h₄⟩
  have dd (x) : ((x, x), (x, x)) ∈ D := ⟨⟨(x, x), td x, td x⟩, ⟨(x, x), td x, td x⟩⟩
  obtain ⟨r₁, hr₁⟩ := hl₁
  obtain ⟨r₂, hr₂⟩ := hl₂
  refine ⟨D, ⟨fun _ g z u => ⟨hS.op_mem g z (fun i => (u i).1),
      hS.op_mem g (fun i => ((z i).1.swap, (z i).2.swap)) (fun i => (u i).2)⟩,
    fun _ _ _ _ _ _ _ _ h u v w z =>
      ⟨ss _ _ _ _ _ _ _ _ h.1 u v w z, ss _ _ _ _ _ _ _ _ h.2 v u z w⟩,
    fun i j k l ⟨⟨⟨r, z⟩, u, v⟩, _⟩ => (tm i j r z u).trans (tm k l r z v).symm,
    fun i => ⟨i, dd i⟩, fun i => ⟨i, dd i⟩, fun _ _ _ _ u => ⟨u.2, u.1⟩,
    ⟨c, d, c, d, ⟨⟨r₁, hr₁, hr₁⟩, ⟨r₂, hr₂, hr₂⟩⟩, hn⟩⟩, fun ⟨i, j⟩ hij => ?_, fun hsub => ?_⟩
  · have hji := ts i i j j (i, i) (td i) hij hij
    exact ⟨⟨(i, i), td i, hji⟩, ⟨(i, i), td i, hji⟩⟩
  · exact hn (hsub ⟨⟨(d, d), cross, td d⟩, ⟨(d, d), cross, td d⟩⟩)

/-- Construct a self-bridge witnessing linearity of `t` from an anchored, reversible, flippable,
and fourth-entry-unique 4-ary relation `R` linking `(A, s)` and `(B, t)`. -/
theorem anchored_bridge {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    {A : IdemAlg sig α} {B : IdemAlg sig β} {s : SetRel α α} {t : SetRel β β} (ht : B.IsCong t)
    (R : α → α → β → β → Prop)
    (sub : ∀ {n} (g : sig.toLanguage.Functions n) (x y : Fin n → α) (z w : Fin n → β),
      (∀ i, R (x i) (y i) (z i) (w i)) → R (A.op g x) (A.op g y) (B.op g z) (B.op g w))
    (satL : ∀ b a g c f, R b g c f → (b, a) ∈ s → R a g c f)
    (sat : ∀ a b b' c d c' d', R a b c d → (b, b') ∈ s → (c, c') ∈ t → (d, d') ∈ t →
      R a b' c' d')
    (hs : Equivalence fun x y => (x, y) ∈ s)
    (mem : ∀ a b c d, R a b c d → ((a, b) ∈ s ↔ (c, d) ∈ t))
    (anchor : ∀ a b c d, R a b c d → R a a c c)
    (diag : ∀ c, ∃ a, R a a c c)
    (rev : ∀ a b c d, R a b c d → ∃ x y, R x y d c)
    (flip : ∀ a b c d, R a b c d → ∃ e, R b a c e)
    (hne : ∃ a b c d, R a b c d ∧ (c, d) ∉ t)
    (uniq : ∀ a b c d e, R a b c d → R a b c e → (d, e) ∈ t) :
    ∃ D : SetRel (β × β) (β × β), IsCongBridge B B t t D ∧ t ⊂ bridgeDiag D := by
  let Z : SetRel (β × β) (β × β) := {p | ∃ a b g, R a b p.1.1 p.1.2 ∧
    R a g p.1.1 p.2.1 ∧ R b g p.1.1 p.2.2}
  have hz : ((B.prod B).prod (B.prod B)).IsSubalg Z := by
    intro _ o x hx
    choose a b g hab hag hbg using hx
    exact ⟨A.op o a, A.op o b, A.op o g, sub o a b _ _ hab, sub o a g _ _ hag, sub o b g _ _ hbg⟩
  have zs : ∀ c d e f i j k l, ((c, d), (e, f)) ∈ Z → (c, i) ∈ t → (d, j) ∈ t →
      (e, k) ∈ t → (f, l) ∈ t → ((i, j), (k, l)) ∈ Z := by
    rintro _ _ _ _ _ _ _ _ ⟨a, b, g, u, v, z⟩ h₁ h₂ h₃ h₄
    exact ⟨a, b, g, sat _ _ _ _ _ _ _ u (hs.refl _) h₁ h₂,
      sat _ _ _ _ _ _ _ v (hs.refl _) h₁ h₃, sat _ _ _ _ _ _ _ z (hs.refl _) h₁ h₄⟩
  have zm : ∀ c d e f, ((c, d), (e, f)) ∈ Z → (c, d) ∈ t → (e, f) ∈ t := by
    rintro c d e f ⟨a, b, g, u, v, z⟩ h
    exact uniq a g c e f v (satL b a g c f z (hs.symm ((mem a b c d u).mpr h)))
  obtain ⟨a, b, c, d, h, hn⟩ := hne
  obtain ⟨e, he⟩ := flip a b c d h
  obtain ⟨x, y, hxy⟩ := rev a b c d h
  obtain ⟨f, hf⟩ := flip x y d c hxy
  have mk (i j k l r) (u : R i j k l) (v : R j i k r) : ((k, l), (k, r)) ∈ Z ∩ Z.inv :=
    ⟨⟨i, j, i, u, anchor _ _ _ _ u, v⟩, ⟨j, i, j, v, anchor _ _ _ _ v, u⟩⟩
  refine selfBridge_of_symmCore (hz.inter (isSubalg_inv hz))
    (fun _ _ _ _ y r u v => ⟨zs _ _ _ _ _ _ _ _ r.1 u v (ht.1.refl y.1) (ht.1.refl y.2),
      zs _ _ _ _ _ _ _ _ r.2 (ht.1.refl y.1) (ht.1.refl y.2) u v⟩)
    (fun _ _ _ _ r => ⟨zm _ _ _ _ r.1, zm _ _ _ _ r.2⟩)
    (fun q => let ⟨p, hp⟩ := diag q; ⟨⟨p, p, p, hp, hp, hp⟩, ⟨p, p, p, hp, hp, hp⟩⟩)
    hn ⟨(c, e), mk _ _ _ _ _ h he⟩ ⟨(d, f), mk _ _ _ _ _ hxy hf⟩
    ⟨⟨a, a, b, anchor _ _ _ _ h, h, h⟩, ⟨x, x, y, anchor _ _ _ _ hxy, hxy, hxy⟩⟩

/-- On any pair bridged symmetrically and diagonally by a reflexive self-bridge `P`, a special WNU
term returns the dissenting entry modulo `s`. -/
theorem dissenter_of_selfBridge {sig : AlgSig.{w}} {α : Type u} {A : IdemAlg sig α}
    {s : SetRel α α} (hs : A.IsCong s) {P : SetRel (α × α) (α × α)}
    (hP : IsCongBridge A A s s P) (hr : ∀ a, ((a, a), (a, a)) ∈ P)
    {m : ℕ} {t : sig.toLanguage.Term (Fin m)} (hw : A.IsSpecialWNUTerm t)
    {b c : α} (hpair : ((b, c), (b, c)) ∈ P) (hdiag : ((b, b), (c, c)) ∈ P) (i : Fin m) :
    (A.eval t (Function.update (fun _ => c) i b), b) ∈ s := by
  have op (x y z u : Fin m → α) (h : ∀ j, ((x j, y j), (z j, u j)) ∈ P) :
      ((A.eval t x, A.eval t y), (A.eval t z, A.eval t u)) ∈ P := by
    simpa only [eval_prod, Function.comp_def] using
      hP.isSubalg.eval_mem t (x := fun j => ((x j, y j), (z j, u j))) h
  let d := A.eval t (Function.update (fun _ => c) i b)
  have hd (j : Fin m) : A.eval t (Function.update (fun _ => c) j b) = d := hw.1.2 c b j i
  have he (j : Fin m) : A.eval t (Function.update (fun _ => c) j d) = d :=
    (hd j ▸ hw.2 c b j : _)
  have hbd : ((b, d), (b, d)) ∈ P := by
    simpa only [d, eval_const] using op (fun _ => b) (Function.update (fun _ => c) i b)
      (fun _ => b) (Function.update (fun _ => c) i b) (fun j => by
        by_cases e : j = i
        · simpa only [e, Function.update_self] using hr b
        · simpa only [Function.update_of_ne e] using hpair)
  have hdc : ((d, d), (c, c)) ∈ P := by
    simpa only [d, eval_const] using op (Function.update (fun _ => c) i b)
      (Function.update (fun _ => c) i b) (fun _ => c) (fun _ => c) (fun j => by
        by_cases e : j = i
        · simpa only [e, Function.update_self] using hdiag
        · simpa only [Function.update_of_ne e] using hr c)
  let v : ℕ → Fin m → α := fun n j => if j.val < n then d else b
  have chain (n : ℕ) (hn : n ≤ m) : (b, A.eval t (v n)) ∈ s := by
    induction n with
    | zero => simp only [v, Nat.not_lt_zero, ↓reduceIte, eval_const, hs.1.refl]
    | succ n ih =>
      let k : Fin m := ⟨n, hn⟩
      have h := op (v n) (v (n + 1)) (Function.update (fun _ => c) k b)
        (Function.update (fun _ => c) k d) (fun j => by
          by_cases e : j = k
          · subst j; simpa [v, k] using hbd
          · rw [Function.update_of_ne e, Function.update_of_ne e]
            have hne : j.val ≠ n := fun h => e (Fin.ext h)
            by_cases hlt : j.val < n
            · simpa only [v, ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt)] using hdc
            · have hge : ¬ j.val < n + 1 := by omega
              simpa only [v, ite_eq_right hlt, ite_eq_right hge] using hdiag)
      rw [hd k, he k] at h
      exact hs.1.trans (ih (Nat.le_of_succ_le hn)) ((hP.mem_iff _ _ _ _ h).mpr (hs.1.refl d))
  exact hs.1.symm (by simpa [v, d] using chain m le_rfl)

/-- Helper tuple placing `x` at index `i`, `z` at index `j`, and `y` at all remaining indices. -/
def triUpdate {m : ℕ} (i j : Fin m) {γ : Type*} (x y z : γ) (k : Fin m) : γ :=
  if k = i then x else if k = j then z else y

public section

/-- Any self-bridge `L` whose diagonal trace strictly contains a reflexive relation `s` covers
`A.irredCongCover s` both diagonally and in its left projection. -/
theorem linear_cover {sig : AlgSig.{w}} {α : Type u}
    {A : IdemAlg sig α} {s : SetRel α α} {L : SetRel (α × α) (α × α)}
    (hs : ∀ a, (a, a) ∈ s) (h : IsCongBridge A A s s L) (hlt : s ⊂ bridgeDiag L) :
    A.irredCongCover s ⊆ bridgeDiag L ∧ ∀ p ∈ A.irredCongCover s, ∃ q, (p, q) ∈ L :=
  ⟨Set.sInter_subset_of_mem ⟨
    (fun _ g x hx => h.isSubalg.op_mem g (fun i => (((x i).1, (x i).1), ((x i).2, (x i).2))) hx),
    (fun _ _ _ _ r u v => h.saturated _ _ _ _ _ _ _ _ r u u v v), hlt⟩,
    fun _ hp => (rawBridge_of_isCongBridge h).proj hs hs hp⟩

/-- Every special WNU term acts as a dissenter modulo `s` on pairs in `A.irredCongCover s`
whenever `s` is a linear congruence on `A`. -/
theorem linear_dissenter {sig : AlgSig.{w}} {α : Type u}
    {A : IdemAlg sig α} {s : SetRel α α} (hs : A.IsLinearCong s)
    {m : ℕ} {w : sig.toLanguage.Term (Fin m)}
    (hw : A.IsSpecialWNUTerm w) {a b : α} (h : (a, b) ∈ A.irredCongCover s) (i : Fin m) :
    (A.eval w (Function.update (fun _ => b) i a), a) ∈ s := by
  obtain ⟨hir, L, hL, hlt⟩ := hs
  have r := hir.1.1.refl
  have hP := (IsCongBridge.comp_of_isIrredCong hir hL hL.symm).1
  have hd : ∀ x, ((x, x), (x, x)) ∈ L := fun x => hlt.subset (r x)
  obtain ⟨z, hz⟩ := (linear_cover r hL hlt).2 _ h
  exact dissenter_of_selfBridge hir.1 hP (fun x => ⟨(x, x), hd x, hd x⟩) hw
    ⟨z, hz, hz⟩ ⟨(b, b), (linear_cover r hL hlt).1 h, hd b⟩ i

end

/-- Transfer linearity of `s` to `t` across a cover-restricted, reversible, flippable, anchored
`RawBridge` using the ternary Mal'cev term built from a special WNU term of `A`. -/
theorem anchored_from_rawBridge {sig : AlgSig.{w}} {α : Type u} {β : Type v} [Finite α]
    {A : IdemAlg sig α} {B : IdemAlg sig β} {s : SetRel α α} {t : SetRel β β}
    {D : SetRel (α × α) (β × β)} (hA : A.HasTaylorTerm) (hs : A.IsLinearCong s)
    (ht : B.IsIrredCong t) (h : RawBridge A B s t D)
    (hcover : ∀ a b c d, ((a, b), (c, d)) ∈ D → (a, b) ∈ A.irredCongCover s)
    (hrev : ∀ a b c d, ((a, b), (c, d)) ∈ D → ∃ x y, ((x, y), (d, c)) ∈ D)
    (hflip : ∀ a b c d, ((a, b), (c, d)) ∈ D → ∃ e, ((b, a), (c, e)) ∈ D)
    (ha : ∀ a b c d, ((a, b), (c, d)) ∈ D → ((a, a), (c, c)) ∈ D) : B.IsLinearCong t := by
  let R := fun a b c d => ((a, b), (c, d)) ∈ D
  have rs := hs.1.1.1
  have rt := ht.1.1
  obtain ⟨a, b, c, d, u, v⟩ := h.ne
  refine ⟨ht, anchored_bridge (A := A) ht.1 R (fun g x y z w r =>
      h.sub.op_mem g (fun i => ((x i, y i), (z i, w i))) r)
    (fun _ _ _ _ _ r i => h.sat _ _ _ _ _ _ _ _ r i (rs.refl _) (rt.refl _) (rt.refl _))
    (fun _ _ _ _ _ _ _ r j k l => h.sat _ _ _ _ _ _ _ _ r (rs.refl _) j k l)
    rs h.mem ha h.dr hrev hflip ⟨a, b, c, d, u, fun e => v ((h.mem _ _ _ _ u).mpr e)⟩ ?_⟩
  obtain ⟨m, w, hw⟩ := exists_specialWNUTerm_of_hasWNUTerm A
    ((hasTaylorTerm_iff_hasWNUTerm A).mp hA)
  let i : Fin m := ⟨0, by have := hw.1.1; omega⟩
  let j : Fin m := ⟨1, hw.1.1⟩
  have hij : i ≠ j := by simp [i, j]
  refine anchored_unique rs rt R h.mem ha hrev
    (fun _ _ _ _ _ _ r k l => h.sat _ _ _ _ _ _ _ _ r (rs.refl _) (rs.refl _) k l)
    (fun x y z => A.eval w (triUpdate i j x y z))
    (fun x y z => B.eval w (triUpdate i j x y z)) ?_ ?_ ?_
  · intro x y z r hxy
    have e₁ : triUpdate i j y y x = Function.update (fun _ => y) j x := funext fun k => by
      by_cases e : k = i
      · simp [triUpdate, e, hij]
      · simp [triUpdate, e, Function.update_apply]
    have e₂ : triUpdate i j x y y = Function.update (fun _ => y) i x := funext fun k => by
      simp [triUpdate, Function.update_apply]
    rw [e₁, e₂]
    exact ⟨linear_dissenter hs hw (hcover _ _ _ _ hxy) j,
      linear_dissenter hs hw (hcover _ _ _ _ hxy) i⟩
  · intro x
    exact (congrArg (B.eval w) (funext fun k => by simp [triUpdate])).trans (B.eval_const w x)
  · intro x y z r e f g k l n o u h₁ h₂ h₃
    have zz := h.sub.eval_mem w (x := fun a => ((triUpdate i j x e l a, triUpdate i j y f n a),
      (triUpdate i j z g o a, triUpdate i j r k u a)))
      (fun a => by unfold triUpdate; split_ifs <;> assumption)
    simpa only [eval_prod, Function.comp_def] using zz

public section

/-- Transfer linearity of `s` to `t` along a congruence bridge `D` whose diagonal trace is
single-valued modulo `t` and invariant on the left under `A.irredCongCover s`. -/
theorem isLinearCong_of_anchoredBridge {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    [Finite α] [Finite β] {A : IdemAlg sig α} {B : IdemAlg sig β}
    {s : SetRel α α} {t : SetRel β β} {D : SetRel (α × α) (β × β)}
    (hA : A.HasTaylorTerm) (hs : A.IsLinearCong s) (ht : B.IsIrredCong t)
    (h : IsCongBridge A B s t D)
    (hu : ∀ a c d, (a, c) ∈ bridgeDiag D → (a, d) ∈ bridgeDiag D → (c, d) ∈ t)
    (hc : ∀ a b c, (a, b) ∈ A.irredCongCover s → (a, c) ∈ bridgeDiag D →
      (b, c) ∈ bridgeDiag D) : B.IsLinearCong t := by
  obtain ⟨W, hw, he⟩ := anchor_rawBridge hs.1.1 ht.1 h hu
  have r := ((hw.cut hs.1 ht.1).reverse.cut ht hs.1.1).reverse
  refine anchored_from_rawBridge hA hs ht r (fun _ _ _ _ u => u.1.2) ?_ ?_ ?_
  · intro a b c d u
    have v : (d, c) ∈ (B.irredCongCover t).inv := u.2
    rw [(irredCongCover_spec ht).2.2.2.1] at v
    obtain ⟨⟨x, y⟩, z⟩ := r.reverse.proj ht.1.1.refl hs.1.1.1.refl v
    exact ⟨x, y, z⟩
  · intro a b c d u
    have v : (b, a) ∈ (A.irredCongCover s).inv := u.1.2
    rw [(irredCongCover_spec hs.1).2.2.2.1] at v
    obtain ⟨⟨x, y⟩, z⟩ := r.proj hs.1.1.1.refl ht.1.1.refl v
    have hxc := hu b x c (he _ _ _ _ z.1.1) (hc a b c u.1.2 (he _ _ _ _ u.1.1))
    exact ⟨y, r.sat _ _ _ _ _ _ _ _ z (hs.1.1.1.refl _) (hs.1.1.1.refl _) hxc (ht.1.1.refl _)⟩
  · intro a b c d u
    obtain ⟨x, z⟩ := r.dl a
    have hxc := hu a x c (he _ _ _ _ z.1.1) (he _ _ _ _ u.1.1)
    exact r.sat _ _ _ _ _ _ _ _ z (hs.1.1.1.refl _) (hs.1.1.1.refl _) hxc hxc

end

end Cslib.Logic.Polymorphism.IdemAlg
