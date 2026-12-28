/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.Absorption
public import CslibFrontier.Logics.Polymorphism.Cyclic.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card

import CslibFrontier.Foundations.Algebra.AperiodicMonoid
import CslibFrontier.Foundations.Algebra.Module.SimpleEndomorphism
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel

/-!
# Absorption-Free Simple Branch of the Cyclic Term Theorem

This internal helper submodule proves the simple absorption-free case in the proof of
[Barto and Kozik][BartoKozik2012], Section 4.1 Theorem 4.2 (via Lemma 4.4, pp. 19–24): if `A` is a
finite simple absorption-free idempotent algebra admitting a Taylor term, `p > Nat.card α` is
prime, and `R ⊆ Fin p → α` is a proper nonempty cyclic subdirect subalgebra of `A.pow p`, then `R`
contains a constant tuple.

## Proof outline

1. Choose maximal `m` (`1 ≤ m < p`) with full `Fin m` projection of `R`. By `IsAbsFree.pow`,
   `HasTaylorTerm.pow`, and `subdirect_linked_eq_univ`, the projection `S ⊆ α × (Fin m → α)`
   onto `Fin (m + 1)` is not linked; simplicity of `A` collapses `linkedRel S` (via
   `IdemAlg.isSubalg_linkedRel` and `isLinked_of_linkedRel_eq_univ`) to equality, yielding a
   surjective homomorphism `g : A.pow m → A`.
2. Applying `left_center_isAbsorbing` to each coordinate-insensitivity relation shows each
   coordinate `j : Fin m` is either completely insensitive or everywhere sensitive.
3. **One essential coordinate:** `g y = h (y j₁)` for a bijection `h : α → α`. Cyclicity gives
   `h^[p] (x 0) = x 0`, which forces `h (x 0) = x 0` because `p` is prime and `p > Nat.card α`;
   since `Nat.Coprime (j₁.val + 1) p`, `x` is constant.
4. **At least two essential coordinates:** Fixing all remaining coordinates produces a binary
   quasigroup homomorphism `g₀ : A.prod A → A`. Normalizing left and right translations yields a
   commuting `UnitalLoop α`. Applying the entropic law to disjoint term slices of a Taylor term
   `t` forces every singleton slice into the loop center (first proving `S_i ⊆ S_{iᶜ} = Set.univ`),
   turning `α` into a finite `AddCommGroup` on which every operation of `A` is affine. If the
   two-sided ideal `T` of difference endomorphisms `s(x, y, z) = x + e (y - z)` were `{0}`, every
   binary affine coefficient would be idempotent, forcing every Taylor slice `e_i = 0` and thus
   `1 = 0`. Hence `T ≠ {0}`; semisimplicity of the finite primitive endomorphism subring (using
   simplicity of `A`) yields `1 ∈ T`, giving the Maltsev term `x + y - z`, which folds via
   `c * p ≡ 1 [MOD Nat.card α]` into the `p`-ary cyclic term `c • ∑ i, x i`.

## Main definitions

* `Cslib.Logic.Polymorphism.UnitalLoop`: two-sided unital quasigroup (loop) on `α`.
* `Cslib.Logic.Polymorphism.IdemAlg.CommutesWithLoop`,
  `Cslib.Logic.Polymorphism.IdemAlg.AffineGroup`,
  `Cslib.Logic.Polymorphism.IdemAlg.IsPowHom`: loop commutation, affine `AddCommGroup` structure,
  and power-homomorphism predicates shared with `CslibFrontier.Logics.Polymorphism.FourTypes`.

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.coordInsensitive_eq_empty_or_univ_of_leftCenter`: dichotomy
  (`∅` or `Set.univ`) for the coordinate-insensitivity locus of a power homomorphism under
  triviality of nonempty left centers.
* `Cslib.Logic.Polymorphism.IdemAlg.exists_commuting_unitalLoop`: a multi-essential-coordinate
  power homomorphism on a finite simple algebra induces a commuting `UnitalLoop`.
* `Cslib.Logic.Polymorphism.IdemAlg.exists_addCommGroup_of_unitalLoop`: a commuting `UnitalLoop`
  on a finite Taylor algebra upgrades to an `AffineGroup`.
* `Cslib.Logic.Polymorphism.IdemAlg.exists_const_of_cyclic_subalg_absFree`: cross-module helper
  consumed by `CslibFrontier.Logics.Polymorphism.Cyclic` for the simple absorption-free branch.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
-/

namespace Cslib.Logic.Polymorphism

open FirstOrder.Language

universe u

/-- A two-sided unital quasigroup (loop) on `α` with named structure fields. -/
public structure UnitalLoop (α : Type u) where
  /-- Binary loop operation. -/
  add : α → α → α
  /-- Two-sided identity element. -/
  zero : α
  /-- Right identity law. -/
  add_zero : ∀ x : α, add x zero = x
  /-- Left identity law. -/
  zero_add : ∀ y : α, add zero y = y
  /-- Left translation `y ↦ add x y` is bijective. -/
  add_left_bij : ∀ x : α, Function.Bijective (fun y => add x y)
  /-- Right translation `x ↦ add x y` is bijective. -/
  add_right_bij : ∀ y : α, Function.Bijective (fun x => add x y)

namespace IdemAlg

/-- Every basic operation of `A` commutes with the binary loop operation `L.add`. -/
@[expose] public def CommutesWithLoop {sig : AlgSig} {α : Type u} (A : IdemAlg sig α)
    (L : UnitalLoop α) : Prop :=
  ∀ {n : ℕ} (f : sig.toLanguage.Functions n) (x y : Fin n → α),
    A.op f (fun i => L.add (x i) (y i)) = L.add (A.op f x) (A.op f y)

private theorem CommutesWithLoop.eval_add {sig : AlgSig} {α : Type u} {A : IdemAlg sig α}
    {L : UnitalLoop α} (hL : A.CommutesWithLoop L) {k : ℕ}
    (s : sig.toLanguage.Term (Fin k)) (x y : Fin k → α) :
    A.eval s (fun j => L.add (x j) (y j)) = L.add (A.eval s x) (A.eval s y) := by
  induction s with
  | var _ => rfl
  | func fn _ ih =>
    simp only [eval, Term.realize_func, funMap_toStructure, ih]
    exact hL fn _ _

private theorem eval_subst_vec2 {sig : AlgSig} {α : Type u} (A : IdemAlg sig α) {l : ℕ}
    (t : sig.toLanguage.Term (Fin 2)) (v₀ v₁ : sig.toLanguage.Term (Fin l)) (x : Fin l → α) :
    A.eval (t.subst ![v₀, v₁]) x = A.eval t ![A.eval v₀ x, A.eval v₁ x] := by
  let _ := A.toStructure
  exact (Term.realize_subst ..).trans <|
    congrArg (A.eval t) (funext (Fin.cases rfl (Fin.cases rfl (·.elim0))))

private theorem eval_subst_vec3 {sig : AlgSig} {α : Type u} (A : IdemAlg sig α) {l : ℕ}
    (t : sig.toLanguage.Term (Fin 3)) (v₀ v₁ v₂ : sig.toLanguage.Term (Fin l)) (x : Fin l → α) :
    A.eval (t.subst ![v₀, v₁, v₂]) x = A.eval t ![A.eval v₀ x, A.eval v₁ x, A.eval v₂ x] := by
  let _ := A.toStructure
  exact (Term.realize_subst ..).trans <|
    congrArg (A.eval t) (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (·.elim0)))))

public section

/-- An `AddCommGroup` structure on `α` with which every basic operation of `A` commutes. -/
structure AffineGroup {sig : AlgSig} {α : Type u} (A : IdemAlg sig α) where
  /-- Underlying additive commutative group on `α`. -/
  grp : AddCommGroup α
  /-- Every basic operation of `A` is additive. -/
  op_add : ∀ {n : ℕ} (f : sig.toLanguage.Functions n) (x y : Fin n → α),
    A.op f (fun i => grp.add (x i) (y i)) = grp.add (A.op f x) (A.op f y)

end

/-- An additive endomorphism `r : α →+ α` is binary-realizable in `A` if some binary term
evaluates to `r x + (y - r y)`. -/
def IsBinEndo {sig : AlgSig} {α : Type u} (A : IdemAlg sig α) [AddCommGroup α]
    (r : α →+ α) : Prop :=
  ∃ q : sig.toLanguage.Term (Fin 2), ∀ x y : α,
    A.eval q ![x, y] = r x + (y - r y)

/-- An additive endomorphism `e : α →+ α` is difference-realizable in `A` if some ternary term
evaluates to `x + e (y - z)`. -/
def IsDiffEndo {sig : AlgSig} {α : Type u} (A : IdemAlg sig α) [AddCommGroup α]
    (e : α →+ α) : Prop :=
  ∃ s : sig.toLanguage.Term (Fin 3), ∀ x y z : α,
    A.eval s ![x, y, z] = x + e (y - z)

public section

/-- Homomorphism predicate `g : A.pow m → A`. -/
@[expose] def IsPowHom {sig : AlgSig} {α : Type u} (A : IdemAlg sig α) {m : ℕ}
    (g : (Fin m → α) → α) : Prop :=
  ∀ {n : ℕ} (f : sig.toLanguage.Functions n) (mat : Fin n → Fin m → α),
    g (fun i => A.op f (fun j => mat j i)) = A.op f (fun j => g (mat j))

end

/-- A proper nonempty cyclic subdirect subalgebra `R ⊆ Fin p → α` of a finite simple
absorption-free Taylor algebra induces a surjective homomorphism `g : A.pow m → A` (`1 ≤ m < p`)
determining coordinate `0` of every tuple in `R` from coordinates `1, …, m` (using `linkedRel`,
`IdemAlg.isSubalg_linkedRel`, and `isLinked_of_linkedRel_eq_univ`). -/
theorem exists_surjHom_of_proper_cyclic_absFree {sig : AlgSig} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) (hAF : A.IsAbsFree) (hsimp : A.IsSimple)
    {p : ℕ} (hp : 2 ≤ p) {R : Set (Fin p → α)}
    (hR : (A.pow p).IsSubalg R) (hRne : R ≠ Set.univ) (hcyc : IsCyclicRel R)
    (hsub : ∀ a : α, ∃ x ∈ R, x ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hp⟩ = a) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (hmp : m < p) (g : (Fin m → α) → α),
      Function.Surjective g ∧ A.IsPowHom g ∧
      (∀ x ∈ R, x ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hp⟩ =
        g (fun i : Fin m => x ⟨i.val + 1, by omega⟩)) := by
  classical
  have hneα : Nonempty α := by
    by_contra h
    have : IsEmpty α := not_nonempty_iff.mp h
    exact hRne (Set.eq_univ_of_forall fun x => isEmptyElim (x ⟨0, by omega⟩))
  let P (k : ℕ) : Prop :=
    ∀ y : Fin k → α, ∃ x ∈ R, ∀ (i : Fin k) (hi : i.val < p), x ⟨i.val, hi⟩ = y i
  have hP0 : P 0 := fun _ =>
    let ⟨a⟩ := hneα; let ⟨x, hx, _⟩ := hsub a; ⟨x, hx, fun i => Fin.elim0 i⟩
  have hP1 : P 1 := fun y =>
    let ⟨x, hx, hx0⟩ := hsub (y ⟨0, Nat.zero_lt_one⟩)
    ⟨x, hx, fun i _ => by have hi := Fin.eq_zero i; subst hi; exact hx0⟩
  have hnotPp : ¬ P p := fun hPp => hRne (Set.eq_univ_of_forall fun y => by
    obtain ⟨x, hx, hxy⟩ := hPp y
    exact (funext fun i => hxy i i.isLt) ▸ hx)
  have hex : ∃ k : ℕ, ¬ P k := ⟨p, hnotPp⟩
  let k₀ : ℕ := Nat.find hex
  have hk₀not : ¬ P k₀ := Nat.find_spec hex
  have hk₀le : k₀ ≤ p := Nat.find_min' hex hnotPp
  have hk₀ge2 : 2 ≤ k₀ := by
    match hk : k₀ with
    | 0 => exact (hk₀not (hk ▸ hP0)).elim
    | 1 => exact (hk₀not (hk ▸ hP1)).elim
    | _ + 2 => omega
  let m : ℕ := k₀ - 1
  have hm1 : 1 ≤ m := by omega
  have hmp : m < p := by omega
  have hPm : P m := by_contra fun h => Nat.find_min hex (show m < k₀ by omega) h
  have hnotPm1 : ¬ P (m + 1) := by rwa [show m + 1 = k₀ by omega]
  let S : SetRel α (Fin m → α) :=
    {q | ∃ x ∈ R, x ⟨0, by omega⟩ = q.1 ∧ ∀ i : Fin m, x ⟨i.val + 1, by omega⟩ = q.2 i}
  have hS : (A.prod (A.pow m)).IsSubalg S := fun _ f q hq => by
    choose x hxR hx0 hxt using hq
    exact ⟨(A.pow p).op f x, hR.op_mem f x hxR,
      congrArg (A.op f) (funext hx0), fun i => congrArg (A.op f) (funext fun j => hxt j i)⟩
  have hSsub : IsSubdirect S :=
    ⟨fun a => let ⟨x, hxR, hx0⟩ := hsub a
        ⟨fun i => x ⟨i.val + 1, by omega⟩, x, hxR, hx0, fun _ => rfl⟩,
      fun y => let ⟨x, hxR, hxy⟩ := hPm y
        let sx : Fin p → α := fun i => x ⟨(i.val + (p - 1)) % p, Nat.mod_lt _ (by omega)⟩
        ⟨sx ⟨0, by omega⟩, sx, hcyc.shift_mem (p - 1) hxR, rfl, fun i => by
          have hidx : (⟨((i.val + 1) + (p - 1)) % p, Nat.mod_lt _ (by omega)⟩ : Fin p) =
              ⟨i.val, by omega⟩ := Fin.ext (show ((i.val + 1) + (p - 1)) % p = i.val by
            rw [show (i.val + 1) + (p - 1) = i.val + p by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)])
          exact (congrArg x hidx).trans (hxy i (by omega))⟩⟩
  have hSne : S ≠ Set.univ := fun hU => hnotPm1 fun y => by
    obtain ⟨x, hxR, hx0, hxt⟩ := Set.eq_univ_iff_forall.mp hU
      (y ⟨0, Nat.zero_lt_succ m⟩, fun i => y ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    exact ⟨x, hxR, fun i _ => by
      cases i using Fin.cases with
      | zero => exact hx0
      | succ j => exact hxt j⟩
  have hlr_eq : linkedRel S = SetRel.id := by
    refine (hsimp (linkedRel S) ⟨⟨linkedRel_refl S, linkedRel_symm, linkedRel_trans⟩,
      isSubalg_linkedRel hS hSsub.1⟩).resolve_right fun hU => hSne ?_
    exact subdirect_linked_eq_univ ht (ht.pow m) hAF (hAF.pow m) hS hSsub
      (isLinked_of_linkedRel_eq_univ hSsub.1 hU)
  let g : (Fin m → α) → α := fun y => (hSsub.2 y).choose
  have huniq : ∀ {a y}, (a, y) ∈ S → a = g y := fun {a y} hay => by
    have hmem : (a, g y) ∈ linkedRel S := ⟨1, a, rfl, y, hay, (hSsub.2 y).choose_spec⟩
    rwa [hlr_eq] at hmem
  exact ⟨m, hm1, hmp, g,
    fun a => let ⟨y, hy⟩ := hSsub.1 a; ⟨y, (huniq hy).symm⟩,
    fun f mat => (huniq (hS.op_mem f (fun j => (g (mat j), mat j))
      fun j => (hSsub.2 (mat j)).choose_spec)).symm,
    fun x hxR => huniq ⟨x, hxR, rfl, fun _ => rfl⟩⟩

public section

/-- If every nonempty left center of a left-total subalgebra of `(A.pow m).prod (A.prod A)` equals
`Set.univ`, then for any homomorphism `g : A.pow m → A` the locus where `g` ignores coordinate `j`
is either `∅` or `Set.univ`. -/
theorem coordInsensitive_eq_empty_or_univ_of_leftCenter {sig : AlgSig} {α : Type u}
    {A : IdemAlg sig α} {m : ℕ} (g : (Fin m → α) → α) (hg : A.IsPowHom g) (j : Fin m)
    (hLC : ∀ {R : Set ((Fin m → α) × (α × α))}, ((A.pow m).prod (A.prod A)).IsSubalg R →
      (∀ y, ∃ p, (y, p) ∈ R) →
      {y | ∀ p, (y, p) ∈ R}.Nonempty → {y | ∀ p, (y, p) ∈ R} = Set.univ) :
    {y : Fin m → α | ∀ u v : α, g (Function.update y j u) = g (Function.update y j v)} = ∅ ∨
    {y : Fin m → α | ∀ u v : α, g (Function.update y j u) = g (Function.update y j v)} =
      Set.univ := by
  rcases isEmpty_or_nonempty α with hE | ⟨⟨a₀⟩⟩
  · exact Or.inl (Set.eq_empty_of_forall_notMem fun y _ => hE.elim (y j))
  let R : Set ((Fin m → α) × (α × α)) :=
    {p | g (Function.update p.1 j p.2.1) = g (Function.update p.1 j p.2.2)}
  have hR : ((A.pow m).prod (A.prod A)).IsSubalg R := by
    intro n f x hx
    have hupd : ∀ u : Fin n → α,
        Function.update (fun i => A.op f (fun k => (x k).1 i)) j (A.op f u) =
          fun i => A.op f (fun k => Function.update (x k).1 j (u k) i) := fun u =>
      funext fun i => by
        by_cases hi : i = j
        · subst hi; simp only [Function.update_self]
        · simp only [Function.update_of_ne hi]
    change g (Function.update (fun i => A.op f (fun k => (x k).1 i)) j
        (A.op f (fun k => (x k).2.1))) =
      g (Function.update (fun i => A.op f (fun k => (x k).1 i)) j
        (A.op f (fun k => (x k).2.2)))
    rw [hupd, hupd, hg, hg]
    exact congrArg (A.op f) (funext fun k => hx k)
  have hEq : {y : Fin m → α | ∀ p : α × α, (y, p) ∈ R} =
      {y : Fin m → α | ∀ u v : α, g (Function.update y j u) = g (Function.update y j v)} := by
    ext y; simp only [R, Set.mem_ofPred_eq, Prod.forall]
  by_cases hne :
      {y : Fin m → α | ∀ u v : α, g (Function.update y j u) = g (Function.update y j v)}.Nonempty
  · exact Or.inr (hEq ▸ hLC hR (fun y => ⟨(a₀, a₀), rfl⟩) (hEq.symm ▸ hne))
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)

end

/-- For a homomorphism `g : A.pow m → A` on a finite absorption-free Taylor algebra, the locus
where `g` ignores coordinate `j` is either `∅` or `Set.univ`. -/
theorem coordInsensitive_eq_empty_or_univ {sig : AlgSig} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) (hAF : A.IsAbsFree)
    {m : ℕ} (g : (Fin m → α) → α) (hg : A.IsPowHom g) (j : Fin m) :
    {y : Fin m → α | ∀ u v : α, g (Function.update y j u) = g (Function.update y j v)} = ∅ ∨
    {y : Fin m → α | ∀ u v : α, g (Function.update y j u) = g (Function.update y j v)} =
      Set.univ :=
  coordInsensitive_eq_empty_or_univ_of_leftCenter g hg j fun hR hR1 hne =>
    by_contra fun hneU =>
      hAF.pow m _ hne hneU (left_center_isAbsorbing (ht.pow m) (hAF.prod hAF) hR hR1)

/-- Single-essential-coordinate case: if `x 0 = h (x d)` for a bijection `h : α → α` and every
`x ∈ R` with `1 ≤ d < p`, `p` prime, and `Nat.card α < p`, then `R` contains a constant tuple. -/
theorem exists_const_of_unique_essential {α : Type u} [Finite α]
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card α < p)
    {d : ℕ} (hd1 : 1 ≤ d) (hdp : d < p)
    {R : Set (Fin p → α)} (hne : R.Nonempty) (hcyc : IsCyclicRel R)
    (h : α → α) (hbij : Function.Bijective h)
    (hrel : ∀ x ∈ R, x ⟨0, hp.pos⟩ = h (x ⟨d, hdp⟩)) :
    ∃ a : α, (fun _ : Fin p => a) ∈ R := by
  obtain ⟨x, hxR⟩ := hne
  let a : α := x ⟨0, hp.pos⟩
  have hiter : ∀ m : ℕ, a = h^[m] (x ⟨(m * d) % p, Nat.mod_lt _ hp.pos⟩) := fun m => by
    induction m with
    | zero => simp only [Function.iterate_zero, id_eq, Nat.zero_mul, Nat.zero_mod]; rfl
    | succ m ih =>
      have hstep := hrel _ (hcyc.shift_mem (m * d) hxR)
      simp only [Nat.zero_add, Nat.add_comm d, ← Nat.succ_mul] at hstep
      rw [Function.iterate_succ_apply, ← hstep, ← ih]
  have hper : Function.IsPeriodicPt h p a := by
    have hpd := (hiter p).symm
    have hmod : (⟨(p * d) % p, Nat.mod_lt _ hp.pos⟩ : Fin p) = ⟨0, hp.pos⟩ :=
      Fin.ext (Nat.mul_mod_right p d)
    rw [hmod] at hpd
    exact hpd
  have hmin_eq : Function.minimalPeriod h a = 1 := by
    refine (hp.eq_one_or_self_of_dvd _ hper.minimalPeriod_dvd).resolve_right fun heq => ?_
    cases nonempty_fintype α
    have hle : Function.minimalPeriod h a ≤ Nat.card α := by
      rw [Nat.card_eq_fintype_card]
      exact Function.minimalPeriod_le_card
    omega
  have hfix : Function.IsFixedPt h a :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.mp hmin_eq
  have hcop : Nat.Coprime p d :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd1 hdp)
  let φ : Fin p → Fin p := fun m => ⟨(m.val * d) % p, Nat.mod_lt _ hp.pos⟩
  have hφ_surj : Function.Surjective φ := Finite.surjective_of_injective fun m₁ m₂ hm => by
    have hmod : m₁.val * d ≡ m₂.val * d [MOD p] := congrArg Fin.val hm
    have hval : m₁.val ≡ m₂.val [MOD p] := Nat.ModEq.cancel_right_of_coprime hcop hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt m₁.isLt, Nat.mod_eq_of_lt m₂.isLt] at hval
    exact Fin.ext hval
  refine ⟨a, ?_⟩
  suffices hconst : (fun _ : Fin p => a) = x from hconst ▸ hxR
  funext i
  obtain ⟨m, rfl⟩ := hφ_surj i
  exact (hbij.injective.iterate m.val ((hiter m.val).symm.trans (hfix.iterate m.val).symm)).symm

public section

/-- Multi-essential-coordinate case: a homomorphism `g : A.pow m → A` on a finite simple nonempty
algebra with two everywhere-sensitive coordinates induces a commuting `UnitalLoop α`. -/
theorem exists_commuting_unitalLoop {sig : AlgSig} {α : Type u} [Finite α] [Nonempty α]
    {A : IdemAlg sig α} (hsimp : A.IsSimple)
    {m : ℕ} (g : (Fin m → α) → α) (hg : A.IsPowHom g)
    {j₁ j₂ : Fin m} (hj : j₁ ≠ j₂)
    (hs₁ : ∀ y : Fin m → α, ∃ u v : α, g (Function.update y j₁ u) ≠ g (Function.update y j₁ v))
    (hs₂ : ∀ y : Fin m → α, ∃ u v : α, g (Function.update y j₂ u) ≠ g (Function.update y j₂ v)) :
    ∃ L : UnitalLoop α, A.CommutesWithLoop L := by
  let e : α := Classical.arbitrary α
  let c : Fin m → α := fun _ => e
  let g₀ : α → α → α := fun x y => g (Function.update (Function.update c j₁ x) j₂ y)
  have g₀_op : ∀ {n : ℕ} (f : sig.toLanguage.Functions n) (x y : Fin n → α),
      g₀ (A.op f x) (A.op f y) = A.op f (fun j => g₀ (x j) (y j)) := by
    intro n f x y
    rw [← hg f (fun j => Function.update (Function.update c j₁ (x j)) j₂ (y j))]
    exact congrArg g <| funext fun i => by
      simp only [Function.update_apply]
      split_ifs <;> simp only [A.op_idem]
  have hbij_of_hom : ∀ (h : α → α),
      (∀ {n : ℕ} (f : sig.toLanguage.Functions n) (x : Fin n → α),
        h (A.op f x) = A.op f (fun i => h (x i))) →
      (∃ u v : α, h u ≠ h v) →
      Function.Bijective h := by
    intro h hhom ⟨u, v, huv⟩
    let θ : SetRel α α := {p | h p.1 = h p.2}
    have hθ_eq : Equivalence (fun a b => (a, b) ∈ θ) := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
    have hθ_sub : (A.prod A).IsSubalg θ := by
      intro n f x hx
      change h (A.op f (Prod.fst ∘ x)) = h (A.op f (Prod.snd ∘ x))
      rw [hhom, hhom]
      exact congrArg (A.op f) (funext hx)
    rcases hsimp θ ⟨hθ_eq, hθ_sub⟩ with hid | huniv
    · have hinj : Function.Injective h := fun a b hab => by
        have hmem : (a, b) ∈ SetRel.id := hid ▸ hab
        exact hmem
      exact Finite.injective_iff_bijective.mp hinj
    · have hmem : (u, v) ∈ θ := huniv.symm ▸ Set.mem_univ (u, v)
      exact (huv hmem).elim
  have hleft_hom : ∀ (a : α) {n : ℕ} (f : sig.toLanguage.Functions n) (x : Fin n → α),
      g₀ a (A.op f x) = A.op f (fun i => g₀ a (x i)) := fun a _ f x => by
    simpa only [A.op_idem] using g₀_op f (fun _ => a) x
  have hright_hom : ∀ (b : α) {n : ℕ} (f : sig.toLanguage.Functions n) (x : Fin n → α),
      g₀ (A.op f x) b = A.op f (fun i => g₀ (x i) b) := fun b _ f x => by
    simpa only [A.op_idem] using g₀_op f x (fun _ => b)
  have hleft_bij : ∀ a : α, Function.Bijective (fun y => g₀ a y) := fun a =>
    hbij_of_hom (fun y => g₀ a y) (hleft_hom a) (hs₂ (Function.update c j₁ a))
  have hright_bij : ∀ b : α, Function.Bijective (fun x => g₀ x b) := fun b =>
    hbij_of_hom (fun x => g₀ x b) (hright_hom b) <|
      let ⟨u, v, huv⟩ := hs₁ (Function.update c j₂ b)
      ⟨u, v, by simpa only [g₀, Function.update_comm hj] using huv⟩
  let le : α ≃ α := Equiv.ofBijective (fun y => g₀ e y) (hleft_bij e)
  let re : α ≃ α := Equiv.ofBijective (fun x => g₀ x e) (hright_bij e)
  have hsymm_hom : ∀ (eqv : α ≃ α),
      (∀ {n : ℕ} (f : sig.toLanguage.Functions n) (x : Fin n → α),
        eqv (A.op f x) = A.op f (fun i => eqv (x i))) →
      ∀ {n : ℕ} (f : sig.toLanguage.Functions n) (x : Fin n → α),
        eqv.symm (A.op f x) = A.op f (fun i => eqv.symm (x i)) := fun eqv hhom _ f x =>
    eqv.injective <| by
      rw [eqv.apply_symm_apply, hhom]
      exact congrArg (A.op f) (funext fun i => (eqv.apply_symm_apply (x i)).symm)
  refine ⟨{
    add := fun x y => g₀ (re.symm x) (le.symm y)
    zero := g₀ e e
    add_zero := fun x => by
      change g₀ (re.symm x) (le.symm (le e)) = x
      rw [le.symm_apply_apply]
      exact re.apply_symm_apply x
    zero_add := fun y => by
      change g₀ (re.symm (re e)) (le.symm y) = y
      rw [re.symm_apply_apply]
      exact le.apply_symm_apply y
    add_left_bij := fun x => (hleft_bij (re.symm x)).comp le.symm.bijective
    add_right_bij := fun y => (hright_bij (le.symm y)).comp re.symm.bijective
  }, ?_⟩
  intro n f x y
  dsimp only
  rw [hsymm_hom re (hright_hom e), hsymm_hom le (hleft_hom e), g₀_op]

end

/-- Entropic law for disjoint coordinate slices of a term `t` relative to a commuting `UnitalLoop`.
-/
theorem entropic_disjoint_slices {sig : AlgSig} {α : Type u} {A : IdemAlg sig α}
    {L : UnitalLoop α} (hL : A.CommutesWithLoop L)
    {k : ℕ} (t : sig.toLanguage.Term (Fin k)) (i : Fin k)
    {a b : α} {f g : Fin k → α} (hf : f i = L.zero) (hg : g i = L.zero) :
    let u₁ := A.eval t (Function.update (fun _ => L.zero) i a)
    let u₂ := A.eval t (Function.update (fun _ => L.zero) i b)
    let v₁ := A.eval t f
    let v₂ := A.eval t g
    L.add (L.add u₁ v₁) (L.add u₂ v₂) = L.add (L.add u₁ u₂) (L.add v₁ v₂) := by
  dsimp only
  simp only [← hL.eval_add]
  refine congrArg (A.eval t) (funext fun j => ?_)
  by_cases hj : j = i
  · subst hj; simp only [Function.update_self, hf, hg, L.add_zero]
  · simp only [Function.update_of_ne hj, L.zero_add]

/-- On a finite algebra commuting with `L`, any Taylor term `t` satisfies the full complementary
slice property: the image of `A.eval t` on tuples vanishing at `i` is all of `α`. -/
theorem compl_slice_eq_univ_of_taylor {sig : AlgSig} {α : Type u} [Finite α]
    {A : IdemAlg sig α} {L : UnitalLoop α} (hL : A.CommutesWithLoop L)
    {k : ℕ} {t : sig.toLanguage.Term (Fin k)} (ht : A.IsTaylorTerm t) (i : Fin k) (y : α) :
    ∃ f : Fin k → α, f i = L.zero ∧ A.eval t f = y := by
  let S : Set α := {z | ∃ f : Fin k → α, f i = L.zero ∧ A.eval t f = z}
  have hS_add : ∀ {x z : α}, x ∈ S → z ∈ S → L.add x z ∈ S := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨fun j => L.add (f j) (g j), by simp only [hf, hg, L.add_zero], hL.eval_add t f g⟩
  have hS_cancel : ∀ {x z : α}, z ∈ S → L.add x z ∈ S → x ∈ S := by
    intro x z hz hxz
    let φ : S → S := fun w => ⟨L.add w.val z, hS_add w.property hz⟩
    have hφ_inj : Function.Injective φ := fun w₁ w₂ hw =>
      Subtype.ext ((L.add_right_bij z).injective (congrArg Subtype.val hw))
    obtain ⟨w, hw⟩ := Finite.surjective_of_injective hφ_inj ⟨L.add x z, hxz⟩
    have hx : w.val = x := (L.add_right_bij z).injective (congrArg Subtype.val hw)
    exact hx ▸ w.property
  have hslice_mem : A.eval t (Function.update (fun _ => L.zero) i y) ∈ S := by
    obtain ⟨u, v, huv, heq⟩ := ht i
    obtain ⟨u, v, hu, hv, heq'⟩ : ∃ u v : Fin k → Bool, u i = true ∧ v i = false ∧
        A.eval t (fun j => if u j then y else L.zero) =
          A.eval t (fun j => if v j then y else L.zero) := by
      cases hui : u i <;> cases hvi : v i
      · exact (huv (hui.trans hvi.symm)).elim
      · exact ⟨v, u, hvi, hui, (heq y L.zero).symm⟩
      · exact ⟨u, v, hui, hvi, heq y L.zero⟩
      · exact (huv (hui.trans hvi.symm)).elim
    let f₀ : Fin k → α := Function.update (fun _ => L.zero) i y
    let f₁ : Fin k → α := Function.update (fun j => if u j then y else L.zero) i L.zero
    let f₂ : Fin k → α := fun j => if v j then y else L.zero
    have hf₀₁ : (fun j => L.add (f₀ j) (f₁ j)) = fun j => if u j then y else L.zero := by
      funext j
      by_cases hj : j = i
      · subst hj; simp only [f₀, f₁, Function.update_self, hu, ↓reduceIte, L.add_zero]
      · simp only [f₀, f₁, Function.update_of_ne hj, L.zero_add]
    have hadd : L.add (A.eval t f₀) (A.eval t f₁) = A.eval t f₂ := by
      rw [← hL.eval_add, hf₀₁, heq']
    exact hS_cancel ⟨f₁, by simp only [f₁, Function.update_self], rfl⟩
      (hadd ▸ ⟨f₂, by simp only [f₂, hv, Bool.false_eq_true, ↓reduceIte], rfl⟩)
  let f₀ : Fin k → α := Function.update (fun _ => L.zero) i y
  let g₀ : Fin k → α := Function.update (fun _ => y) i L.zero
  have hfg : (fun j => L.add (f₀ j) (g₀ j)) = fun _ => y := by
    funext j
    by_cases hj : j = i
    · subst hj; simp only [f₀, g₀, Function.update_self, L.add_zero]
    · simp only [f₀, g₀, Function.update_of_ne hj, L.zero_add]
  have hy_eq : L.add (A.eval t f₀) (A.eval t g₀) = y := by
    rw [← hL.eval_add, hfg, A.eval_const]
  exact hy_eq ▸ hS_add hslice_mem ⟨g₀, by simp only [g₀, Function.update_self], rfl⟩

public section

/-- A commuting `UnitalLoop` on a finite idempotent Taylor algebra upgrades to an `AffineGroup`. -/
theorem exists_addCommGroup_of_unitalLoop {sig : AlgSig} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) {L : UnitalLoop α} (hL : A.CommutesWithLoop L) :
    Nonempty (AffineGroup A) := by
  obtain ⟨k, t, hkt⟩ := ht
  let IsCentral (u : α) : Prop :=
    (∀ v, L.add u v = L.add v u) ∧
    (∀ v w, L.add (L.add u v) w = L.add u (L.add v w)) ∧
    (∀ v w, L.add (L.add v u) w = L.add v (L.add u w))
  have hR : ∀ {u : α}, IsCentral u → ∀ v w, L.add (L.add v w) u = L.add v (L.add w u) := by
    intro u hu v w
    rw [(hu.1 (L.add v w)).symm, ← hu.2.1 v w, hu.1 v, hu.2.2 v w, hu.1 w]
  have hzero : IsCentral L.zero :=
    ⟨fun _ => by rw [L.zero_add, L.add_zero],
      fun _ _ => by rw [L.zero_add, L.zero_add],
      fun _ _ => by rw [L.add_zero, L.zero_add]⟩
  have hadd_central : ∀ {u₁ u₂ : α}, IsCentral u₁ → IsCentral u₂ → IsCentral (L.add u₁ u₂) := by
    intro u₁ u₂ h₁ h₂
    refine ⟨fun v => ?_, fun v w => ?_, fun v w => ?_⟩
    · rw [h₁.2.1 u₂ v, h₂.1 v, ← h₁.2.1 v u₂, h₁.1 v, hR h₂ v u₁]
    · rw [h₁.2.1 u₂ v, h₁.2.1 (L.add u₂ v) w, h₂.2.1 v w, ← h₁.2.1 u₂ (L.add v w)]
    · rw [← hR h₂ v u₁, h₂.2.2 (L.add v u₁) w, h₁.2.2 v (L.add u₂ w), ← h₁.2.1 u₂ w]
  have hslice : ∀ (i : Fin k) (a : α),
      IsCentral (A.eval t (Function.update (fun _ => L.zero) i a)) := by
    intro i a
    set u := A.eval t (Function.update (fun _ => L.zero) i a)
    have h0 : A.eval t (Function.update (fun _ => L.zero) i L.zero) = L.zero := by
      simp only [Function.update_eq_self, A.eval_const]
    have hpair : ∀ v w, L.add (L.add u v) w = L.add u (L.add v w) ∧
        L.add v (L.add u w) = L.add u (L.add v w) := by
      intro v w
      obtain ⟨f, hf, rfl⟩ := compl_slice_eq_univ_of_taylor hL hkt i v
      obtain ⟨g, hg, rfl⟩ := compl_slice_eq_univ_of_taylor hL hkt i w
      have h1 := entropic_disjoint_slices hL t i (a := a) (b := L.zero) hf hg
      have h2 := entropic_disjoint_slices hL t i (a := L.zero) (b := a) hf hg
      dsimp only at h1 h2
      rw [h0, L.zero_add, L.add_zero] at h1
      rw [h0, L.zero_add, L.zero_add] at h2
      exact ⟨h1, h2⟩
    have hcomm : ∀ v, L.add u v = L.add v u := fun v => by
      have h := (hpair v L.zero).2
      rw [L.add_zero, L.add_zero] at h
      exact h.symm
    exact ⟨hcomm, fun v w => (hpair v w).1,
      fun v w => by rw [(hpair v w).2, ← (hpair v w).1, hcomm v]⟩
  have hall_central : ∀ a : α, IsCentral a := fun a => by
    have hpref : ∀ m ≤ k, IsCentral (A.eval t fun j => if j.val < m then a else L.zero) := by
      intro m
      induction m with
      | zero =>
        intro _
        simpa only [Nat.not_lt_zero, ↓reduceIte, A.eval_const] using hzero
      | succ m ih =>
        intro hm
        have hstep : (fun j : Fin k => if j.val < m + 1 then a else L.zero) =
            fun j => L.add (if j.val < m then a else L.zero)
              (Function.update (fun _ => L.zero) ⟨m, hm⟩ a j) := by
          funext j
          by_cases hj : j = ⟨m, hm⟩
          · subst hj
            simp only [Nat.lt_add_one, ↓reduceIte, lt_self_iff_false,
              Function.update_self, L.zero_add]
          · have hne : j.val ≠ m := fun h => hj (Fin.ext h)
            simp only [Function.update_of_ne hj, L.add_zero,
              show (j.val < m + 1) ↔ (j.val < m) by omega]
        rw [hstep, hL.eval_add]
        exact hadd_central (ih (Nat.le_of_succ_le hm)) (hslice ⟨m, hm⟩ a)
    simpa only [Fin.isLt, ↓reduceIte, A.eval_const] using hpref k le_rfl
  choose inv hinv using fun x => (L.add_left_bij x).surjective L.zero
  let : Add α := ⟨L.add⟩
  let : Zero α := ⟨L.zero⟩
  let : Neg α := ⟨inv⟩
  exact ⟨⟨{
    add_assoc := fun a b c => (hall_central a).2.1 b c
    zero_add := L.zero_add
    add_zero := L.add_zero
    neg_add_cancel := fun x => ((hall_central (inv x)).1 x).trans (hinv x)
    add_comm := fun a b => (hall_central a).1 b
    nsmul := nsmulRec
    zsmul := zsmulRec }, hL⟩⟩

end

/-- If `A` has no nonzero difference-realizable endomorphism, then every binary-realizable
endomorphism `r : α →+ α` is idempotent. -/
theorem isBinEndo_idempotent_of_isDiffEndo_zero {sig : AlgSig} {α : Type u} [Finite α]
    {A : IdemAlg sig α} [AddCommGroup α]
    (hT0 : ∀ e : α →+ α, A.IsDiffEndo e → e = 0)
    {r : α →+ α} (hr : A.IsBinEndo r) :
    r.comp r = r := by
  let a : AddMonoid.End α := r
  let b : AddMonoid.End α := 1 - a
  have hcomm : Commute a b := (Commute.one_right a).sub_right rfl
  have : Finite (AddMonoid.End α) := Finite.of_injective _ DFunLike.coe_injective
  obtain ⟨k, hk, he⟩ := exists_idempotent_pow a
  obtain ⟨m, hm, hf⟩ := exists_idempotent_pow b
  have hsub_app (f g : AddMonoid.End α) (w : α) : (f - g) w = f w - g w := rfl
  have hone_app (w : α) : (1 : AddMonoid.End α) w = w := rfl
  have hmul_app (f g : AddMonoid.End α) (w : α) : (f * g) w = f (g w) := rfl
  have h1ef : (1 - a ^ k) * (1 - b ^ m) = 0 := by
    have hmul1 : (1 - a ^ k) * (1 - b ^ m) = (1 - a ^ k) * (1 - b ^ m) * (a + b) ^ (k + m) := by
      rw [show a + b = 1 from add_sub_cancel a 1, one_pow, mul_one]
    rw [hmul1, hcomm.add_pow (k + m), Finset.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← mul_assoc]
    rcases le_or_gt k i with hki | hki
    · have hca : Commute (1 - b ^ m) (a ^ k) :=
        (Commute.one_left _).sub_left ((hcomm.symm.pow_left m).pow_right k)
      rw [show a ^ i = a ^ k * a ^ (i - k) by rw [← pow_add, Nat.add_sub_cancel' hki],
        mul_assoc (a ^ k), ← mul_assoc _ (a ^ k), mul_assoc (1 - a ^ k), hca.eq,
        ← mul_assoc (1 - a ^ k), he.one_sub_mul_self, zero_mul, zero_mul, zero_mul]
    · have hcb : Commute (a ^ i) (b ^ m) := (hcomm.pow_left i).pow_right m
      rw [show b ^ (k + m - i) = b ^ m * b ^ (k - i) by
          rw [← pow_add, show m + (k - i) = k + m - i by omega],
        ← mul_assoc (a ^ i), hcb.eq, mul_assoc (b ^ m), ← mul_assoc _ (b ^ m),
        mul_assoc (1 - a ^ k), hf.one_sub_mul_self, mul_zero, zero_mul, zero_mul]
  have hkill {u : AddMonoid.End α} {p : ℕ} (hp : 0 < p) (hu_id : IsIdempotentElem (u ^ p))
      (hu : A.IsBinEndo u) : u ^ p * (1 - u) = 0 := by
    obtain ⟨q, hq⟩ := hu
    have hq' (x y : α) : A.eval q ![x, y] = u x + (1 - u) y := by
      rw [hsub_app, hone_app]
      exact hq x y
    let iter : ℕ → sig.toLanguage.Term (Fin 2) :=
      Nat.rec (.var 1) fun _ t => q.subst ![t, .var 0]
    have hiter (n : ℕ) (x y : α) : A.eval (iter n) ![x, y] = (1 - u ^ n) x + (u ^ n) y := by
      induction n with
      | zero => simp [iter]
      | succ n ih =>
        rw [show iter (n + 1) = q.subst ![iter n, .var 0] from rfl, eval_subst_vec2, ih, hq']
        simp only [Matrix.cons_val_zero, eval, Term.realize_var, map_add, map_sub, hsub_app,
          hone_app, pow_succ', hmul_app]
        abel
    let s : sig.toLanguage.Term (Fin 3) :=
      (iter p).subst ![.var 0, q.subst ![(iter (p - 1)).subst ![.var 2, .var 0], .var 1]]
    have hspec (x y z : α) : A.eval s ![x, y, z] = x + (u ^ p * (1 - u)) (y - z) := by
      have hp' : u * u ^ (p - 1) = u ^ p := by rw [← pow_succ', Nat.sub_add_cancel hp]
      have hup (w : α) : u ((u ^ (p - 1)) w) = (u ^ p) w := DFunLike.congr_fun hp' w
      have hid (w : α) : (u ^ p) ((u ^ p) w) = (u ^ p) w := DFunLike.congr_fun hu_id.eq w
      dsimp only [s]
      rw [eval_subst_vec2, eval_subst_vec2, eval_subst_vec2, hiter, hiter, hq']
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        eval, Term.realize_var, map_add, map_sub, hsub_app, hone_app, hmul_app]
      rw [hup, hup, hid, hid]
      abel
    exact hT0 (u ^ p * (1 - u)) ⟨s, hspec⟩
  have hba : A.IsBinEndo b := by
    obtain ⟨q, hq⟩ := hr
    have hba_eq (x y : α) : A.eval (q.subst ![.var 1, .var 0]) ![x, y] = b x + (y - b y) := by
      rw [eval_subst_vec2]
      simp only [eval, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
        b, hsub_app, hone_app, sub_sub_cancel]
      exact (hq y x).trans (add_comm _ _)
    exact ⟨q.subst ![.var 1, .var 0], hba_eq⟩
  have heb : a ^ k * b = 0 := hkill hk he hr
  have hfa : b ^ m * a = 0 := by
    simpa only [b, sub_sub_cancel] using hkill hm hf hba
  refine (isIdempotentElem_iff_mul_one_sub_self (a := a)).mpr ?_
  calc a * b
      = (1 - a ^ k) * (a * b) + a ^ k * (a * b) := by rw [← add_mul, sub_add_cancel, one_mul]
    _ = (1 - a ^ k) * (1 - b ^ m) * (a * b) + (1 - a ^ k) * b ^ m * (a * b) +
          a * (a ^ k * b) := by
        rw [← add_mul ((1 - a ^ k) * (1 - b ^ m)), ← mul_add, sub_add_cancel, mul_one,
          ← mul_assoc a, (Commute.pow_right rfl k).eq, mul_assoc]
    _ = 0 := by
        rw [h1ef, zero_mul, zero_add, heb, mul_zero, add_zero,
          mul_assoc (1 - a ^ k), ← mul_assoc (b ^ m), hfa, zero_mul, mul_zero]

/-- A nontrivial finite affine Taylor algebra admits a nonzero difference-realizable endomorphism.
-/
theorem exists_nonzero_isDiffEndo_of_hasTaylorTerm {sig : AlgSig} {α : Type u} [Finite α]
    {A : IdemAlg sig α} [AddCommGroup α] (hcard : 2 ≤ Nat.card α) (ht : A.HasTaylorTerm)
    (hadd : ∀ {n : ℕ} (f : sig.toLanguage.Functions n) (x y : Fin n → α),
      A.op f (fun i => x i + y i) = A.op f x + A.op f y) :
    ∃ e : α →+ α, A.IsDiffEndo e ∧ e ≠ 0 := by
  by_contra hnone
  have hT0 (e : α →+ α) (he : A.IsDiffEndo e) : e = 0 := by_contra fun hne => hnone ⟨e, he, hne⟩
  obtain ⟨k, t, hkt⟩ := ht
  have heval_add (s : sig.toLanguage.Term (Fin k)) (x y : Fin k → α) :
      A.eval s (fun j => x j + y j) = A.eval s x + A.eval s y := by
    induction s with
    | var _ => rfl
    | func f _ ih =>
      simp only [eval, Term.realize_func, funMap_toStructure, ih]
      exact hadd f _ _
  let evalHom : (Fin k → α) →+ α :=
    { toFun := A.eval t, map_zero' := A.eval_const t 0, map_add' := heval_add t }
  let e (j : Fin k) : α →+ α := evalHom.comp (AddMonoidHom.single (fun _ => α) j)
  have heval_sum (x : Fin k → α) : A.eval t x = ∑ j : Fin k, e j (x j) :=
    (congrArg (A.eval t) (funext fun i => by simp [Finset.sum_apply, Pi.single_apply] :
      x = ∑ j : Fin k, Pi.single j (x j))).trans (map_sum evalHom _ _)
  have hsum_apply (x : α) : ∑ j : Fin k, e j x = x :=
    (heval_sum (fun _ => x)).symm.trans (A.eval_const t x)
  let r (w : Fin k → Bool) : α →+ α := ∑ j : Fin k, if w j then e j else 0
  have hr_eval (w : Fin k → Bool) (a : α) : r w a = ∑ j : Fin k, if w j then e j a else 0 :=
    (sum_apply Finset.univ (fun j => if w j then e j else 0) a).trans
      (Finset.sum_congr rfl fun j _ => by cases w j <;> rfl)
  have hsubst {m l : ℕ} (s : sig.toLanguage.Term (Fin m))
      (σ : Fin m → sig.toLanguage.Term (Fin l)) (v : Fin l → α) :
      A.eval (s.subst σ) v = A.eval s (fun j => A.eval (σ j) v) := by
    simp only [eval, Term.realize_subst]
  have hnested (a b : Fin k → Bool) (hab : ∀ j, a j = true → b j = true) :
      ∃ s : sig.toLanguage.Term (Fin 3), ∀ x y z : α,
        A.eval s ![x, y, z] = r a y + (r b z - r a z) + (x - r b x) :=
    ⟨t.subst fun j => .var (if a j then 1 else if b j then 2 else 0), fun x y z =>
      calc A.eval _ ![x, y, z]
          = ∑ j : Fin k, ((if a j then e j y else 0) +
              ((if b j then e j z else 0) - if a j then e j z else 0) +
              (e j x - if b j then e j x else 0)) := by
            rw [hsubst, heval_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            cases h1 : a j <;> cases h2 : b j <;>
              first | exact (Bool.false_ne_true (h2.symm.trans (hab j h1))).elim | simp
        _ = r a y + (r b z - r a z) + (x - r b x) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← hr_eval, hsum_apply]⟩
  have hr_bin (w : Fin k → Bool) : A.IsBinEndo (r w) := by
    obtain ⟨s, hs⟩ := hnested w w (fun _ h => h)
    refine ⟨s.subst ![.var 1, .var 0, .var 1], fun x y => ?_⟩
    rw [eval_subst_vec3]
    exact (hs y x y).trans (by rw [sub_self, add_zero])
  have hr_idem (w : Fin k → Bool) (a : α) : r w (r w a) = r w a :=
    DFunLike.congr_fun (isBinEndo_idempotent_of_isDiffEndo_zero hT0 (hr_bin w)) a
  have he_zero (i : Fin k) : e i = 0 := by
    obtain ⟨u, v, huv, heq⟩ := hkt i
    obtain ⟨u, v, hu, hv, heq⟩ : ∃ u v : Fin k → Bool, u i = true ∧ v i = false ∧
        ∀ x y : α, A.eval t (fun j => if u j then x else y) =
          A.eval t (fun j => if v j then x else y) := by
      cases h1 : u i <;> cases h2 : v i <;> first
        | exact (huv (h1.trans h2.symm)).elim
        | exact ⟨v, u, h2, h1, fun x y => (heq x y).symm⟩
        | exact ⟨u, v, h1, h2, heq⟩
    let u₁ (j : Fin k) : Bool := u j && !v j
    let u₂ (j : Fin k) : Bool := !u j && v j
    let u₁₂ (j : Fin k) : Bool := u₁ j || u₂ j
    have hr_sum : r u₁₂ = r u₁ + r u₂ := DFunLike.ext _ _ fun x => by
      simp only [add_apply, hr_eval, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        cases h1 : u j <;> cases h2 : v j <;> simp [u₁, u₂, u₁₂, h1, h2]
    have hru : r u = r v := DFunLike.ext _ _ fun x => by
      simpa only [heval_sum, hr_eval, apply_ite (e _), map_zero] using heq x 0
    have hr_eq : r u₁ = r u₂ := sub_eq_zero.mp <|
      (DFunLike.ext (r u₁ - r u₂) (r u - r v) fun x => by
        simp only [sub_apply, hr_eval, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by
          cases h1 : u j <;> cases h2 : v j <;> simp [u₁, u₂, h1, h2]).trans (by rw [hru, sub_self])
    obtain ⟨p, hp⟩ := hnested u₁ u₁₂ (fun j hj => by simp [u₁₂, hj])
    obtain ⟨q, hq⟩ := hr_bin u₁
    have hr₁_zero : r u₁ = 0 := hT0 (r u₁)
      ⟨q.subst ![p.subst ![.var 2, .var 1, .var 0], .var 0], fun x y z => by
        rw [eval_subst_vec2, eval_subst_vec3, hq, hp, hr_sum, add_apply, add_apply, ← hr_eq]
        simp only [eval, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, map_add, map_sub, hr_idem]
        abel⟩
    obtain ⟨s, hs⟩ := hnested (fun j => decide (j = i)) u₁
      (fun j hj => by simp [of_decide_eq_true hj, u₁, hu, hv])
    refine hT0 (e i) ⟨s, fun x y z => ?_⟩
    rw [hs, show r (fun j => decide (j = i)) = e i by simp [r, decide_eq_true_eq],
      hr₁_zero, zero_apply, zero_apply, map_sub]
    abel
  have hzero (a : α) : a = 0 :=
    (hsum_apply a).symm.trans (Finset.sum_eq_zero fun i _ => by simp [he_zero i])
  cases nonempty_fintype α
  have hle : Nat.card α ≤ 1 := Nat.card_eq_fintype_card (α := α) ▸
    Fintype.card_le_one_iff_subsingleton.mpr ⟨fun a b => (hzero a).trans (hzero b).symm⟩
  omega

/-- Difference-realizable endomorphisms form an additive subgroup of `AddMonoid.End α`, embed into
`IsBinEndo`, and are closed under two-sided multiplication by the subring generated by binary
endomorphisms. -/
theorem isDiffEndo_twoSided_closure {sig : AlgSig} {α : Type u}
    (A : IdemAlg sig α) [AddCommGroup α] :
    A.IsDiffEndo (0 : α →+ α) ∧
    (∀ {e₁ e₂ : α →+ α}, A.IsDiffEndo e₁ → A.IsDiffEndo e₂ → A.IsDiffEndo (e₁ + e₂)) ∧
    (∀ {e : α →+ α}, A.IsDiffEndo e → A.IsDiffEndo (-e)) ∧
    (∀ {e : α →+ α}, A.IsDiffEndo e → A.IsBinEndo e) ∧
    (∀ {r : AddMonoid.End α}, r ∈ Subring.closure {r : AddMonoid.End α | A.IsBinEndo r} →
      ∀ {e : α →+ α}, A.IsDiffEndo e →
        A.IsDiffEndo (AddMonoidHom.comp r e) ∧ A.IsDiffEndo (AddMonoidHom.comp e r)) := by
  have h0 : A.IsDiffEndo (0 : α →+ α) := ⟨.var 0, fun _ _ _ => (add_zero _).symm⟩
  have haddT {e₁ e₂ : α →+ α} : A.IsDiffEndo e₁ → A.IsDiffEndo e₂ → A.IsDiffEndo (e₁ + e₂) :=
    fun ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ =>
      ⟨s₁.subst ![s₂.subst ![.var 0, .var 1, .var 2], .var 1, .var 2], fun x y z => by
        rw [eval_subst_vec3, eval_subst_vec3, hs₂, hs₁]
        change x + e₂ (y - z) + e₁ (y - z) = x + (e₁ (y - z) + e₂ (y - z))
        abel⟩
  have hnegT {e : α →+ α} : A.IsDiffEndo e → A.IsDiffEndo (-e) :=
    fun ⟨s, hs⟩ => ⟨s.subst ![.var 0, .var 2, .var 1], fun x y z => by
      rw [eval_subst_vec3, hs]
      change x + e (z - y) = x + -e (y - z)
      rw [← map_neg, neg_sub]⟩
  have hbin {e : α →+ α} : A.IsDiffEndo e → A.IsBinEndo e :=
    fun ⟨s, hs⟩ => ⟨s.subst ![.var 1, .var 0, .var 1], fun x y => by
      rw [eval_subst_vec3, hs]
      change y + e (x - y) = e x + (y - e y)
      rw [map_sub]
      abel⟩
  refine ⟨h0, haddT, hnegT, hbin, fun {r} hr {e} => ?_⟩
  let toHom (u : AddMonoid.End α) : α →+ α := u
  refine Subring.closure_induction (p := fun (r : AddMonoid.End α) _ =>
    ∀ e : α →+ α, A.IsDiffEndo e →
      A.IsDiffEndo ((toHom r).comp e) ∧ A.IsDiffEndo (e.comp (toHom r)))
    ?_ ?_ ?_ ?_ ?_ ?_ hr e
  · rintro r ⟨q, hq⟩ e ⟨s, hs⟩
    have hq' : ∀ x y : α, A.eval q ![x, y] = toHom r x + (y - toHom r y) := hq
    refine ⟨⟨q.subst ![s.subst ![.var 0, .var 1, .var 2], .var 0], fun x y z => ?_⟩,
      ⟨s.subst ![.var 0, q.subst ![.var 1, .var 2], .var 2], fun x y z => ?_⟩⟩
    · rw [eval_subst_vec2, eval_subst_vec3, hs, hq']
      simp only [eval, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, map_add, AddMonoidHom.comp_apply]
      abel
    · rw [eval_subst_vec3, eval_subst_vec2, hq', hs]
      simp only [eval, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, AddMonoidHom.comp_apply, map_add, map_sub]
      abel
  · exact fun e _ =>
      ⟨(AddMonoidHom.zero_comp e : (0 : α →+ α).comp e = 0).symm ▸ h0,
        (AddMonoidHom.comp_zero e : e.comp (0 : α →+ α) = 0).symm ▸ h0⟩
  · exact fun e he => ⟨(AddMonoidHom.id_comp e).symm ▸ he, (AddMonoidHom.comp_id e).symm ▸ he⟩
  · exact fun r₁ r₂ _ _ h₁ h₂ e he =>
      ⟨(AddMonoidHom.add_comp (toHom r₁) (toHom r₂) e).symm ▸ haddT (h₁ e he).1 (h₂ e he).1,
        (AddMonoidHom.comp_add e (toHom r₁) (toHom r₂)).symm ▸ haddT (h₁ e he).2 (h₂ e he).2⟩
  · exact fun r _ hr e he =>
      ⟨(AddMonoidHom.neg_comp (toHom r) e).symm ▸ hnegT (hr e he).1,
        (AddMonoidHom.comp_neg e (toHom r)).symm ▸ hnegT (hr e he).2⟩
  · exact fun r₁ r₂ _ _ h₁ h₂ e he =>
      ⟨(AddMonoidHom.comp_assoc e (toHom r₂) (toHom r₁)).symm ▸ (h₁ _ (h₂ e he).1).1,
        (AddMonoidHom.comp_assoc (toHom r₂) (toHom r₁) e) ▸ (h₂ _ (h₁ e he).2).2⟩

/-- Congruence simplicity of a nontrivial finite affine idempotent algebra makes `α` a simple
module over the subring `Subring.closure {r : AddMonoid.End α | A.IsBinEndo r}`. -/
theorem isSimpleModule_binEndoClosure {sig : AlgSig} {α : Type u} [Finite α]
    {A : IdemAlg sig α} [AddCommGroup α] (hcard : 2 ≤ Nat.card α) (hsimp : A.IsSimple)
    (hadd : ∀ {n : ℕ} (f : sig.toLanguage.Functions n) (x y : Fin n → α),
      A.op f (fun i => x i + y i) = A.op f x + A.op f y) :
    IsSimpleModule (Subring.closure {r : AddMonoid.End α | A.IsBinEndo r}) α := by
  let R := Subring.closure {r : AddMonoid.End α | A.IsBinEndo r}
  have hnt : Nontrivial α := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  refine (isSimpleModule_iff R α).mpr ⟨fun M => ?_⟩
  let θ : SetRel α α := {p | p.1 - p.2 ∈ M}
  have hθ_eq : Equivalence (fun a b => (a, b) ∈ θ) :=
    ⟨fun a => show a - a ∈ M from (sub_self a).symm ▸ M.zero_mem,
      fun {a b} hab => show b - a ∈ M from neg_sub a b ▸ M.neg_mem hab,
      fun {a b c} hab hbc => by
        change a - c ∈ M
        rw [show a - c = (a - b) + (b - c) by abel]
        exact M.add_mem hab hbc⟩
  have hθ_sub : (A.prod A).IsSubalg θ := by
    intro n f x hx
    let opHom : (Fin n → α) →+ α :=
      { toFun := A.op f, map_zero' := A.op_idem f 0, map_add' := hadd f }
    let e (j : Fin n) : AddMonoid.End α := opHom.comp (AddMonoidHom.single (fun _ => α) j)
    have heR (j : Fin n) : e j ∈ R := Subring.subset_closure <| by
      refine ⟨.func f fun k => .var (if k = j then 0 else 1), fun u v => ?_⟩
      have hvec : (fun k : Fin n => if k = j then u else v) =
          Pi.single j u + (fun _ => v) - Pi.single j v := funext fun k => by
        by_cases hk : k = j
        · subst hk
          simp only [↓reduceIte, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
            add_sub_cancel_right]
        · simp only [hk, ↓reduceIte, Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hk,
            zero_add, sub_zero]
      have heval : A.eval (.func f fun k => .var (if k = j then 0 else 1)) ![u, v] =
          opHom (fun k => if k = j then u else v) := by
        simp only [eval, Term.realize_func, funMap_toStructure, Term.realize_var, opHom,
          AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        congr 1
        funext k
        split_ifs <;> rfl
      rw [heval, hvec, map_sub, map_add]
      change e j u + A.op f (fun _ => v) - e j v = e j u + (v - e j v)
      rw [A.op_idem f v, add_sub_assoc]
    have hdiff : A.op f (Prod.fst ∘ x) - A.op f (Prod.snd ∘ x) =
        ∑ j : Fin n, (⟨e j, heR j⟩ : R) • ((x j).1 - (x j).2) := by
      change opHom (Prod.fst ∘ x) - opHom (Prod.snd ∘ x) = _
      rw [← map_sub, show Prod.fst ∘ x - Prod.snd ∘ x =
          ∑ j : Fin n, Pi.single j ((x j).1 - (x j).2) from
        funext fun k => by simp [Finset.sum_apply, Pi.single_apply], map_sum]
      rfl
    change A.op f (Prod.fst ∘ x) - A.op f (Prod.snd ∘ x) ∈ M
    rw [hdiff]
    exact M.sum_mem fun j _ => M.smul_mem ⟨e j, heR j⟩ (hx j)
  rcases hsimp θ ⟨hθ_eq, hθ_sub⟩ with hid | huniv
  · exact Or.inl ((Submodule.eq_bot_iff M).mpr fun a ha => by
      have hmem : (a, 0) ∈ SetRel.id := hid ▸ (show a - 0 ∈ M by rwa [sub_zero])
      exact hmem)
  · exact Or.inr (Submodule.eq_top_iff'.mpr fun a => by
      have hmem : (a, 0) ∈ θ := huniv.symm ▸ Set.mem_univ (a, 0)
      simpa only [θ, Set.mem_ofPred_eq, sub_zero] using hmem)

/-- On a nontrivial finite simple affine Taylor algebra, the identity endomorphism is
difference-realizable (yielding the Maltsev term `x + (y - z)`). -/
theorem isDiffEndo_id_of_simple {sig : AlgSig} {α : Type u} [Finite α]
    {A : IdemAlg sig α} [AddCommGroup α] (hcard : 2 ≤ Nat.card α) (ht : A.HasTaylorTerm)
    (hsimp : A.IsSimple)
    (hadd : ∀ {n : ℕ} (f : sig.toLanguage.Functions n) (x y : Fin n → α),
      A.op f (fun i => x i + y i) = A.op f x + A.op f y) :
    A.IsDiffEndo (AddMonoidHom.id α) := by
  obtain ⟨e₀, he₀, he₀ne⟩ := exists_nonzero_isDiffEndo_of_hasTaylorTerm hcard ht hadd
  obtain ⟨h0, haddT, hnegT, hbin, hideal⟩ := isDiffEndo_twoSided_closure A
  have := isSimpleModule_binEndoClosure hcard hsimp hadd
  let T : AddSubgroup (AddMonoid.End α) :=
    { carrier := {e | A.IsDiffEndo e}, zero_mem' := h0, add_mem' := haddT, neg_mem' := hnegT }
  exact Cslib.ForMathlib.one_mem_of_isSimpleModule_of_twoSided _ T (fun hr _ he => hideal hr he)
    (Subring.subset_closure (hbin he₀)) he₀ he₀ne

/-- From an affine Maltsev term `x + (y - z)` on an `AddCommGroup` of size `2 ≤ |α| < p`
with `p` prime, choosing `c * p ≡ 1 [MOD |α|]` constructs a `p`-ary cyclic term. -/
theorem exists_cyclic_eval_of_maltsev {sig : AlgSig} {α : Type u}
    {A : IdemAlg sig α} [AddCommGroup α] (hcard2 : 2 ≤ Nat.card α)
    (hm : A.IsDiffEndo (AddMonoidHom.id α)) {p : ℕ} (hp : p.Prime) (hcard : Nat.card α < p) :
    ∃ t : sig.toLanguage.Term (Fin p), ∀ x : Fin p → α,
      A.eval t (fun i => x ⟨(i.val + 1) % p, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) =
        A.eval t x := by
  obtain ⟨s, hs⟩ := hm
  let z0 : Fin p := ⟨0, hp.pos⟩
  let step (u : sig.toLanguage.Term (Fin p)) (i : Fin p) : sig.toLanguage.Term (Fin p) :=
    s.subst ![u, .var i, .var z0]
  have hstep : ∀ u i (x : Fin p → α),
      A.eval (step u i) x = A.eval u x + (x i - x z0) := fun u i x =>
    (eval_subst_vec3 A s u (.var i) (.var z0) x).trans (hs (A.eval u x) (x i) (x z0))
  let addAll (u : sig.toLanguage.Term (Fin p)) : sig.toLanguage.Term (Fin p) :=
    (List.finRange p).foldl step u
  have hfold : ∀ (l : List (Fin p)) (u : sig.toLanguage.Term (Fin p)) (x : Fin p → α),
      A.eval (l.foldl step u) x = A.eval u x + (l.map x).sum - l.length • x z0 := by
    intro l
    induction l with
    | nil => intro u x; simp
    | cons i is ih =>
      intro u x
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons, ih, hstep,
        succ_nsmul, sub_eq_add_neg, neg_add]
      ac_rfl
  have hiter : ∀ (c : ℕ) (x : Fin p → α),
      A.eval (addAll^[c] (.var z0)) x =
        x z0 + c • ((List.finRange p).map x).sum - (c * p) • x z0 := by
    intro c x
    induction c with
    | zero => simp
    | succ c ih =>
      rw [Function.iterate_succ_apply', hfold, List.length_finRange, ih,
        succ_nsmul, Nat.succ_mul, add_nsmul]
      simp only [sub_eq_add_neg, neg_add]
      ac_rfl
  have hcop : Nat.Coprime p (Nat.card α) :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hcard)
  obtain ⟨c, -, hc⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by omega)
  refine ⟨addAll^[c] (.var z0), fun x => ?_⟩
  have hcp : c * p = 1 + c * p / Nat.card α * Nat.card α := by
    have hmod : c * p % Nat.card α = 1 := by rwa [Nat.mul_comm]
    have hdiv := Nat.div_add_mod (c * p) (Nat.card α)
    rw [hmod, Nat.mul_comm (Nat.card α)] at hdiv
    omega
  have heval : ∀ y : Fin p → α,
      A.eval (addAll^[c] (.var z0)) y = c • ((List.finRange p).map y).sum := by
    intro y
    rw [hiter, hcp, add_nsmul, one_nsmul, mul_nsmul, card_nsmul_eq_zero', add_zero,
      add_sub_cancel_left]
  rw [heval, heval]
  congr 1
  have hrot : (List.finRange p).map
      (fun i => x ⟨(i.val + 1) % p, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) =
      ((List.finRange p).map x).rotate 1 := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_rotate,
        List.length_map, List.length_finRange, Fin.val_cast]
      rfl
  rw [hrot]
  exact (List.rotate_perm ((List.finRange p).map x) 1).sum_eq

public section

/-- Every nonempty cyclic subdirect subalgebra `R ⊆ Fin p → α` of a finite simple absorption-free
idempotent Taylor algebra `A` (with `Nat.card α < p`, `p` prime) contains a constant tuple
(proof of [Barto and Kozik][BartoKozik2012], Section 4.1 Theorem 4.2, via Lemma 4.4, pp. 19–24). -/
theorem exists_const_of_cyclic_subalg_absFree {sig : AlgSig} {α : Type*} [Finite α]
    (A : IdemAlg sig α) (ht : A.HasTaylorTerm) (hAF : A.IsAbsFree) (hsimp : A.IsSimple)
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card α < p)
    {R : Set (Fin p → α)} (hR : (A.pow p).IsSubalg R) (hne : R.Nonempty)
    (hcyc : IsCyclicRel R)
    (hsub : ∀ a : α, ∃ x ∈ R, x ⟨0, hp.pos⟩ = a) :
    ∃ a : α, (fun _ : Fin p => a) ∈ R := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  have : Nonempty α := ⟨x₀ ⟨0, hp.pos⟩⟩
  rcases lt_or_ge (Nat.card α) 2 with hcard1 | hcard2
  · have : Subsingleton α := by
      cases nonempty_fintype α
      exact Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
    exact ⟨x₀ ⟨0, hp.pos⟩,
      (show (fun _ : Fin p => x₀ ⟨0, hp.pos⟩) = x₀ from
        funext fun _ => Subsingleton.elim _ _) ▸ hx₀⟩
  by_cases hRU : R = Set.univ
  · exact ⟨x₀ ⟨0, hp.pos⟩, hRU.symm ▸ Set.mem_univ _⟩
  obtain ⟨m, _, hmp, g, hgsurj, hg, hrel⟩ :=
    exists_surjHom_of_proper_cyclic_absFree ht hAF hsimp hp.two_le hR hRU hcyc hsub
  let ess (j : Fin m) : Prop :=
    ∀ y : Fin m → α, ∃ u v : α, g (Function.update y j u) ≠ g (Function.update y j v)
  have hins (j : Fin m) (hj : ¬ ess j) :
      ∀ (y : Fin m → α) (u v : α), g (Function.update y j u) = g (Function.update y j v) := by
    simp only [ess, not_forall, not_exists, not_not] at hj
    exact Set.eq_univ_iff_forall.mp <|
      (coordInsensitive_eq_empty_or_univ ht hAF g hg j).resolve_left
        (Set.ne_empty_iff_nonempty.mpr hj)
  have hdep (y₁ y₂ : Fin m → α) (heq : ∀ j : Fin m, ess j → y₁ j = y₂ j) : g y₁ = g y₂ := by
    suffices ∀ k ≤ m, g (fun i : Fin m => if i.val < k then y₁ i else y₂ i) = g y₂ by
      simpa only [Fin.isLt, ↓reduceIte] using this m le_rfl
    intro k
    induction k with
    | zero => exact fun _ => by simp
    | succ k ih =>
      intro hk
      let yk : Fin m → α := fun i => if i.val < k then y₁ i else y₂ i
      have hstep : (fun i : Fin m => if i.val < k + 1 then y₁ i else y₂ i) =
          Function.update yk ⟨k, hk⟩ (y₁ ⟨k, hk⟩) := funext fun i => by
        by_cases hi : i = ⟨k, hk⟩
        · subst hi
          simp [yk]
        · have : i.val ≠ k := fun h => hi (Fin.ext h)
          simp [yk, Function.update_of_ne hi, show (i.val < k + 1) ↔ (i.val < k) by omega]
      have hyk : Function.update yk ⟨k, hk⟩ (y₂ ⟨k, hk⟩) = yk := funext fun i => by
        by_cases hi : i = ⟨k, hk⟩ <;> simp [yk, hi]
      have hupd : g (Function.update yk ⟨k, hk⟩ (y₁ ⟨k, hk⟩)) =
          g (Function.update yk ⟨k, hk⟩ (y₂ ⟨k, hk⟩)) :=
        if hj : ess ⟨k, hk⟩ then congrArg (g ∘ Function.update yk ⟨k, hk⟩) (heq _ hj)
        else hins _ hj _ _ _
      exact (hstep ▸ hupd).trans (hyk.symm ▸ ih (Nat.le_of_succ_le hk))
  have : Nontrivial α := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : Fin m, ess j₁ := by
    by_contra hnone
    obtain ⟨a₁, a₂, ha₁₂⟩ := exists_pair_ne α
    obtain ⟨y₁, hy₁⟩ := hgsurj a₁
    obtain ⟨y₂, hy₂⟩ := hgsurj a₂
    exact ha₁₂ (hy₁.symm.trans ((hdep y₁ y₂ fun j hj => (hnone ⟨j, hj⟩).elim).trans hy₂))
  by_cases htwo : ∃ j₂ : Fin m, j₂ ≠ j₁ ∧ ess j₂
  · obtain ⟨j₂, hj₂ne, hj₂⟩ := htwo
    obtain ⟨L, hL⟩ := exists_commuting_unitalLoop hsimp g hg hj₂ne.symm hj₁ hj₂
    obtain ⟨⟨grp, hadd⟩⟩ := exists_addCommGroup_of_unitalLoop ht hL
    let : AddCommGroup α := grp
    obtain ⟨t, ht_cyc⟩ :=
      exists_cyclic_eval_of_maltsev hcard2 (isDiffEndo_id_of_simple hcard2 ht hsimp hadd) hp hcard
    let y : Fin p → α :=
      (A.pow p).eval t fun k : Fin p => fun i : Fin p =>
        x₀ ⟨(i.val + k.val) % p, Nat.mod_lt _ hp.pos⟩
    have hy_eval (i : Fin p) :
        y i = A.eval t (fun k : Fin p => x₀ ⟨(k.val + i.val) % p, Nat.mod_lt _ hp.pos⟩) :=
      (eval_pi (fun _ : Fin p => A) t _ i).trans <|
        congrArg (A.eval t) (funext fun k => congrArg x₀ (Fin.ext (by simp [Nat.add_comm])))
    have hy_const (s : ℕ) :
        A.eval t (fun k : Fin p => x₀ ⟨(k.val + s) % p, Nat.mod_lt _ hp.pos⟩) = y ⟨0, hp.pos⟩ := by
      induction s with
      | zero => exact (hy_eval ⟨0, hp.pos⟩).symm
      | succ s ih =>
        have hstep := ht_cyc (fun k : Fin p => x₀ ⟨(k.val + s) % p, Nat.mod_lt _ hp.pos⟩)
        have hfun : (fun k : Fin p => x₀ ⟨((k.val + 1) % p + s) % p, Nat.mod_lt _ hp.pos⟩) =
            fun k : Fin p => x₀ ⟨(k.val + (s + 1)) % p, Nat.mod_lt _ hp.pos⟩ :=
          funext fun k => congrArg x₀ (Fin.ext (by
            simp only [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 s]))
        exact (hfun ▸ hstep).trans ih
    exact ⟨y ⟨0, hp.pos⟩,
      (funext fun i => (hy_eval i).trans (hy_const i.val) : y = _) ▸
        hR.eval_mem t fun k => hcyc.shift_mem k.val hx₀⟩
  · let h : α → α := fun a => g (Function.update (fun _ => x₀ ⟨0, hp.pos⟩) j₁ a)
    have hg_eq (y : Fin m → α) : g y = h (y j₁) :=
      hdep y (Function.update (fun _ => x₀ ⟨0, hp.pos⟩) j₁ (y j₁)) fun j hj => by
        have hj_eq : j = j₁ := by_contra fun hne' => htwo ⟨j, hne', hj⟩
        subst hj_eq
        simp only [Function.update_self]
    exact exists_const_of_unique_essential hp hcard (Nat.succ_pos j₁.val) (by omega)
      ⟨x₀, hx₀⟩ hcyc h
      (Finite.surjective_iff_bijective.mp fun a =>
        let ⟨y, hy⟩ := hgsurj a
        ⟨y j₁, (hg_eq y).symm.trans hy⟩)
      fun x hx => (hrel x hx).trans (hg_eq _)

end

end IdemAlg

end Cslib.Logic.Polymorphism
