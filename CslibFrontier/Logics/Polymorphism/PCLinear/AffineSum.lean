/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.FourTypes.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.Foundations.Algebra.Group.ShiftAddSubgroup
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
# Additive-Sum WNU Algebras

This submodule isolates the additive structure shared by prime linear WNU algebras, their finite
products, and their nonempty subalgebras (after translating a witness to the origin). Any
`IdemAlg (wnuSig m) β` on an `AddCommGroup β` whose operation is the coordinatewise sum
`∑ k : Fin m, x k` enjoys affine-Maltsev closure (for `2 ≤ m`), complete absorption-freeness
(`IsAbsFree`, hence both `IsBinAbsFree` and `IsCentralFree`), and a WNU/Taylor term (for `2 ≤ m`),
with no finiteness, primality, or vector-space-basis assumption.

Background definitions of idempotent algebras, absorption, and Taylor/WNU terms follow
[Barto and Kozik][BartoKozik2012] and [Barto, Krokhin, and Willard][BartoKrokhinWillard2017].

## Main definitions

* `Cslib.Logic.Polymorphism.IdemAlg.addCommGroupWNUAlg`: the coordinatewise-sum
  `IdemAlg (wnuSig m)` on an `AddCommGroup` satisfying `∀ a, m • a = a`.

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.nsmul_eq_self_of_equiv_sum`: idempotency of a `wnuSig m`
  algebra transported along an equivalence to coordinatewise sum forces `m • z = z`.
* `Cslib.Logic.Polymorphism.IdemAlg.sum_maltsev_eq`: in an `AddCommGroup`, summing
  `(a, c, b, …, b)` over `Fin m` (`2 ≤ m`) gives `a - b + c` whenever `m • b = b`.
* `Cslib.Logic.Polymorphism.IdemAlg.maltsev_mem_of_map_sum`: any map sending `wnuOp m` (`2 ≤ m`)
  to coordinatewise sum in an `AddCommGroup` maps every subalgebra to an affine-Maltsev-closed set.
* `Cslib.Logic.Polymorphism.IdemAlg.isAbsFree_of_addCommGroup_sum`: every coordinatewise-sum WNU
  algebra on an `AddCommGroup` is absorption-free.
* `Cslib.Logic.Polymorphism.IdemAlg.hasTaylorTerm_of_addCommGroup_sum`: every coordinatewise-sum
  WNU algebra of arity `m ≥ 2` on an `AddCommGroup` admits a Taylor term.
* `Cslib.Logic.Polymorphism.IdemAlg.primeLinear_dvd_sub_one`: idempotency of a coordinatewise-sum
  `wnuSig m` algebra transported to `ZMod p` forces `p ∣ m - 1`.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
-/

namespace Cslib.Logic.Polymorphism.IdemAlg

open Cslib.ForMathlib.AddSubgroup FirstOrder.Language

universe u

/-! ### Internal additive-sum helpers -/

/-- Every `k`-ary formal term over `wnuSig m` evaluates in a coordinatewise-sum `AddCommGroup`
algebra as a nonnegative integer linear combination `∑ j, c j • x j`. -/
theorem eval_eq_sum_nsmul_of_addCommGroup_sum {m : ℕ} [NeZero m]
    {β : Type u} [AddCommGroup β] {A : IdemAlg (wnuSig m) β}
    (hA : ∀ x : Fin m → β, A.op (wnuOp m) x = ∑ k : Fin m, x k)
    {k : ℕ} (t : (wnuSig m).toLanguage.Term (Fin k)) :
    ∃ c : Fin k → ℕ, ∀ x : Fin k → β, A.eval t x = ∑ j : Fin k, c j • x j := by
  induction t with
  | var i =>
    refine ⟨fun j => if j = i then 1 else 0, fun x => ?_⟩
    simp only [eval, Term.realize_var, ite_smul, one_nsmul, zero_nsmul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  | @func l f ts ih =>
    rcases f with ⟨rfl⟩
    choose c hc using ih
    refine ⟨fun j => ∑ a : Fin l, c a j, fun x => ?_⟩
    have hop : A.eval (Term.func (wnuOp l) ts) x = ∑ a : Fin l, A.eval (ts a) x := by
      simp only [eval, Term.realize_func, funMap_toStructure, hA]
    rw [show (Term.func ⟨rfl⟩ ts : (wnuSig l).toLanguage.Term (Fin k)) =
      Term.func (wnuOp l) ts from rfl, hop]
    simp_rw [hc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (map_sum (⟨⟨fun n : ℕ => n • x j, zero_nsmul _⟩, fun _ _ => add_nsmul _ _ _⟩ : ℕ →+ β)
      (fun a => c a j) Finset.univ).symm

public section

/-! ### Cross-module additive-sum algebra API -/

/-- The coordinatewise-sum `IdemAlg (wnuSig m)` on an `AddCommGroup β` satisfying
`∀ a : β, m • a = a`. -/
@[expose] def addCommGroupWNUAlg (m : ℕ) [NeZero m] (β : Type u) [AddCommGroup β]
    (hm : ∀ a : β, m • a = a) : IdemAlg (wnuSig m) β :=
  wnuAlg m (fun x => ∑ k : Fin m, x k) fun a => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hm a]

/-- Idempotency of a `wnuSig m` algebra transported along `e : α ≃ β` to coordinatewise sum in an
`AddCommMonoid β` forces `m • z = z` for every `z : β`. -/
theorem nsmul_eq_self_of_equiv_sum {m : ℕ} [NeZero m] {α : Type*}
    {β : Type u} [AddCommMonoid β] {A : IdemAlg (wnuSig m) α} (e : α ≃ β)
    (he : ∀ x : Fin m → α, e (A.op (wnuOp m) x) = ∑ k : Fin m, e (x k)) (z : β) :
    m • z = z := by
  have h := congrArg e (A.op_idem (wnuOp m) (e.symm z))
  simpa only [he, Equiv.apply_symm_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin] using h

/-- Summing `(a, c, b, …, b)` over `Fin m` (`2 ≤ m`) in an `AddCommGroup` yields the Maltsev
combination `a - b + c` whenever `m • b = b` (for `m = 2`, `2 • b = b` forces `b = 0`; for
`m ≥ 3`, `(m - 2) • b = -b`). -/
theorem sum_maltsev_eq {m : ℕ} (hm : 2 ≤ m) {β : Type u} [AddCommGroup β]
    {b : β} (hb : m • b = b) (a c : β) :
    (∑ l : Fin m, if l.val = 0 then a else if l.val = 1 then c else b) = a - b + c := by
  have hfun : (fun l : Fin m => if l.val = 0 then a else if l.val = 1 then c else b) =
      fun l => b + (if ⟨0, by omega⟩ = l then a - b else 0) +
        (if ⟨1, by omega⟩ = l then c - b else 0) := by
    funext l
    simp only [Fin.ext_iff]
    split_ifs <;> first | omega | abel
  have hsb : ∑ _ : Fin m, b = b := by
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [hfun, Finset.sum_add_distrib, Finset.sum_add_distrib, Fintype.sum_ite_eq,
    Fintype.sum_ite_eq, hsb]
  abel

/-- Any map `f : α → β` sending `A.op (wnuOp m)` (`2 ≤ m`) to coordinatewise sum in an
`AddCommGroup β` carries every subalgebra `R` of `A` to a Maltsev-closed set. -/
theorem maltsev_mem_of_map_sum {m : ℕ} [NeZero m] (hm : 2 ≤ m) {α : Type*}
    {β : Type u} [AddCommGroup β] {A : IdemAlg (wnuSig m) α} {f : α → β}
    (hf : ∀ x : Fin m → α, f (A.op (wnuOp m) x) = ∑ k : Fin m, f (x k))
    {R : Set α} (hR : A.IsSubalg R) {t u v : α} (ht : t ∈ R) (hu : u ∈ R) (hv : v ∈ R) :
    ∃ w ∈ R, f w = f t - f u + f v := by
  have hmu : m • f u = f u := by
    have h := (hf fun _ => u).symm.trans (congrArg f (A.op_idem (wnuOp m) u))
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
  refine ⟨A.op (wnuOp m) (fun l => if l.val = 0 then t else if l.val = 1 then v else u),
    hR.op_mem (wnuOp m) _ fun l => by split_ifs <;> assumption, ?_⟩
  simpa only [hf, apply_ite f] using sum_maltsev_eq hm hmu (f t) (f v)

/-- Every coordinatewise-sum `wnuSig m` algebra on an `AddCommGroup` is absorption-free (hence
both binary-absorption-free and central-free): for `m ≥ 2`, any nonempty subalgebra shifts to an
`AddSubgroup H`, and absorption by a term `∑ j, c j • x j` with `(∑ j, c j) • z = z` places every
`c j • z` — and thus `z` itself — inside `H`. -/
theorem isAbsFree_of_addCommGroup_sum {m : ℕ} [NeZero m]
    {β : Type u} [AddCommGroup β] {A : IdemAlg (wnuSig m) β}
    (hA : ∀ x : Fin m → β, A.op (wnuOp m) x = ∑ k : Fin m, x k) :
    A.IsAbsFree := by
  rintro S ⟨r₀, hr₀⟩ hSneU ⟨k, t, hSsub, _, _, hSabs⟩
  obtain ⟨y, hy⟩ : ∃ y : β, y ∉ S := by
    by_contra hall
    push Not at hall
    exact hSneU (Set.eq_univ_of_forall hall)
  by_cases hm : 2 ≤ m
  · have hM (a b c : β) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) : a - b + c ∈ S :=
      let ⟨w, hw, heq⟩ := maltsev_mem_of_map_sum hm (f := id) hA hSsub ha hb hc; heq ▸ hw
    let H : AddSubgroup β := shiftAddSubgroup hM hr₀
    obtain ⟨c, hc⟩ := eval_eq_sum_nsmul_of_addCommGroup_sum hA t
    have hsum_smul (a : β) : ∑ j : Fin k, c j • a = a :=
      (hc fun _ => a).symm.trans (A.eval_const t a)
    have hc_mem (j : Fin k) : c j • (y - r₀) ∈ H := by
      have heval : A.eval t (fun i => r₀ + if i = j then y - r₀ else 0) = r₀ + c j • (y - r₀) := by
        rw [hc]
        simp only [nsmul_add, Finset.sum_add_distrib, hsum_smul, smul_ite, smul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact mem_shiftAddSubgroup.mpr <| heval ▸ hSabs _ j (fun _ => trivial) fun i hij => by
        simpa only [hij, ↓reduceIte, add_zero] using hr₀
    exact hy <| add_sub_cancel r₀ y ▸
      mem_shiftAddSubgroup.mp (hsum_smul (y - r₀) ▸ H.sum_mem fun j _ => hc_mem j)
  · obtain rfl : m = 1 := by have := NeZero.pos m; omega
    obtain ⟨i₀, hi₀⟩ := exists_var_eval_wnuSig_one A t
    exact hy <| by
      simpa only [hi₀, Function.update_self] using hSabs (Function.update (fun _ => r₀) i₀ y) i₀
        (fun _ => trivial) fun i hij => by simpa only [Function.update_of_ne hij] using hr₀

/-- Every coordinatewise-sum `wnuSig m` algebra of arity `m ≥ 2` on an `AddCommGroup` satisfies the
WNU identity on `wnuTerm m` and therefore admits a Taylor term. -/
theorem hasTaylorTerm_of_addCommGroup_sum {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {β : Type u} [AddCommGroup β] {A : IdemAlg (wnuSig m) β}
    (hA : ∀ x : Fin m → β, A.op (wnuOp m) x = ∑ k : Fin m, x k) :
    A.HasTaylorTerm := by
  refine ⟨m, wnuTerm m, isTaylorTerm_of_isWNUTerm ⟨hm, fun x y i j => ?_⟩⟩
  simp only [eval_wnuTerm, hA]
  refine Fintype.sum_equiv (Equiv.swap i j) _ _ fun k => ?_
  by_cases hk : k = i
  · subst hk
    simp only [Equiv.swap_apply_left, Function.update_self]
  · simp only [Function.update_of_ne hk]
    exact (Function.update_of_ne (fun h => hk ((Equiv.swap i j).injective
      (h.trans (Equiv.swap_apply_left i j).symm))) y (fun _ => x)).symm

/-- Idempotency of a `wnuSig m` algebra transported along `e : α ≃ ZMod p` to coordinatewise sum
forces `p ∣ m - 1` (evaluating at `e.symm 1`). -/
theorem primeLinear_dvd_sub_one {m : ℕ} [NeZero m] {α : Type*}
    {A : IdemAlg (wnuSig m) α} {p : ℕ} (e : α ≃ ZMod p)
    (he : ∀ x : Fin m → α, e (A.op (wnuOp m) x) = ∑ k : Fin m, e (x k)) :
    p ∣ m - 1 := by
  have hsum : (m : ZMod p) = 1 := by
    simpa only [nsmul_eq_mul, mul_one] using nsmul_eq_self_of_equiv_sum e he 1
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (NeZero.pos m), Nat.cast_one, hsum, sub_self]

end

end Cslib.Logic.Polymorphism.IdemAlg
