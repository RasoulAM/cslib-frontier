/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.Cyclic.Basic
public import CslibFrontier.Logics.Polymorphism.FourTypes.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Basic.Finite.Defs

import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Essential Reflexive Relations and Affine Special-WNU Collapse

This submodule provides the two endpoints of the simple non-polynomially-complete analysis in
`CslibFrontier.Logics.Polymorphism.FourTypes`:

1. **Minimal essential reflexive subalgebras** (`IsMinEssentialRefl`,
   `exists_minEssentialRefl_of_not_pc`): from an operation outside the polynomial clone
   `P_n ⊆ A^(Fin n → α)` of a finite idempotent algebra, extracts a minimal-arity `k ≥ 2` proper
   reflexive subalgebra `R ⊂neq A.pow k` with full `(k - 1)`-coordinate projections and coordinate
   separation `∀ i ≠ j, ∃ u ∈ R, u i ≠ u j`.
2. **Affine special-WNU collapse to prime linear WNU**
   (`op_eq_sum_of_affineGroup_isSpecialWNUTerm`, `isPrimeLinearWNU_of_op_eq_sum_isSimple`): shows
   that on any `AddCommGroup` commuting with a special WNU algebra `A : IdemAlg (wnuSig m) α`,
   WNU + idempotency + special-WNU identities force `A.op (wnuOp m) x = ∑ i, x i`, and simplicity
   of `A` then forces `(α, +)` to have no proper nontrivial additive subgroups, yielding
   `α ≃+ ZMod p` for prime `p` and `A.IsPrimeLinearWNU`.

## Main definitions

* `Cslib.Logic.Polymorphism.IdemAlg.IsMinEssentialRefl`: minimal-arity proper reflexive subalgebra
  with surjective `(k - 1)`-projections and pairwise coordinate separation.

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.exists_minEssentialRefl_of_not_pc`: every finite
  non-polynomially-complete idempotent algebra admits a minimal essential reflexive subalgebra.
* `Cslib.Logic.Polymorphism.IdemAlg.op_eq_sum_of_affineGroup_isSpecialWNUTerm`: an affine special
  WNU operation coincides with coordinatewise addition.
* `Cslib.Logic.Polymorphism.IdemAlg.isPrimeLinearWNU_of_op_eq_sum_isSimple`: a simple
  nontrivial coordinatewise-sum WNU algebra on an `AddCommGroup` is prime linear WNU.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
-/

namespace Cslib.Logic.Polymorphism.IdemAlg

open FirstOrder.Language

universe u

public section

/-- A proper reflexive subalgebra `R ⊆ Fin k → α` (`2 ≤ k`) whose every `(k - 1)`-coordinate
projection is surjective onto `Fin (k - 1) → α` and which separates every pair of distinct
coordinates. -/
@[expose] def IsMinEssentialRefl {sig : AlgSig} {α : Type u} (A : IdemAlg sig α) (k : ℕ)
    (R : Set (Fin k → α)) : Prop :=
  2 ≤ k ∧
  (A.pow k).IsSubalg R ∧
  (∀ a : α, (fun _ : Fin k => a) ∈ R) ∧
  R ≠ Set.univ ∧
  (∀ (i : Fin k) (y : Fin k → α), ∃ x ∈ R, ∀ j : Fin k, j ≠ i → x j = y j) ∧
  (∀ i j : Fin k, i ≠ j → ∃ x ∈ R, x i ≠ x j)

/-- A finite idempotent algebra that is not polynomially complete admits a minimal-arity essential
reflexive subalgebra `R ⊆ Fin k → α` (`2 ≤ k`). -/
theorem exists_minEssentialRefl_of_not_pc {sig : AlgSig} {α : Type u}
    [Finite α] {A : IdemAlg sig α} (hNotPC : ¬ A.IsPolynomiallyComplete) :
    ∃ (k : ℕ) (R : Set (Fin k → α)), IsMinEssentialRefl A k R := by
  classical
  let P : ℕ → Prop := fun k => 2 ≤ k ∧ ∃ R : Set (Fin k → α),
    (A.pow k).IsSubalg R ∧ (∀ a : α, (fun _ : Fin k => a) ∈ R) ∧
    R ≠ Set.univ ∧ (∀ i j : Fin k, i ≠ j → ∃ x ∈ R, x i ≠ x j)
  have hEx : ∃ k, P k := by
    unfold IsPolynomiallyComplete at hNotPC
    push Not at hNotPC
    obtain ⟨n, f, hf⟩ := hNotPC
    have hn : 0 < n := by
      by_contra h0
      cases Nat.eq_zero_of_not_pos h0
      exact hf ⟨.var (Sum.inr (f Fin.elim0)), fun x => congrArg f (funext fun i => Fin.elim0 i)⟩
    obtain ⟨a₀⟩ : Nonempty α := by
      by_contra hE
      exact hf ⟨.var (Sum.inl ⟨0, hn⟩), fun x => (not_nonempty_iff.mp hE).elim (x ⟨0, hn⟩)⟩
    obtain ⟨a, b, hab⟩ : ∃ a b : α, a ≠ b := by
      by_contra hsub
      push Not at hsub
      exact hf ⟨.var (Sum.inr a₀), fun x => (hsub (f x) a₀).symm⟩
    have : Fintype α := Fintype.ofFinite α
    let e : Fin (Fintype.card (Fin n → α)) ≃ (Fin n → α) := (Fintype.equivFin (Fin n → α)).symm
    refine ⟨Fintype.card (Fin n → α),
      Fintype.one_lt_card_iff.mpr ⟨fun _ => a, fun _ => b, fun h => hab (congrFun h ⟨0, hn⟩)⟩,
      {g | A.IsPolyOp (fun x => g (e.symm x))}, ?_, fun c => ⟨.var (Sum.inr c), fun _ => rfl⟩,
      ?_, ?_⟩
    · intro l op xs hxs
      choose ts hts using hxs
      exact ⟨.func op ts, fun x => congrArg (A.op op) (funext fun r => hts r x)⟩
    · intro hU
      obtain ⟨t, ht⟩ : A.IsPolyOp (fun x => (f ∘ e) (e.symm x)) :=
        Set.eq_univ_iff_forall.mp hU (f ∘ e)
      exact hf ⟨t, fun x => by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using ht x⟩
    · intro i j hij
      obtain ⟨c, hc⟩ : ∃ c : Fin n, e i c ≠ e j c := by
        by_contra hall
        push Not at hall
        exact hij (e.injective (funext hall))
      exact ⟨fun r => e r c,
        ⟨.var (Sum.inl c), fun x => by
          simp only [eval, Term.realize_var, Sum.elim_inl, Equiv.apply_symm_apply]⟩, hc⟩
  obtain ⟨k, ⟨hk2, R, hsub, hrefl, hneU, hsep⟩, hmin⟩ : ∃ k, P k ∧ ∀ m < k, ¬ P m :=
    ⟨Nat.find hEx, Nat.find_spec hEx, fun _ => Nat.find_min hEx⟩
  refine ⟨k, R, hk2, hsub, hrefl, hneU, ?_, hsep⟩
  cases k with
  | zero => omega
  | succ m =>
    intro i y
    by_contra hno
    push Not at hno
    by_cases hm2 : m = 1
    · subst hm2
      obtain ⟨j', hj'i, hj'ne⟩ := hno (fun _ => y ⟨1 - i.val, by omega⟩) (hrefl _)
      have hne : j'.val ≠ i.val := fun h => hj'i (Fin.ext h)
      exact hj'ne (congrArg y (Fin.ext (by dsimp only; omega)).symm)
    · let R' : Set (Fin m → α) := {z | ∃ x ∈ R, z = fun r => x (i.succAbove r)}
      refine hmin m (Nat.lt_succ_self m) ⟨by omega, R', ?_, fun c => ⟨fun _ => c, hrefl c, rfl⟩,
        ?_, ?_⟩
      · intro l op zs hzs
        choose xs hxR hzx using hzs
        exact ⟨(A.pow (m + 1)).op op xs, hsub l op xs hxR,
          funext fun r => by simp only [IdemAlg.pow, pi_op, hzx]⟩
      · intro hU'
        obtain ⟨x, hxR, hx⟩ := (hU'.symm ▸ trivial : (fun r => y (i.succAbove r)) ∈ R')
        obtain ⟨j, hji, hxj⟩ := hno x hxR
        obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hji
        exact hxj (congrFun hx r).symm
      · intro r₁ r₂ hne
        obtain ⟨x, hxR, hxeq⟩ :=
          hsep (i.succAbove r₁) (i.succAbove r₂) fun h => hne (Fin.succAbove_right_injective h)
        exact ⟨fun r => x (i.succAbove r), ⟨x, hxR, rfl⟩, hxeq⟩

/-- On an `AddCommGroup` commuting with `A : IdemAlg (wnuSig m) α` satisfying
`A.IsSpecialWNUTerm (wnuTerm m)`, the WNU, idempotency, and special-WNU identities force
`A.op (wnuOp m) x = ∑ i, x i`. -/
theorem op_eq_sum_of_affineGroup_isSpecialWNUTerm {α : Type u} {m : ℕ} [NeZero m]
    {A : IdemAlg (wnuSig m) α} (hw : A.IsSpecialWNUTerm (wnuTerm m))
    [AddCommGroup α]
    (hadd : ∀ {n : ℕ} (f : (wnuSig m).toLanguage.Functions n) (x y : Fin n → α),
      A.op f (fun i => x i + y i) = A.op f x + A.op f y) :
    ∀ x : Fin m → α, A.op (wnuOp m) x = ∑ i : Fin m, x i := by
  let i₀ : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
  let g : α → α := fun a => A.op (wnuOp m) (Function.update (fun _ => 0) i₀ a)
  have hzero : A.op (wnuOp m) (fun _ => 0) = 0 := A.op_idem (wnuOp m) 0
  have hwnu : ∀ (i : Fin m) (a : α),
      A.op (wnuOp m) (Function.update (fun _ => 0) i a) = g a := fun i a => by
    simpa only [g, eval_wnuTerm] using hw.1.2 0 a i i₀
  have hdecomp : ∀ x : Fin m → α, A.op (wnuOp m) x = ∑ i : Fin m, g (x i) := fun x => by
    have hsum_upd : ∀ s : Finset (Fin m),
        A.op (wnuOp m) (fun j => if j ∈ s then x j else 0) = ∑ i ∈ s, g (x i) := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty =>
        simpa only [Finset.notMem_empty, ↓reduceIte, Finset.sum_empty] using hzero
      | insert a s ha ih =>
        have hsplit : (fun j => if j ∈ insert a s then x j else 0) =
            fun j => Function.update (fun _ => (0 : α)) a (x a) j + (if j ∈ s then x j else 0) := by
          funext j
          by_cases hja : j = a
          · subst hja
            simp only [Finset.mem_insert_self, ↓reduceIte, Function.update_self, ha, add_zero]
          · simp only [Finset.mem_insert, hja, false_or, Function.update_of_ne hja, zero_add]
        rw [hsplit, hadd, hwnu, ih, Finset.sum_insert ha]
    simpa only [Finset.mem_univ, ↓reduceIte] using hsum_upd Finset.univ
  let gHom : α →+ α := AddMonoidHom.mk' g fun a b => by
    have hsplit : Function.update (fun _ : Fin m => (0 : α)) i₀ (a + b) =
        fun j => Function.update (fun _ => 0) i₀ a j + Function.update (fun _ => 0) i₀ b j := by
      funext j
      by_cases hj : j = i₀
      · subst hj; simp only [Function.update_self]
      · simp only [Function.update_of_ne hj, add_zero]
    simpa only [g, hsplit] using hadd (wnuOp m) _ _
  have hgid : ∀ a : α, g (g a) = g a := fun a => by simpa only [g, eval_wnuTerm] using hw.2 0 a i₀
  have hid : ∀ a : α, g a = a := fun a => by
    have hm : m • g a = a := by
      simpa only [A.op_idem, Finset.sum_const, Finset.card_univ, Fintype.card_fin] using
        (hdecomp (fun _ => a)).symm
    calc
      g a = gHom (m • g a) := by rw [hm]; rfl
      _ = m • g (g a) := map_nsmul gHom m (g a)
      _ = m • g a := by rw [hgid a]
      _ = a := hm
  intro x
  simp only [hdecomp x, hid]

/-- If `A : IdemAlg (wnuSig m) α` (`2 ≤ m`) is nontrivial, simple, and given by coordinatewise
sum in an `AddCommGroup α`, then `α` has no proper nontrivial additive subgroups, hence
`α ≃+ ZMod p` for prime `p` and `A.IsPrimeLinearWNU`. -/
theorem isPrimeLinearWNU_of_op_eq_sum_isSimple {α : Type u} [Nontrivial α] {m : ℕ} [NeZero m]
    {A : IdemAlg (wnuSig m) α} (hm : 2 ≤ m) (hsimp : A.IsSimple)
    [AddCommGroup α]
    (hsum : ∀ x : Fin m → α, A.op (wnuOp m) x = ∑ i : Fin m, x i) :
    A.IsPrimeLinearWNU := by
  have : IsSimpleAddGroup α :=
    { toNontrivial := inferInstance
      eq_bot_or_eq_top_of_normal := fun H _ => by
        let θ : SetRel α α := {p | p.1 - p.2 ∈ H}
        have hθ : A.IsCong θ :=
          ⟨⟨fun a => by change a - a ∈ H; rw [sub_self]; exact H.zero_mem,
            fun {a b} h => by
              change b - a ∈ H
              rw [← neg_sub a b]
              exact H.neg_mem h,
            fun {a b c} h1 h2 => by
              change a - c ∈ H
              rw [← sub_add_sub_cancel a b c]
              exact H.add_mem h1 h2⟩,
            fun {n} f x hx => by
              cases f with
              | up hn =>
                cases hn
                change A.op (wnuOp m) (fun i => (x i).1) - A.op (wnuOp m) (fun i => (x i).2) ∈ H
                rw [hsum, hsum, ← Finset.sum_sub_distrib]
                exact H.sum_mem fun i _ => hx i⟩
        rcases hsimp θ hθ with hid | huniv
        · left
          ext a
          simp only [AddSubgroup.mem_bot]
          refine ⟨fun ha => ?_, fun ha => ha ▸ H.zero_mem⟩
          have hmem : (a, (0 : α)) ∈ (SetRel.id : Set (α × α)) :=
            hid ▸ (show a - 0 ∈ H by rwa [sub_zero])
          exact hmem
        · right
          ext a
          simp only [AddSubgroup.mem_top, iff_true]
          have hmem : (a, (0 : α)) ∈ θ := huniv.symm ▸ Set.mem_univ (a, 0)
          exact show a ∈ H by rwa [show a = a - 0 by rw [sub_zero]] }
  have hp : (Nat.card α).Prime := IsSimpleAddGroup.prime_card
  let e : α ≃+ ZMod (Nat.card α) := (zmodAddCyclicAddEquiv (G := α) inferInstance).symm
  exact ⟨hm, Nat.card α, hp, e.toEquiv, fun x => by
    change e (A.op (wnuOp m) x) = ∑ i : Fin m, e (x i)
    rw [hsum]
    exact map_sum e x Finset.univ⟩

end

end Cslib.Logic.Polymorphism.IdemAlg
