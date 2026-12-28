/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.Absorption.Binary
public import CslibFrontier.Logics.Polymorphism.FourTypes.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Defs

import CslibFrontier.Foundations.Algebra.Group.ShiftAddSubgroup
import CslibFrontier.Logics.Polymorphism.FourTypes
import CslibFrontier.Logics.Polymorphism.PCLinear.AffineSum
import Mathlib.Data.ZMod.Basic

/-!
# Homomorphism Collapse from Polynomially Complete × Additive-Sum Products

This submodule proves that no prime linear WNU algebra is polynomially complete and establishes
the homomorphism-collapse theorem: every surjective homomorphism
`g : (∀ j : Fin r, β j) × δ → γ` from a product of finite binary-absorption-free, central-free,
Taylor, polynomially complete `wnuSig m` algebras and a finite coordinatewise-sum `AddCommGroup`
WNU algebra onto a nontrivial polynomially complete `wnuSig m` algebra factors as an isomorphism
through a single coordinate `j : Fin r`.

The collapse proceeds by (1) dropping ignored polynomially complete coordinates and showing `g` is
injective in each remaining active coordinate (via heterogeneous coordinate insensitivity and
simplicity), (2) showing at least one polynomially complete coordinate is active (ruling out a pure
additive-sum surjection), (3) proving the kernel of `g` on the additive-sum block `δ` is
independent of the polynomially complete coordinates (using `u + 0 + … + 0 = u` and a unary
swapping polynomial), and (4) descending to the quotient `δ / K` and proving global injectivity by
induction on `r` using the binary polynomial `if x = a₁ ∧ y = a₂ then a₂ else a₁`, after which
simplicity of the target forces `r' = 1` and a subsingleton quotient.

Background algebraic foundations follow [Barto and Kozik][BartoKozik2012] and
[Barto, Krokhin, and Willard][BartoKrokhinWillard2017].

## Main definitions

No new public definitions; all algebraic predicates are reused from
`CslibFrontier.Logics.Polymorphism.IdemAlg`,
`CslibFrontier.Logics.Polymorphism.Absorption.Binary`, and
`CslibFrontier.Logics.Polymorphism.FourTypes.Basic`.

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.IsPrimeLinearWNU.not_isPolynomiallyComplete`: no prime linear
  WNU algebra is polynomially complete.
* `Cslib.Logic.Polymorphism.IdemAlg.eq_of_hom_sum_of_isPolynomiallyComplete`: every homomorphism
  from a polynomially complete `wnuSig m` algebra to an `AddCommGroup` equipped with coordinatewise
  `m`-ary sum is constant.
* `Cslib.Logic.Polymorphism.IdemAlg.exists_coord_equiv_of_surjHom_pc_sum`: every surjective
  homomorphism from a finite product of admissible polynomially complete algebras times a finite
  additive-sum `AddCommGroup` algebra onto a nontrivial polynomially complete algebra is an
  algebra isomorphism on a single polynomially complete coordinate.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
-/

namespace Cslib.Logic.Polymorphism.IdemAlg

open Cslib.ForMathlib.AddSubgroup FirstOrder.Language

universe u v w

/-! ### Internal homomorphism, simplicity, and injectivity helpers -/

/-- Every reflexive subalgebra `Γ` of a finite power `C.pow r` is preserved by every polynomial
operation of `C`. -/
theorem polyOp_mem_of_refl_isSubalg {sig : AlgSig} {γ : Type*} {C : IdemAlg sig γ}
    {r : ℕ} {Γ : Set (Fin r → γ)} (hΓ : (C.pow r).IsSubalg Γ)
    (hrefl : ∀ c : γ, (fun _ : Fin r => c) ∈ Γ)
    {k : ℕ} {f : (Fin k → γ) → γ} (hf : C.IsPolyOp f)
    {xs : Fin k → Fin r → γ} (hxs : ∀ i, xs i ∈ Γ) :
    (fun j => f (fun i => xs i j)) ∈ Γ := by
  obtain ⟨t, ht⟩ := hf
  have hmem : (C.pow r).eval t (Sum.elim xs fun c _ => c) ∈ Γ :=
    hΓ.eval_mem t (Sum.rec hxs hrefl)
  have heq : (fun j => f (fun i => xs i j)) = (C.pow r).eval t (Sum.elim xs fun c _ => c) :=
    funext fun j => by
      rw [pow, eval_pi, ← ht]
      exact congrArg (C.eval t) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))
  exact heq ▸ hmem

/-- No nontrivial algebra over the unary idempotent signature `wnuSig 1` is polynomially complete
(every unary term evaluates to either a variable or a constant). -/
theorem not_isPolynomiallyComplete_of_wnuSig_one {γ : Type*} [Nontrivial γ]
    {C : IdemAlg (wnuSig 1) γ} : ¬ C.IsPolynomiallyComplete := by
  classical
  intro hPC
  obtain ⟨a, b, hab⟩ := exists_pair_ne γ
  obtain ⟨t, ht⟩ := hPC 1 (fun x => if x 0 = a then b else a)
  obtain ⟨_ | _, hi⟩ := exists_var_eval_wnuSig_one C t
  · have h0 := ht fun _ => a
    simp only [hi, Sum.elim_inl, ↓reduceIte] at h0
    exact hab h0
  · have ha := ht fun _ => a
    have hb := ht fun _ => b
    simp only [hi, Sum.elim_inr, id_eq, ↓reduceIte] at ha
    simp only [hi, Sum.elim_inr, id_eq, hab.symm, ↓reduceIte] at hb
    exact hab (hb.symm.trans ha)

/-- No nontrivial polynomially complete `wnuSig m` algebra is a surjective homomorphic image of a
coordinatewise-sum `AddCommGroup` algebra (for `m ≥ 2`, the Maltsev operation's graph in `C.pow 4`
is a reflexive subalgebra, contradicting a binary polynomial mapping `(c₀, c₀) ↦ c₁` and all other
inputs to `c₀`). -/
theorem not_isPolynomiallyComplete_of_surj_sum {m : ℕ} [NeZero m]
    {β : Type u} [AddCommGroup β] {B : IdemAlg (wnuSig m) β}
    (hB : ∀ x : Fin m → β, B.op (wnuOp m) x = ∑ k : Fin m, x k)
    {γ : Type v} [Nontrivial γ] {C : IdemAlg (wnuSig m) γ}
    (g : β → γ)
    (hg : ∀ x : Fin m → β, g (B.op (wnuOp m) x) = C.op (wnuOp m) (g ∘ x))
    (hgsurj : Function.Surjective g) :
    ¬ C.IsPolynomiallyComplete := by
  classical
  by_cases hm1 : m = 1
  · subst hm1
    exact not_isPolynomiallyComplete_of_wnuSig_one
  have hm2 : 2 ≤ m := by have := NeZero.pos m; omega
  intro hPC
  obtain ⟨c₀, c₁, hne⟩ := exists_pair_ne γ
  obtain ⟨a₀, rfl⟩ := hgsurj c₀
  obtain ⟨a₁, rfl⟩ := hgsurj c₁
  let M (x y z : γ) : γ :=
    C.op (wnuOp m) (fun l => if l.val = 0 then x else if l.val = 1 then z else y)
  have hM_hom (a b c : β) : M (g a) (g b) (g c) = g (a - b + c) := by
    rw [← sum_maltsev_eq hm2 (nsmul_eq_self_of_equiv_sum (Equiv.refl β) hB b) a c, ← hB, hg]
    simp only [M, Function.comp_def, apply_ite g]
  let Γ : Set (Fin 4 → γ) := {w | w 3 = M (w 0) (w 1) (w 2)}
  have hΓ : (C.pow 4).IsSubalg Γ := by
    rintro n ⟨rfl⟩ x hx
    choose a ha using fun i => hgsurj (x i 0)
    choose b hb using fun i => hgsurj (x i 1)
    choose c hc using fun i => hgsurj (x i 2)
    have hcoord (j : Fin 4) (u : Fin n → β) (hu : ∀ i, g (u i) = x i j) :
        (C.pow 4).op (wnuOp n) x j = g (∑ i, u i) := by
      simp only [pow, pi_op, ← hB u, hg, Function.comp_def, hu]
    have h3 : (C.pow 4).op (wnuOp n) x 3 = g (∑ i, (a i - b i + c i)) :=
      hcoord 3 _ fun i => by rw [← hM_hom, ha i, hb i, hc i, ← hx i]
    dsimp only [Γ]
    rw [show (⟨rfl⟩ : (wnuSig n).toLanguage.Functions n) = wnuOp n from rfl,
      Set.mem_ofPred_eq, h3, hcoord 0 a ha, hcoord 1 b hb, hcoord 2 c hc, hM_hom]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hrefl (c : γ) : (fun _ : Fin 4 => c) ∈ Γ := by
    obtain ⟨a, rfl⟩ := hgsurj c
    dsimp only [Γ]
    rw [Set.mem_ofPred_eq, hM_hom, sub_add_cancel]
  let xs : Fin 2 → Fin 4 → γ := ![ ![g a₀, g a₀, g a₁, g a₁], ![g a₀, g a₁, g a₁, g a₀] ]
  have hxs (i : Fin 2) : xs i ∈ Γ := by
    match i with
    | 0 => simp only [Γ, Set.mem_ofPred_eq, xs, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, hM_hom, sub_self, zero_add]
    | 1 => simp only [Γ, Set.mem_ofPred_eq, xs, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, hM_hom, sub_add_cancel]
  have hmem : _ = M _ _ _ := polyOp_mem_of_refl_isSubalg hΓ hrefl
    (hPC 2 fun x => if x 0 = g a₀ ∧ x 1 = g a₀ then g a₁ else g a₀) hxs
  simp only [xs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hne.symm,
    and_self, and_false, false_and, ↓reduceIte, hM_hom, sub_add_cancel] at hmem
  exact hne hmem

/-- Simplicity reflects along a bijective `wnuSig m` algebra homomorphism. -/
theorem isSimple_of_equiv_wnuSig {m : ℕ} [NeZero m] {α β : Type*}
    {A : IdemAlg (wnuSig m) α} {B : IdemAlg (wnuSig m) β}
    (e : α ≃ β)
    (he : ∀ x : Fin m → α, e (A.op (wnuOp m) x) = B.op (wnuOp m) (e ∘ x))
    (hB : B.IsSimple) : A.IsSimple := by
  intro θ hθ
  have he_symm (y : Fin m → β) : e.symm (B.op (wnuOp m) y) = A.op (wnuOp m) (e.symm ∘ y) := by
    apply e.injective
    rw [e.apply_symm_apply, he]
    congr 1
    funext i
    exact (e.apply_symm_apply (y i)).symm
  let η : SetRel β β := {p | (e.symm p.1, e.symm p.2) ∈ θ}
  have hη : B.IsCong η := by
    refine ⟨⟨fun b => hθ.1.refl (e.symm b), fun h => hθ.1.symm h,
      fun h1 h2 => hθ.1.trans h1 h2⟩, ?_⟩
    rintro n ⟨hnm⟩ x hx
    subst n
    have hmem : (e.symm (B.op (wnuOp m) (Prod.fst ∘ x)),
        e.symm (B.op (wnuOp m) (Prod.snd ∘ x))) ∈ θ := by
      rw [he_symm, he_symm]
      exact hθ.2.op_mem (wnuOp m) (fun i => (e.symm (x i).1, e.symm (x i).2)) hx
    exact hmem
  rcases hB η hη with hηid | hηuniv
  · left
    ext ⟨a₁, a₂⟩
    have hmem : (a₁, a₂) ∈ θ ↔ (e a₁, e a₂) ∈ η := by
      simp only [η, Set.mem_ofPred_eq, Equiv.symm_apply_apply]
    rw [hmem, hηid]
    exact e.injective.eq_iff
  · right
    refine Set.eq_univ_of_forall fun ⟨a₁, a₂⟩ => ?_
    have hmem : (e a₁, e a₂) ∈ η := hηuniv.symm ▸ trivial
    simpa only [η, Set.mem_ofPred_eq, Equiv.symm_apply_apply] using hmem

/-- Heterogeneous coordinate-insensitivity dichotomy: for a homomorphism `g : A.prod B → C` where
`A` is simple and binary-absorption-free and `B` is finite, Taylor, and central-free, `g` either
ignores its left argument identically or is injective in its left argument for every right
argument. -/
theorem hom_prod_eq_or_inj_left {sig : AlgSig} {α β γ : Type*} [Finite β]
    {A : IdemAlg sig α} {B : IdemAlg sig β} {C : IdemAlg sig γ}
    (hsimpA : A.IsSimple) (hBAFA : A.IsBinAbsFree)
    (htB : B.HasTaylorTerm) (hCFB : B.IsCentralFree)
    (g : α × β → γ)
    (hg : ∀ {n : ℕ} (f : sig.toLanguage.Functions n) (x : Fin n → α × β),
      g ((A.prod B).op f x) = C.op f (g ∘ x)) :
    (∀ (b : β) (a₁ a₂ : α), g (a₁, b) = g (a₂, b)) ∨
    (∀ b : β, Function.Injective (fun a => g (a, b))) := by
  rcases isEmpty_or_nonempty α with hE | ⟨⟨a₀⟩⟩
  · exact Or.inl fun _ a₁ => hE.elim a₁
  let R : Set (β × (α × α)) := {p | g (p.2.1, p.1) = g (p.2.2, p.1)}
  have hR : (B.prod (A.prod A)).IsSubalg R := fun _ f x hx =>
    (hg f (fun i => ((x i).2.1, (x i).1))).trans
      ((congrArg (C.op f) (funext hx)).trans (hg f (fun i => ((x i).2.2, (x i).1))).symm)
  let S : Set β := {b : β | ∀ p : α × α, (b, p) ∈ R}
  by_cases hSne : S.Nonempty
  · have hSU : S = Set.univ := by_contra fun hneU =>
      hCFB S hSne hneU (isCentralSubalg_leftCenter_of_isBinAbsFree htB (hBAFA.prod hBAFA) hR
        fun b => ⟨(a₀, a₀), rfl⟩)
    exact Or.inl fun b a₁ a₂ => Set.eq_univ_iff_forall.mp hSU b (a₁, a₂)
  · refine Or.inr fun b a₁ a₂ ha => ?_
    let θ : SetRel α α := {p | g (p.1, b) = g (p.2, b)}
    have hθ : A.IsCong θ :=
      ⟨⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩, fun _ f x hx => by
        have hm := hR.op_mem f (fun i => (b, x i)) hx
        simp only [R, Set.mem_ofPred_eq, prod_op, Function.comp_def, B.op_idem] at hm
        exact hm⟩
    have hθ_eq : θ = SetRel.id := (hsimpA θ hθ).resolve_right fun hU =>
      hSne ⟨b, fun ⟨x₁, x₂⟩ => Set.eq_univ_iff_forall.mp hU (x₁, x₂)⟩
    exact (hθ_eq ▸ ha : (a₁, a₂) ∈ (SetRel.id : Set (α × α)))

/-- In a polynomially complete `wnuSig m` algebra, any nonempty subset `S` closed under `wnuOp m`
whenever at least one argument belongs to `S` must be all of `Set.univ`. -/
theorem pc_oneEntry_closed_eq_univ {m : ℕ} [NeZero m] {α : Type*}
    {A : IdemAlg (wnuSig m) α} (hPC : A.IsPolynomiallyComplete)
    {S : Set α} (hSne : S.Nonempty)
    (hclosed : ∀ (x : Fin m → α) (l : Fin m), x l ∈ S → A.op (wnuOp m) x ∈ S) :
    S = Set.univ := by
  obtain ⟨s₀, hs₀⟩ := hSne
  refine Set.eq_univ_iff_forall.mpr fun b => by_contra fun hb => ?_
  classical
  obtain ⟨t, ht⟩ := hPC 1 (fun x => if x 0 = s₀ then b else s₀)
  have hterm : ∀ t' : (wnuSig m).toLanguage.Term (Fin 1 ⊕ α),
      A.eval t' (Sum.elim (fun _ => s₀) id) ∈ S ∨
        A.eval t' (Sum.elim (fun _ => s₀) id) = A.eval t' (Sum.elim (fun _ => b) id) := by
    intro t'
    induction t' with
    | var v =>
      rcases v with _ | _
      · exact Or.inl hs₀
      · exact Or.inr rfl
    | @func n f ts ih =>
      rcases f with ⟨hnm⟩
      subst n
      by_cases hex : ∃ l : Fin m, A.eval (ts l) (Sum.elim (fun _ => s₀) id) ∈ S
      · obtain ⟨l, hl⟩ := hex
        exact Or.inl (hclosed (fun i => A.eval (ts i) (Sum.elim (fun _ => s₀) id)) l hl)
      · exact Or.inr (congrArg (A.op (wnuOp m))
          (funext fun i => (ih i).resolve_left fun h => hex ⟨i, h⟩))
  have h0 : A.eval t (Sum.elim (fun _ => s₀) id) = b := by
    simp only [ht, ↓reduceIte]
  have h1 : A.eval t (Sum.elim (fun _ => b) id) = s₀ := by
    simp only [ht, show b ≠ s₀ from fun h => hb (h ▸ hs₀), ↓reduceIte]
  rcases hterm t with h | h
  · exact hb (h0 ▸ h)
  · exact hb ((h0.symm.trans (h.trans h1)) ▸ hs₀)

/-- For a homomorphism `g : (∀ j, β j) × δ → γ` from a finite product of polynomially complete
`wnuSig m` algebras and a coordinatewise-sum `AddCommGroup` algebra, the equality relation
`g (y, u) = g (y, v)` on `δ` does not depend on the `PC` tuple `y`. -/
theorem hom_pc_sum_kernel_indep {m : ℕ} [NeZero m] {r : ℕ} {β : Fin r → Type v}
    {P : ∀ j, IdemAlg (wnuSig m) (β j)} (hPC : ∀ j, (P j).IsPolynomiallyComplete)
    {δ : Type w} [AddCommGroup δ] {L : IdemAlg (wnuSig m) δ}
    (hL : ∀ x : Fin m → δ, L.op (wnuOp m) x = ∑ k : Fin m, x k)
    {γ : Type u} {C : IdemAlg (wnuSig m) γ}
    (g : (∀ j, β j) × δ → γ)
    (hg : ∀ x : Fin m → (∀ j, β j) × δ,
      g (((IdemAlg.pi P).prod L).op (wnuOp m) x) = C.op (wnuOp m) (g ∘ x))
    {y₁ y₂ : ∀ j, β j} {u v : δ} (heq : g (y₁, u) = g (y₁, v)) :
    g (y₂, u) = g (y₂, v) := by
  have hcoord : ∀ (j : Fin r) (y : ∀ k, β k),
      g (y, u) = g (y, v) → ∀ a : β j,
        g (Function.update y j a, u) = g (Function.update y j a, v) := by
    intro j y hy a
    let S : Set (β j) := {b | g (Function.update y j b, u) = g (Function.update y j b, v)}
    have hS_univ : S = Set.univ := by
      refine pc_oneEntry_closed_eq_univ (hPC j) ⟨y j, ?_⟩ fun x l hl => ?_
      · simpa only [S, Set.mem_ofPred_eq, Function.update_eq_self] using hy
      · let X (d : δ) : Fin m → (∀ k, β k) × δ := fun i =>
          (Function.update y j (x i), if i = l then d else 0)
        have hcomp : g ∘ X u = g ∘ X v := by
          funext i
          by_cases hi : i = l
          · subst hi
            simpa only [Function.comp_apply, X, ↓reduceIte, S, Set.mem_ofPred_eq] using hl
          · simp only [Function.comp_apply, X, hi, ↓reduceIte]
        have hX (d : δ) : ((IdemAlg.pi P).prod L).op (wnuOp m) (X d) =
            (Function.update y j ((P j).op (wnuOp m) x), d) := by
          refine Prod.ext (funext fun k => ?_) ?_
          · by_cases hk : k = j
            · subst hk
              simp only [prod_op, pi_op, Function.comp_apply, X, Function.update_self]
            · simp only [prod_op, pi_op, Function.comp_apply, X, Function.update_of_ne hk,
                (P k).op_idem]
          · simp only [prod_op, Function.comp_apply, X, hL, Finset.sum_ite_eq', Finset.mem_univ,
              ↓reduceIte]
        calc g (Function.update y j ((P j).op (wnuOp m) x), u)
            = g (((IdemAlg.pi P).prod L).op (wnuOp m) (X u)) := by rw [hX u]
          _ = C.op (wnuOp m) (g ∘ X u) := hg (X u)
          _ = C.op (wnuOp m) (g ∘ X v) := congrArg (C.op (wnuOp m)) hcomp
          _ = g (((IdemAlg.pi P).prod L).op (wnuOp m) (X v)) := (hg (X v)).symm
          _ = g (Function.update y j ((P j).op (wnuOp m) x), v) := by rw [hX v]
    exact Set.eq_univ_iff_forall.mp hS_univ a
  let z : ℕ → ∀ j : Fin r, β j := fun k j => if (j : ℕ) < k then y₂ j else y₁ j
  have hreach : ∀ k ≤ r, g (z k, u) = g (z k, v) := by
    intro k hk
    induction k with
    | zero =>
      have hz0 : z 0 = y₁ := funext fun j => by simp only [z, Nat.not_lt_zero, ↓reduceIte]
      rwa [hz0]
    | succ k ih =>
      let j₀ : Fin r := ⟨k, hk⟩
      have hzk1 : z (k + 1) = Function.update (z k) j₀ (y₂ j₀) := by
        ext j
        by_cases hjj : j = j₀
        · subst hjj
          simp only [z, j₀, Nat.lt_add_one, ↓reduceIte, Function.update_self]
        · have hne : (j : ℕ) ≠ k := Fin.val_ne_of_ne hjj
          have hlt : ((j : ℕ) < k + 1) ↔ ((j : ℕ) < k) := by omega
          simp only [z, hlt, Function.update_of_ne hjj]
      rw [hzk1]
      exact hcoord j₀ (z k) (ih (Nat.le_of_succ_le hk)) (y₂ j₀)
  have hzr : z r = y₂ := funext fun j => by simp only [z, j.isLt, ↓reduceIte]
  rw [← hzr]
  exact hreach r le_rfl

/-- Two-factor injectivity upgrade: if `A` is polynomially complete and `h : A.prod B → C` is a
homomorphism that is separately injective in each factor, then `h` is globally injective (using
the binary polynomial `if x = a₁ ∧ y = a₂ then a₂ else a₁` on `A`). -/
theorem injective_of_hom_prod_pc {sig : AlgSig} {α β γ : Type*}
    {A : IdemAlg sig α} {B : IdemAlg sig β} {C : IdemAlg sig γ}
    (hPCA : A.IsPolynomiallyComplete)
    (h : α × β → γ)
    (hh : ∀ {n : ℕ} (f : sig.toLanguage.Functions n) (x : Fin n → α × β),
      h ((A.prod B).op f x) = C.op f (h ∘ x))
    (hinjL : ∀ b : β, Function.Injective (fun a => h (a, b)))
    (hinjR : ∀ a : α, Function.Injective (fun b => h (a, b))) :
    Function.Injective h := by
  classical
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
  by_cases ha : a₁ = a₂
  · subst ha
    exact Prod.ext rfl (hinjR a₁ heq)
  · obtain ⟨t, ht⟩ := hPCA 2 (fun x => if x 0 = a₁ ∧ x 1 = a₂ then a₂ else a₁)
    let g (y₁ y₂ : β) : β :=
      B.eval t (Sum.elim (fun i : Fin 2 => cond (i == 0) y₁ y₂) fun _ => b₁)
    have heval (p₁ p₂ : α × β) :
        h (if p₁.1 = a₁ ∧ p₂.1 = a₂ then a₂ else a₁, g p₁.2 p₂.2) =
          C.eval t (Sum.elim (fun i : Fin 2 => cond (i == 0) (h p₁) (h p₂))
            fun a => h (a, b₁)) := by
      have hfst : Prod.fst ∘ Sum.elim (fun i : Fin 2 => cond (i == 0) p₁ p₂)
          (fun a => (a, b₁)) =
          Sum.elim (fun i : Fin 2 => cond (i == 0) p₁.1 p₂.1) id :=
        funext (Sum.rec (fun ⟨i, _⟩ => by cases i <;> rfl) fun _ => rfl)
      have hsnd : Prod.snd ∘ Sum.elim (fun i : Fin 2 => cond (i == 0) p₁ p₂)
          (fun a => (a, b₁)) =
          Sum.elim (fun i : Fin 2 => cond (i == 0) p₁.2 p₂.2) fun _ => b₁ :=
        funext (Sum.rec (fun ⟨i, _⟩ => by cases i <;> rfl) fun _ => rfl)
      have hcomp : h ∘ Sum.elim (fun i : Fin 2 => cond (i == 0) p₁ p₂)
          (fun a => (a, b₁)) =
          Sum.elim (fun i : Fin 2 => cond (i == 0) (h p₁) (h p₂)) fun a => h (a, b₁) :=
        funext (Sum.rec (fun ⟨i, _⟩ => by cases i <;> rfl) fun _ => rfl)
      have hp : (A.prod B).eval t (Sum.elim (fun i : Fin 2 => cond (i == 0) p₁ p₂)
          fun a => (a, b₁)) =
          (if p₁.1 = a₁ ∧ p₂.1 = a₂ then a₂ else a₁, g p₁.2 p₂.2) := by
        rw [eval_prod, hfst, hsnd, ht]
        rfl
      rw [← hp, map_eval h hh t, hcomp]
    have hconst : g b₁ b₁ = b₁ := by
      have hfun : (Sum.elim (fun i : Fin 2 => cond (i == 0) b₁ b₁) fun _ : α => b₁) =
          fun _ => b₁ :=
        funext (Sum.rec (fun ⟨i, _⟩ => by cases i <;> rfl) fun _ => rfl)
      simp only [g, hfun, B.eval_const]
    have h1 : h (a₁, b₁) =
        C.eval t (Sum.elim (fun i : Fin 2 => cond (i == 0) (h (a₁, b₁)) (h (a₁, b₁)))
          fun a => h (a, b₁)) := by
      have hv := heval (a₁, b₁) (a₁, b₁)
      simpa only [ha, and_false, ↓reduceIte, hconst] using hv
    have h21 : g b₂ b₁ = b₁ := by
      have hv := heval (a₂, b₂) (a₁, b₁)
      simp only [Ne.symm ha, false_and, ↓reduceIte, ← heq] at hv
      exact hinjR a₁ (hv.trans h1.symm)
    have h22 : g b₂ b₂ = b₁ := by
      have hv := heval (a₂, b₂) (a₂, b₂)
      simp only [Ne.symm ha, false_and, ↓reduceIte, ← heq] at hv
      exact hinjR a₁ (hv.trans h1.symm)
    have hl := heval (a₁, b₂) (a₁, b₁)
    have hr := heval (a₁, b₂) (a₂, b₂)
    simp only [ha, and_false, ↓reduceIte, h21] at hl
    simp only [and_self, ↓reduceIte, h22] at hr
    rw [← heq] at hr
    exact absurd (hinjL b₁ (hl.trans hr.symm)) ha

/-- Inductive injectivity upgrade for a homomorphism `h : (∀ j : Fin r, β j) × δ → γ` that is
injective in every polynomially complete coordinate `j` and in the right factor `δ`. -/
theorem injective_of_hom_pi_pc_prod {sig : AlgSig} {r : ℕ} {β : Fin r → Type v}
    {P : ∀ j, IdemAlg sig (β j)} (hPC : ∀ j, (P j).IsPolynomiallyComplete)
    {δ : Type w} {Q : IdemAlg sig δ} {γ : Type u} {C : IdemAlg sig γ}
    (h : (∀ j, β j) × δ → γ)
    (hh : ∀ {n : ℕ} (f : sig.toLanguage.Functions n) (x : Fin n → (∀ j, β j) × δ),
      h (((IdemAlg.pi P).prod Q).op f x) = C.op f (h ∘ x))
    (hinjP : ∀ (j : Fin r) (y : ∀ k, β k) (q : δ),
      Function.Injective (fun a => h (Function.update y j a, q)))
    (hinjQ : ∀ y : ∀ k, β k, Function.Injective (fun q => h (y, q))) :
    Function.Injective h := by
  induction r with
  | zero =>
    rintro ⟨y₁, q₁⟩ ⟨y₂, q₂⟩ heq
    have hy : y₁ = y₂ := funext fun j => Fin.elim0 j
    exact Prod.ext hy (hinjQ y₁ (hy ▸ heq))
  | succ r ih =>
    let P' : ∀ j : Fin r, IdemAlg sig (β j.succ) := fun j => P j.succ
    let h' : β 0 × ((∀ j : Fin r, β j.succ) × δ) → γ :=
      fun p => h (Fin.cons p.1 p.2.1, p.2.2)
    have hh' : ∀ {n : ℕ} (f : sig.toLanguage.Functions n)
        (x : Fin n → β 0 × ((∀ j : Fin r, β j.succ) × δ)),
        h' (((P 0).prod ((IdemAlg.pi P').prod Q)).op f x) = C.op f (h' ∘ x) := by
      intro n f x
      have heq : (Fin.cons ((P 0).op f (Prod.fst ∘ x))
            ((IdemAlg.pi P').op f (Prod.fst ∘ Prod.snd ∘ x)),
            Q.op f (Prod.snd ∘ Prod.snd ∘ x)) =
          ((IdemAlg.pi P).prod Q).op f (fun i => (Fin.cons (x i).1 (x i).2.1, (x i).2.2)) :=
        Prod.ext (funext fun j => Fin.cases rfl (fun _ => rfl) j) rfl
      dsimp only [h', prod_op]
      rw [heq]
      exact hh f _
    have hinjL : ∀ p : (∀ j : Fin r, β j.succ) × δ,
        Function.Injective (fun a => h' (a, p)) := by
      intro ⟨y', q⟩ a₁ a₂ ha
      have hupd (a : β 0) : Function.update (Fin.cons a₁ y') 0 a = Fin.cons a y' :=
        funext (Fin.cases (Function.update_self 0 a (Fin.cons a₁ y')) fun k =>
          Function.update_of_ne (Fin.succ_ne_zero k) a (Fin.cons a₁ y'))
      exact hinjP 0 (Fin.cons a₁ y') q (by simpa only [hupd a₁, hupd a₂] using ha)
    have hinjR : ∀ a : β 0,
        Function.Injective (fun p : (∀ j : Fin r, β j.succ) × δ => h' (a, p)) := by
      intro a
      refine ih (fun j => hPC j.succ) (fun p => h' (a, p)) (fun {n} f x => ?_)
        (fun j y' q b₁ b₂ hb => ?_) (fun y' q₁ q₂ hq => ?_)
      · have heq : (Fin.cons a ((IdemAlg.pi P').op f (Prod.fst ∘ x)), Q.op f (Prod.snd ∘ x)) =
            ((IdemAlg.pi P).prod Q).op f (fun i => (Fin.cons a (x i).1, (x i).2)) :=
          Prod.ext (funext fun j => Fin.cases ((P 0).op_idem f a).symm (fun _ => rfl) j) rfl
        dsimp only [h', prod_op]
        rw [heq]
        exact hh f _
      · have hupd (b : β j.succ) :
            Fin.cons a (Function.update y' j b) = Function.update (Fin.cons a y') j.succ b :=
          funext (Fin.cases
            (Function.update_of_ne (Fin.succ_ne_zero j).symm b (Fin.cons a y')).symm
            fun k' => by
              by_cases hk : k' = j
              · subst hk
                simp only [Fin.cons_succ, Function.update_self]
              · simp only [Fin.cons_succ, Function.update_of_ne hk,
                  Function.update_of_ne (Fin.succ_inj.ne.mpr hk)])
        exact hinjP j.succ (Fin.cons a y') q (by simpa only [← hupd b₁, ← hupd b₂] using hb)
      · exact hinjQ (Fin.cons a y') hq
    rintro ⟨y₁, q₁⟩ ⟨y₂, q₂⟩ heq
    have hp := injective_of_hom_prod_pc (hPC 0) h' hh' hinjL hinjR
      (a₁ := (y₁ 0, (Fin.tail y₁, q₁))) (a₂ := (y₂ 0, (Fin.tail y₂, q₂))) (by
        dsimp only [h']
        rw [Fin.cons_self_tail, Fin.cons_self_tail]
        exact heq)
    simpa only [Fin.cons_self_tail] using
      congrArg (fun p : β 0 × ((∀ j : Fin r, β j.succ) × δ) => (Fin.cons p.1 p.2.1, p.2.2)) hp

/-- Coordinatewise dichotomy for a homomorphism `g : (∀ k : Fin (r + 1), β k) × δ → γ`: when `P j`
is simple and binary-absorption-free and every remaining factor together with `Q` is finite,
central-free, and Taylor, `g` either ignores coordinate `j` (under `j.insertNth`) or is injective
in coordinate `j` for every fixed choice of the remaining coordinates and `u : δ`. -/
theorem hom_pi_prod_coord_eq_or_inj {sig : AlgSig} {r : ℕ}
    {β : Fin (r + 1) → Type v} [∀ k, Finite (β k)]
    {P : ∀ k, IdemAlg sig (β k)} (j : Fin (r + 1))
    (hsimp : (P j).IsSimple) (hBAF : (P j).IsBinAbsFree)
    (hCF : ∀ k : Fin r, (P (j.succAbove k)).IsCentralFree)
    (hT : ∀ k : Fin r, (P (j.succAbove k)).HasTaylorTerm)
    {δ : Type w} [Finite δ] {Q : IdemAlg sig δ} (hCFQ : Q.IsCentralFree) (hTQ : Q.HasTaylorTerm)
    {γ : Type u} {C : IdemAlg sig γ}
    (g : (∀ k, β k) × δ → γ)
    (hg : ∀ {n : ℕ} (f : sig.toLanguage.Functions n) (x : Fin n → (∀ k, β k) × δ),
      g (((IdemAlg.pi P).prod Q).op f x) = C.op f (g ∘ x)) :
    (∀ (y : ∀ k : Fin r, β (j.succAbove k)) (u : δ) (a₁ a₂ : β j),
      g (j.insertNth a₁ y, u) = g (j.insertNth a₂ y, u)) ∨
    (∀ (y : ∀ k : Fin (r + 1), β k) (u : δ),
      Function.Injective fun a => g (Function.update y j a, u)) := by
  let B' : IdemAlg sig (∀ k : Fin r, β (j.succAbove k)) := IdemAlg.pi fun k => P (j.succAbove k)
  let h : β j × ((∀ k : Fin r, β (j.succAbove k)) × δ) → γ :=
    fun p => g (j.insertNth p.1 p.2.1, p.2.2)
  have hh : ∀ {n : ℕ} (f : sig.toLanguage.Functions n)
      (x : Fin n → β j × ((∀ k : Fin r, β (j.succAbove k)) × δ)),
      h (((P j).prod (B'.prod Q)).op f x) = C.op f (h ∘ x) := fun f x => by
    have heq : (j.insertNth ((P j).op f (Prod.fst ∘ x)) (B'.op f (Prod.fst ∘ Prod.snd ∘ x)),
          Q.op f (Prod.snd ∘ Prod.snd ∘ x)) =
        ((IdemAlg.pi P).prod Q).op f fun i => (j.insertNth (x i).1 (x i).2.1, (x i).2.2) :=
      Prod.ext (funext <| j.succAboveCases
        (by simp only [Fin.insertNth_apply_same, prod_op, pi_op, Function.comp_def])
        fun k => by simp only [Fin.insertNth_apply_succAbove, prod_op, pi_op, B',
          Function.comp_def]) rfl
    dsimp only [h]
    rw [prod_op, prod_op, heq]
    exact hg f _
  rcases hom_prod_eq_or_inj_left hsimp hBAF ((HasTaylorTerm.pi hT).prod hTQ)
      ((IsCentralFree.pi hCF).prod hCFQ) h hh with hign | hinj
  · exact Or.inl fun y u a₁ a₂ => hign (y, u) a₁ a₂
  · refine Or.inr fun y u a₁ a₂ ha => hinj (j.removeNth y, u) ?_
    have hupd (a : β j) : j.insertNth a (j.removeNth y) = Function.update y j a :=
      funext <| j.succAboveCases
        (by simp only [Fin.insertNth_apply_same, Function.update_self])
        fun k => by simp only [Fin.insertNth_apply_succAbove, Fin.removeNth,
          Function.update_of_ne (j.succAbove_ne k)]
    simpa only [h, hupd] using ha

/-- If a direct product `(IdemAlg.pi P).prod Q` over `Fin (r + 1)` with nonempty `δ` is simple and
every factor `β j` is nontrivial, then `r = 0` and `δ` is a subsingleton. -/
theorem isSimple_pi_prod_collapse {sig : AlgSig} {r : ℕ}
    {β : Fin (r + 1) → Type v} (hnt : ∀ j, ¬ Subsingleton (β j))
    {P : ∀ j, IdemAlg sig (β j)} {δ : Type w} [Nonempty δ] {Q : IdemAlg sig δ}
    (hsimp : ((IdemAlg.pi P).prod Q).IsSimple) :
    r = 0 ∧ Subsingleton δ := by
  classical
  have (j : Fin (r + 1)) : Nontrivial (β j) := not_subsingleton_iff_nontrivial.mp (hnt j)
  let y₀ : ∀ j, β j := fun j => Classical.arbitrary (β j)
  obtain ⟨d₀⟩ := ‹Nonempty δ›
  let θ : SetRel ((∀ j, β j) × δ) ((∀ j, β j) × δ) := {p | p.1.1 0 = p.2.1 0}
  have hθ : ((IdemAlg.pi P).prod Q).IsCong θ :=
    ⟨⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩,
      fun _ f x hx => congrArg ((P 0).op f) (funext hx)⟩
  have hθid : θ = SetRel.id := (hsimp θ hθ).resolve_right fun hU =>
    hnt 0 ⟨fun a₁ a₂ => by
      have hmem : ((Function.update y₀ 0 a₁, d₀), (Function.update y₀ 0 a₂, d₀)) ∈ θ :=
        hU.symm ▸ trivial
      simpa only [θ, Set.mem_ofPred_eq, Function.update_self] using hmem⟩
  refine ⟨by_contra fun hne => ?_, ⟨fun d₁ d₂ => congrArg Prod.snd <|
    SetRel.mem_id.mp (hθid ▸ (show ((y₀, d₁), (y₀, d₂)) ∈ (θ : Set _) from rfl))⟩⟩
  let j₁ : Fin (r + 1) := ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero hne)⟩
  refine hnt j₁ ⟨fun a₁ a₂ => ?_⟩
  have h01 : (0 : Fin (r + 1)) ≠ j₁ := Fin.ne_of_val_ne Nat.zero_ne_one
  have hmem : ((Function.update y₀ j₁ a₁, d₀), (Function.update y₀ j₁ a₂, d₀)) ∈ θ := by
    simp only [θ, Set.mem_ofPred_eq, Function.update_of_ne h01]
  have hid : ((Function.update y₀ j₁ a₁, d₀) : (∀ j, β j) × δ) = (Function.update y₀ j₁ a₂, d₀) :=
    SetRel.mem_id.mp (hθid ▸ hmem)
  simpa only [Function.update_self] using congrFun (congrArg Prod.fst hid) j₁

/-- If a surjective homomorphism `g : (∀ j : Fin (r + 1), β j) × δ → γ` from a nonempty finite
product of nontrivial polynomially complete `wnuSig m` algebras times a coordinatewise-sum
`AddCommGroup` algebra onto a simple algebra `C` is injective in every `PC` coordinate, then `g`
factors as an algebra isomorphism through coordinate `0`. -/
theorem exists_coord_equiv_of_surjHom_pc_sum_inj {m : ℕ} [NeZero m] {r : ℕ}
    {β : Fin (r + 1) → Type v} (hnt : ∀ j, ¬ Subsingleton (β j))
    {P : ∀ j, IdemAlg (wnuSig m) (β j)} (hPC : ∀ j, (P j).IsPolynomiallyComplete)
    {δ : Type w} [AddCommGroup δ] {L : IdemAlg (wnuSig m) δ}
    (hL : ∀ x : Fin m → δ, L.op (wnuOp m) x = ∑ k : Fin m, x k)
    {γ : Type u} {C : IdemAlg (wnuSig m) γ} (hC : C.IsSimple)
    (g : (∀ j, β j) × δ → γ)
    (hg : ∀ x : Fin m → (∀ j, β j) × δ,
      g (((IdemAlg.pi P).prod L).op (wnuOp m) x) = C.op (wnuOp m) (g ∘ x))
    (hgsurj : Function.Surjective g)
    (hinjP : ∀ (j : Fin (r + 1)) (y : ∀ k, β k) (u : δ),
      Function.Injective fun a => g (Function.update y j a, u)) :
    ∃ e : β 0 ≃ γ,
      (∀ x : Fin m → β 0, e ((P 0).op (wnuOp m) x) = C.op (wnuOp m) (e ∘ x)) ∧
      (∀ (y : ∀ k, β k) (u : δ), g (y, u) = e (y 0)) := by
  let K : SetRel δ δ := {p | ∀ y, g (y, p.1) = g (y, p.2)}
  have hK : L.IsCong K :=
    ⟨⟨fun _ _ => rfl, fun h y => (h y).symm, fun h₁ h₂ y => (h₁ y).trans (h₂ y)⟩, by
      rintro n ⟨hnm⟩ x hx y
      subst n
      have hfix (u : Fin m → δ) : g (y, L.op (wnuOp m) u) = C.op (wnuOp m) fun i => g (y, u i) := by
        simpa only [prod_op, Function.comp_def, (IdemAlg.pi P).op_idem] using hg fun i => (y, u i)
      exact (hfix (Prod.fst ∘ x)).trans <| (congrArg _ (funext fun i => hx i y)).trans
        (hfix (Prod.snd ∘ x)).symm⟩
  let q : (∀ j, β j) × Quotient hK.setoid → γ := fun p =>
    Quotient.liftOn p.2 (fun u => g (p.1, u)) fun _ _ h => h p.1
  have hq_hom : ∀ {n : ℕ} (f : (wnuSig m).toLanguage.Functions n)
      (x : Fin n → (∀ j, β j) × Quotient hK.setoid),
      q (((IdemAlg.pi P).prod hK.quotAlg).op f x) = C.op f (q ∘ x) := by
    rintro n ⟨hnm⟩ x
    subst n
    choose u hu using fun i => Quotient.exists_rep (x i).2
    have hx2 : Prod.snd ∘ x = fun i => Quotient.mk hK.setoid (u i) := funext fun i => (hu i).symm
    have hq_op : q (((IdemAlg.pi P).prod hK.quotAlg).op (wnuOp m) x) =
        g (((IdemAlg.pi P).prod L).op (wnuOp m) fun i => ((x i).1, u i)) := by
      rw [prod_op, hx2, hK.quotAlg_op_mk]
      rfl
    exact hq_op.trans <| (hg _).trans <| congrArg (C.op (wnuOp m)) <| funext fun i => by
      simp only [Function.comp_apply, ← hu i, q]
      rfl
  have hq_bij : Function.Bijective q :=
    ⟨injective_of_hom_pi_pc_prod hPC q hq_hom
        (fun j y d => Quotient.inductionOn d fun u => hinjP j y u)
        (fun y d₁ d₂ hd => Quotient.inductionOn₂ d₁ d₂
          (fun _ _ huv => Quotient.sound fun _ => hom_pc_sum_kernel_indep hPC hL g hg huv) hd),
      fun c => by
        obtain ⟨⟨y, u⟩, hy⟩ := hgsurj c
        exact ⟨(y, Quotient.mk hK.setoid u), hy⟩⟩
  let d₀ : Quotient hK.setoid := Quotient.mk hK.setoid 0
  have : Nonempty (Quotient hK.setoid) := ⟨d₀⟩
  obtain ⟨rfl, hQsub⟩ := isSimple_pi_prod_collapse hnt (Q := hK.quotAlg)
    (isSimple_of_equiv_wnuSig (A := (IdemAlg.pi P).prod hK.quotAlg) (B := C)
      (Equiv.ofBijective q hq_bij) (fun x => hq_hom (wnuOp m) x) hC)
  let toS (a : β 0) : ∀ k : Fin 1, β k := fun k => (Fin.eq_zero k).symm ▸ a
  have htoS (z : ∀ k : Fin 1, β k) : toS (z 0) = z := funext fun k => by
    have hk := Fin.eq_zero k
    subst hk
    rfl
  let ψ : β 0 → γ := fun a => q (toS a, d₀)
  have hψ_hom (x : Fin m → β 0) : ψ ((P 0).op (wnuOp m) x) = C.op (wnuOp m) (ψ ∘ x) := by
    have heq : (toS ((P 0).op (wnuOp m) x), d₀) =
        ((IdemAlg.pi P).prod hK.quotAlg).op (wnuOp m) fun i => (toS (x i), d₀) :=
      Prod.ext (htoS ((IdemAlg.pi P).op (wnuOp m) fun i => toS (x i)))
        (hK.quotAlg.op_idem (wnuOp m) d₀).symm
    exact (congrArg q heq).trans (hq_hom (wnuOp m) _)
  have hψ_bij : Function.Bijective ψ :=
    ⟨fun _ _ ha => congrFun (congrArg Prod.fst (hq_bij.1 ha)) 0, fun c => by
      obtain ⟨⟨z, d⟩, rfl⟩ := hq_bij.2 c
      exact ⟨z 0, by simp only [ψ, htoS z, hQsub.elim d₀ d]⟩⟩
  exact ⟨Equiv.ofBijective ψ hψ_bij, hψ_hom, fun y u =>
    have hgu : g (y, u) = q (y, Quotient.mk hK.setoid u) := rfl
    (hgu.trans (congrArg q (Prod.ext (htoS y).symm (hQsub.elim _ d₀)))).trans
      (Equiv.ofBijective_apply ψ hψ_bij (y 0)).symm⟩

public section

/-! ### Cross-module homomorphism collapse and non-PC separation -/

/-- No prime linear WNU algebra is polynomially complete: its bijection with `ZMod p` (for prime
`p`) makes it nontrivial and isomorphic to the coordinatewise-sum algebra on `ZMod p`. -/
theorem IsPrimeLinearWNU.not_isPolynomiallyComplete {m : ℕ} [NeZero m] {α : Type*}
    {A : IdemAlg (wnuSig m) α} (h : A.IsPrimeLinearWNU) : ¬ A.IsPolynomiallyComplete := by
  obtain ⟨_, p, hp, e, he⟩ := h
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have : Nontrivial α := ⟨⟨e.symm 0, e.symm 1, e.symm.injective.ne zero_ne_one⟩⟩
  exact not_isPolynomiallyComplete_of_surj_sum
    (B := addCommGroupWNUAlg m (ZMod p) (nsmul_eq_self_of_equiv_sum e he)) (fun _ => rfl) e.symm
    (fun x => e.injective <| by
      simp only [addCommGroupWNUAlg, wnuAlg_op, Function.comp_apply, Equiv.apply_symm_apply, he])
    e.symm.surjective

/-- Every homomorphism from a polynomially complete `wnuSig m` algebra to an `AddCommGroup`
equipped with coordinatewise `m`-ary sum is constant. -/
theorem eq_of_hom_sum_of_isPolynomiallyComplete {m : ℕ} [NeZero m]
    {α : Type*} {A : IdemAlg (wnuSig m) α} (hPC : A.IsPolynomiallyComplete)
    {β : Type*} [AddCommGroup β] (f : α → β)
    (hf : ∀ x : Fin m → α, f (A.op (wnuOp m) x) = ∑ k : Fin m, f (x k))
    (a b : α) : f a = f b := by
  by_contra hne
  have : Nontrivial α := ⟨⟨a, b, fun h => hne (congrArg f h)⟩⟩
  by_cases hm1 : m = 1
  · subst hm1
    exact not_isPolynomiallyComplete_of_wnuSig_one hPC
  have hm2 : 2 ≤ m := by have := NeZero.pos m; omega
  let θ : SetRel α α := {u | f u.1 = f u.2}
  have hθ : A.IsCong θ :=
    ⟨⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩, by
      rintro _ ⟨rfl⟩ x hx
      exact (hf _).trans <| (Finset.sum_congr rfl fun k _ => hx k).trans (hf _).symm⟩
  have hinj : Function.Injective f := by
    rcases isSimple_of_isPolynomiallyComplete hPC θ hθ with hId | hUniv
    · exact fun x y hxy => SetRel.mem_id.mp (hId ▸ hxy)
    · exact (hne (Set.eq_univ_iff_forall.mp hUniv (a, b))).elim
  have hM : ∀ x y z : β, x ∈ Set.range f → y ∈ Set.range f → z ∈ Set.range f →
      x - y + z ∈ Set.range f := by
    rintro _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨z, rfl⟩
    obtain ⟨w, _, hw⟩ :=
      maltsev_mem_of_map_sum hm2 hf (isSubalg_univ A) (t := x) (u := y) (v := z)
        trivial trivial trivial
    exact ⟨w, hw⟩
  let H : AddSubgroup β := shiftAddSubgroup hM (r₀ := f a) ⟨a, rfl⟩
  have hmf (c : α) : m • f c = f c := by
    have h := (hf fun _ => c).symm.trans (congrArg f (A.op_idem (wnuOp m) c))
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
  have hmH (h : H) : m • h = h := Subtype.ext <| by
    obtain ⟨c, hc⟩ := mem_shiftAddSubgroup.mp h.property
    have h1 : m • (f a + h.val) = f a + h.val := hc ▸ hmf c
    rw [nsmul_add, hmf a] at h1
    exact add_left_cancel h1
  let g (h : H) : α := (mem_shiftAddSubgroup.mp h.property).choose
  have hg_val (h : H) : f (g h) = f a + h.val := (mem_shiftAddSubgroup.mp h.property).choose_spec
  have hg_hom (x : Fin m → H) :
      g ((addCommGroupWNUAlg m H hmH).op (wnuOp m) x) = A.op (wnuOp m) (g ∘ x) := hinj <| by
    rw [hg_val, hf]
    change f a + (∑ k : Fin m, x k).val = ∑ k : Fin m, f (g (x k))
    simp_rw [hg_val, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      hmf a]
    exact congrArg (f a + ·) (map_sum H.subtype x Finset.univ)
  have hg_surj : Function.Surjective g := fun c =>
    let h : H := ⟨f c - f a, mem_shiftAddSubgroup.mpr ⟨c, (add_sub_cancel (f a) (f c)).symm⟩⟩
    ⟨h, hinj ((hg_val h).trans (add_sub_cancel (f a) (f c)))⟩
  exact not_isPolynomiallyComplete_of_surj_sum (B := addCommGroupWNUAlg m H hmH) (fun _ => rfl)
    g hg_hom hg_surj hPC

/-- Every surjective homomorphism from a finite product of admissible polynomially complete
`wnuSig m` algebras times a finite coordinatewise-sum `AddCommGroup` algebra onto a nontrivial
polynomially complete `wnuSig m` algebra factors through a single coordinate `j : Fin r` via an
algebra isomorphism `e : β j ≃ γ`. -/
theorem exists_coord_equiv_of_surjHom_pc_sum
    {m : ℕ} [NeZero m] {r : ℕ}
    {β : Fin r → Type v} [∀ j, Finite (β j)]
    {P : ∀ j, IdemAlg (wnuSig m) (β j)}
    (hPC : ∀ j, (P j).IsPolynomiallyComplete)
    (hBAF : ∀ j, (P j).IsBinAbsFree)
    (hCF : ∀ j, (P j).IsCentralFree)
    (hT : ∀ j, (P j).HasTaylorTerm)
    {δ : Type w} [Finite δ] [AddCommGroup δ] {L : IdemAlg (wnuSig m) δ}
    (hL : ∀ x : Fin m → δ, L.op (wnuOp m) x = ∑ k : Fin m, x k)
    {γ : Type u} [Nontrivial γ] {C : IdemAlg (wnuSig m) γ}
    (hCPC : C.IsPolynomiallyComplete)
    (g : (∀ j, β j) × δ → γ)
    (hg : ∀ x : Fin m → (∀ j, β j) × δ,
      g (((IdemAlg.pi P).prod L).op (wnuOp m) x) = C.op (wnuOp m) (g ∘ x))
    (hgsurj : Function.Surjective g) :
    ∃ (j : Fin r) (e : β j ≃ γ),
      (∀ x : Fin m → β j, e ((P j).op (wnuOp m) x) = C.op (wnuOp m) (e ∘ x)) ∧
      (∀ (y : ∀ k, β k) (u : δ), g (y, u) = e (y j)) := by
  classical
  by_cases hm1 : m = 1
  · subst hm1
    exact absurd hCPC not_isPolynomiallyComplete_of_wnuSig_one
  have htL : L.HasTaylorTerm := hasTaylorTerm_of_addCommGroup_sum
    (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (NeZero.one_le) (Ne.symm hm1))) hL
  have hCF_L : L.IsCentralFree := fun S hne hneU hC =>
    isAbsFree_of_addCommGroup_sum hL S hne hneU hC.1
  induction r with
  | zero =>
    obtain ⟨⟨y₀, _⟩, _⟩ := hgsurj (Classical.arbitrary γ)
    have hfix (x : Fin m → δ) : g (y₀, L.op (wnuOp m) x) = C.op (wnuOp m) fun i => g (y₀, x i) := by
      simpa only [prod_op, Function.comp_def, (IdemAlg.pi P).op_idem] using hg fun i => (y₀, x i)
    refine absurd hCPC (not_isPolynomiallyComplete_of_surj_sum hL (fun u => g (y₀, u)) hfix ?_)
    intro c
    obtain ⟨⟨y, u⟩, rfl⟩ := hgsurj c
    exact ⟨u, congrArg (fun z => g (z, u)) (funext fun j => Fin.elim0 j)⟩
  | succ r ih =>
    by_cases hex : ∃ j : Fin (r + 1), ∀ (y : ∀ k : Fin r, β (j.succAbove k)) (u : δ)
        (a₁ a₂ : β j), g (j.insertNth a₁ y, u) = g (j.insertNth a₂ y, u)
    · obtain ⟨j, hign⟩ := hex
      obtain ⟨⟨y₀, _⟩, _⟩ := hgsurj (Classical.arbitrary γ)
      let g' : (∀ k : Fin r, β (j.succAbove k)) × δ → γ := fun p => g (j.insertNth (y₀ j) p.1, p.2)
      have hg' (x : Fin m → (∀ k : Fin r, β (j.succAbove k)) × δ) :
          g' (((IdemAlg.pi fun k => P (j.succAbove k)).prod L).op (wnuOp m) x) =
            C.op (wnuOp m) (g' ∘ x) := by
        have heq : (j.insertNth (y₀ j)
              ((IdemAlg.pi fun k => P (j.succAbove k)).op (wnuOp m) (Prod.fst ∘ x)),
              L.op (wnuOp m) (Prod.snd ∘ x)) =
            ((IdemAlg.pi P).prod L).op (wnuOp m) fun i => (j.insertNth (y₀ j) (x i).1, (x i).2) :=
          Prod.ext (funext <| j.succAboveCases
            (by simp only [Fin.insertNth_apply_same, prod_op, pi_op, Function.comp_def,
              (P j).op_idem])
            fun k => by simp only [Fin.insertNth_apply_succAbove, prod_op, pi_op,
              Function.comp_def]) rfl
        exact (congrArg g heq).trans (hg _)
      have hfac_drop (y : ∀ k, β k) (u : δ) : g' (j.removeNth y, u) = g (y, u) :=
        (hign (j.removeNth y) u (y₀ j) (y j)).trans
          (congrArg (fun z => g (z, u)) (j.insertNth_self_removeNth y))
      have hg'surj : Function.Surjective g' := fun c => by
        obtain ⟨⟨y, u⟩, hy⟩ := hgsurj c
        exact ⟨(j.removeNth y, u), (hfac_drop y u).trans hy⟩
      obtain ⟨k, e, he, hfac⟩ := ih (fun _ => hPC _) (fun _ => hBAF _) (fun _ => hCF _)
        (fun _ => hT _) g' hg' hg'surj
      exact ⟨j.succAbove k, e, he, fun y u => (hfac_drop y u).symm.trans (hfac (j.removeNth y) u)⟩
    · have hg_all : ∀ {n : ℕ} (f : (wnuSig m).toLanguage.Functions n)
          (x : Fin n → (∀ k, β k) × δ),
          g (((IdemAlg.pi P).prod L).op f x) = C.op f (g ∘ x) := by
        rintro _ ⟨rfl⟩ x
        exact hg x
      have hnt (j : Fin (r + 1)) : ¬ Subsingleton (β j) := fun hsub =>
        hex ⟨j, fun y u a₁ a₂ => congrArg (fun a => g (j.insertNth a y, u)) (hsub.elim a₁ a₂)⟩
      have hinj (j : Fin (r + 1)) :=
        (hom_pi_prod_coord_eq_or_inj j (isSimple_of_isPolynomiallyComplete (hPC j)) (hBAF j)
          (fun _ => hCF _) (fun _ => hT _) hCF_L htL g hg_all).resolve_left fun h => hex ⟨j, h⟩
      obtain ⟨e, he, hfac⟩ := exists_coord_equiv_of_surjHom_pc_sum_inj hnt hPC hL
        (isSimple_of_isPolynomiallyComplete hCPC) g hg hgsurj hinj
      exact ⟨0, e, he, hfac⟩

end

end Cslib.Logic.Polymorphism.IdemAlg
