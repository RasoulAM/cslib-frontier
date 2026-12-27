/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Basic
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Reduction
import CslibFrontier.Logics.Propositional.CSP.PrimitivePositive.Polymorphism
import Mathlib.GroupTheory.OrderOfElement

/-!
# Domain restriction, equivalence transport, and core retractions for finite-domain CSPs

This module provides semantic domain restriction (`restrictSem`), equivalence transport
(`transportSem`), and the endomorphism-minimization core retraction construction on finite
domains ([BartoKrokhinWillard2017], Section 3.2, p. 9, Theorem 16 and the core paragraph
immediately following it; [Bodirsky2026], Section 2.4, Proposition 2.7, extended to relational
structures in Section 17.1, arXiv v3 HTML).

Any unary polymorphism `r : D → D` preserves exact-arity satisfiability on its image
(`exactCSPSAT_restrictSem_eq_of_endomorphism`). On a finite domain, choosing an endomorphism of
minimum range cardinality and taking an idempotent iterate yields a retraction onto a core
(`exists_idempotent_core_endomorphism`). Equivalence transport transfers `ExactCSPSAT`, `IsCore`,
and constant-expanded polymorphisms across `D₁ ≃ D₂` (in particular, into `Fin n : Type`).

## Main definitions

* `Cslib.Complexity.FinCSP.restrictSem`: restriction of list semantics to a subset `S : Set D`.
* `Cslib.Complexity.FinCSP.transportSem`: transport of list semantics along an equivalence
  `e : D₁ ≃ D₂`.

## Main results

* `Cslib.Complexity.FinCSP.exactCSPSAT_restrictSem_eq_of_endomorphism`: restricting to the image
  of any unary polymorphism leaves `ExactCSPSAT` unchanged.
* `Cslib.Complexity.FinCSP.exactCSPSAT_transportSem`: equivalence transport leaves `ExactCSPSAT`
  unchanged.
* `Cslib.Complexity.FinCSP.isCore_transportSem_iff`: `IsCore` is invariant under equivalence
  transport.
* `Cslib.Complexity.FinCSP.hasPolymorphism_withConsts_of_transportSem`: constant-expanded
  polymorphisms pull back across equivalence transport.
* `Cslib.Complexity.FinCSP.exists_idempotent_core_endomorphism`: existence of an idempotent
  retraction onto a finite core.
-/

namespace Cslib.Complexity.FinCSP

open Cslib.Logic Cslib.Logic.PL Cslib.Complexity

public section

/-- Restrict list semantics `sem` of a constraint language to a subset `S : Set D` by mapping
tuples in `S` back into `D` via `Subtype.val`. -/
@[expose] def restrictSem {D Rel : Type*} (sem : Rel → List D → Bool) (S : Set D) :
    Rel → List S → Bool :=
  fun r l ↦ sem r (l.map Subtype.val)

/-- Transport list semantics `sem` of a constraint language along a domain equivalence
`e : D₁ ≃ D₂`. -/
@[expose] def transportSem {D₁ D₂ Rel : Type*} (e : D₁ ≃ D₂) (sem : Rel → List D₁ → Bool) :
    Rel → List D₂ → Bool :=
  fun r l ↦ sem r (l.map e.symm)

/-- Composing a unary polymorphism of `restrictSem sem (Set.range r)` with a unary polymorphism
`r : D → D` yields a unary polymorphism of `(arity, sem)`. -/
private theorem hasPolymorphism_comp_unary {D Rel : Type*}
    {arity : Rel → ℕ} {sem : Rel → List D → Bool} {r : D → D}
    (hr : CSP.HasPolymorphism arity sem (fun x : Fin 1 → D ↦ r (x 0)))
    {g : Set.range r → Set.range r}
    (hg : CSP.HasPolymorphism arity (restrictSem sem (Set.range r))
      (fun x : Fin 1 → Set.range r ↦ g (x 0))) :
    CSP.HasPolymorphism arity sem
      (fun x : Fin 1 → D ↦ (g ⟨r (x 0), ⟨x 0, rfl⟩⟩).val) := by
  intro rel a ha
  have hg' := hg rel (fun _ i ↦ ⟨r (a 0 i), ⟨a 0 i, rfl⟩⟩) fun _ ↦ by
    rw [CSP.mem_relation_iff, restrictSem, List.map_ofFn]
    exact hr rel a ha
  rw [CSP.mem_relation_iff, restrictSem, List.map_ofFn] at hg'
  exact hg'

/-- There exists a unary polymorphism minimizing `Nat.card` of its range (the minimum range
cardinality on a finite domain). -/
private theorem exists_min_range_endomorphism {D Rel : Type*}
    (arity : Rel → ℕ) (sem : Rel → List D → Bool) :
    ∃ e : D → D,
      CSP.HasPolymorphism arity sem (fun x : Fin 1 → D ↦ e (x 0)) ∧
      ∀ g : D → D, CSP.HasPolymorphism arity sem (fun x : Fin 1 → D ↦ g (x 0)) →
        Nat.card (Set.range e) ≤ Nat.card (Set.range g) := by
  classical
  have hne : ∃ n : ℕ, ∃ e : D → D,
      CSP.HasPolymorphism arity sem (fun x : Fin 1 → D ↦ e (x 0)) ∧
      Nat.card (Set.range e) = n :=
    ⟨Nat.card (Set.range (id : D → D)), id, fun _ ↦ isPolymorphism_projection (0 : Fin 1) _, rfl⟩
  obtain ⟨e, he, hcard⟩ := Nat.find_spec hne
  exact ⟨e, he, fun g hg ↦ hcard ▸ Nat.find_min' hne ⟨g, hg, rfl⟩⟩

/-- Any unary polymorphism sharing the range of a minimum-range endomorphism induces a core on its
range. -/
private theorem isCore_restrictSem_of_min_range_endomorphism {D Rel : Type*} [Finite D]
    (arity : Rel → ℕ) (sem : Rel → List D → Bool) {e r : D → D}
    (hr : CSP.HasPolymorphism arity sem (fun x : Fin 1 → D ↦ r (x 0)))
    (hrange : Set.range r = Set.range e)
    (hmin : ∀ g : D → D, CSP.HasPolymorphism arity sem (fun x : Fin 1 → D ↦ g (x 0)) →
      Nat.card (Set.range e) ≤ Nat.card (Set.range g)) :
    IsCore arity (restrictSem sem (Set.range r)) := by
  intro g hg
  let f : D → D := fun d ↦ (g ⟨r d, ⟨d, rfl⟩⟩).val
  have hf : CSP.HasPolymorphism arity sem (fun x : Fin 1 → D ↦ f (x 0)) :=
    hasPolymorphism_comp_unary hr hg
  have hsub : Set.range f ⊆ Set.range r := fun _ ⟨d, hd⟩ ↦ hd ▸ (g ⟨r d, ⟨d, rfl⟩⟩).property
  have heq : Set.range f = Set.range r :=
    Set.eq_of_subset_of_ncard_le hsub
      (by simpa only [← Nat.card_coe_set_eq, hrange] using hmin f hf) (Set.toFinite _)
  rw [← Finite.surjective_iff_bijective]
  rintro ⟨y, hy⟩
  obtain ⟨d, rfl⟩ := heq.symm ▸ hy
  exact ⟨⟨r d, ⟨d, rfl⟩⟩, rfl⟩

/-- Every constraint language over a finite domain admits an idempotent endomorphism whose range
is a core ([BartoKrokhinWillard2017], Section 3.2, p. 9, Theorem 16 and the core paragraph
immediately following it; [Bodirsky2026], Section 2.4, Proposition 2.7, extended to relational
structures in Section 17.1, arXiv v3 HTML). -/
theorem exists_idempotent_core_endomorphism {D Rel : Type*} [Finite D]
    (arity : Rel → ℕ) (sem : Rel → List D → Bool) :
    ∃ r : D → D,
      CSP.HasPolymorphism arity sem (fun x : Fin 1 → D ↦ r (x 0)) ∧
      (∀ x : D, r (r x) = r x) ∧
      IsCore arity (restrictSem sem (Set.range r)) := by
  obtain ⟨e, he, hmin⟩ := exists_min_range_endomorphism arity sem
  let f : Set.range e → Set.range e := fun x ↦ ⟨e x.val, ⟨x.val, rfl⟩⟩
  have hf : CSP.HasPolymorphism arity (restrictSem sem (Set.range e))
      (fun x : Fin 1 → Set.range e ↦ f (x 0)) := fun rel a ha ↦ by
    rw [CSP.mem_relation_iff, restrictSem, List.map_ofFn]
    exact he rel (fun j i ↦ (a j i).val) fun j ↦ by
      simpa only [CSP.mem_relation_iff, restrictSem, List.map_ofFn, Function.comp_def] using ha j
  let π : Equiv.Perm (Set.range e) :=
    Equiv.ofBijective f (isCore_restrictSem_of_min_range_endomorphism arity sem he rfl hmin f hf)
  let k : ℕ := orderOf π
  have hfix : ∀ y ∈ Set.range e, e^[k] y = y := fun y hy ↦ by
    have hsemi : (π^[k] ⟨y, hy⟩).val = e^[k] y :=
      Function.Semiconj.iterate_right (f := Subtype.val) (ga := π) (gb := e) (fun _ ↦ rfl) k ⟨y, hy⟩
    rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one, Equiv.Perm.one_apply] at hsemi
    exact hsemi.symm
  have hmem : ∀ x : D, e^[k] x ∈ Set.range e := fun x ↦
    ⟨e^[k.pred] x, by
      rw [← Function.iterate_succ_apply' e k.pred x, Nat.succ_pred_eq_of_pos (orderOf_pos π)]⟩
  have hr : CSP.HasPolymorphism arity sem (fun x : Fin 1 → D ↦ e^[k] (x 0)) :=
    fun r ↦ (he r).iterate k
  have hrange : Set.range e^[k] = Set.range e := by
    ext y
    exact ⟨by rintro ⟨x, rfl⟩; exact hmem x, fun hy ↦ ⟨y, hfix y hy⟩⟩
  exact ⟨e^[k], hr, fun x ↦ hfix _ (hmem x),
    isCore_restrictSem_of_min_range_endomorphism arity sem hr hrange hmin⟩

/-- Restricting a constraint language to the range of any unary polymorphism leaves its exact-arity
satisfiability problem unchanged. -/
theorem exactCSPSAT_restrictSem_eq_of_endomorphism {D : Type*} {Rel : Type}
    (arity : Rel → ℕ) (sem : Rel → List D → Bool) {r : D → D}
    (hr : CSP.HasPolymorphism arity sem (fun x : Fin 1 → D ↦ r (x 0))) :
    ExactCSPSAT (Set.range r) arity (restrictSem sem (Set.range r)) =
      ExactCSPSAT D arity sem := by
  ext F
  simp only [ExactCSPSAT.mem_iff]
  refine and_congr_right fun hwf ↦ ⟨?_, ?_⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨Subtype.val ∘ σ, ?_⟩
    simpa [CSP.eval, Constraint.eval, restrictSem, List.map_map] using hσ
  · rintro ⟨σ, hσ⟩
    refine ⟨fun v ↦ ⟨r (σ v), ⟨σ v, rfl⟩⟩, ?_⟩
    simpa [CSP.eval, Constraint.eval, restrictSem, List.map_map, Function.comp_def] using
      hr.eval F hwf (fun _ ↦ σ) (fun _ ↦ hσ)

/-- Transporting semantics along a domain equivalence `e : D₁ ≃ D₂` leaves `ExactCSPSAT`
unchanged. -/
@[simp]
theorem exactCSPSAT_transportSem {D₁ D₂ : Type*} {Rel : Type}
    (e : D₁ ≃ D₂) (arity : Rel → ℕ) (sem : Rel → List D₁ → Bool) :
    ExactCSPSAT D₂ arity (transportSem e sem) = ExactCSPSAT D₁ arity sem := by
  ext F
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨e.symm ∘ σ, ?_⟩
    simpa [CSP.eval, Constraint.eval, transportSem, List.map_map, Function.comp_def] using hσ
  · rintro ⟨σ, hσ⟩
    refine ⟨e ∘ σ, ?_⟩
    simpa [CSP.eval, Constraint.eval, transportSem, List.map_map, Function.comp_def] using hσ

/-- Pulling back a polymorphism across `transportSem e sem` by conjugating with `e`. -/
private theorem hasPolymorphism_of_transportSem {D₁ D₂ Rel J : Type*} (e : D₁ ≃ D₂)
    {arity : Rel → ℕ} {sem : Rel → List D₁ → Bool} {f : (J → D₂) → D₂}
    (hf : CSP.HasPolymorphism arity (transportSem e sem) f) :
    CSP.HasPolymorphism arity sem (fun x : J → D₁ ↦ e.symm (f (fun j ↦ e (x j)))) := by
  intro r a ha
  simpa [CSP.mem_relation_iff, transportSem, List.map_ofFn, Function.comp_def] using
    hf r (fun j i ↦ e (a j i)) fun j ↦ by
      simpa [CSP.mem_relation_iff, transportSem, List.map_ofFn, Function.comp_def] using ha j

/-- The core property `IsCore` is invariant under domain equivalence transport. -/
@[simp]
theorem isCore_transportSem_iff {D₁ D₂ Rel : Type*} (e : D₁ ≃ D₂)
    (arity : Rel → ℕ) (sem : Rel → List D₁ → Bool) :
    IsCore arity (transportSem e sem) ↔ IsCore arity sem := by
  have hinv : transportSem e.symm (transportSem e sem) = sem := by
    funext r l; simp [transportSem, Function.comp_def]
  constructor
  · intro h f hf
    have hf' : CSP.HasPolymorphism arity (transportSem e sem)
        (fun x : Fin 1 → D₂ ↦ e (f (e.symm (x 0)))) :=
      hasPolymorphism_of_transportSem e.symm (hinv.symm ▸ hf)
    simpa [Function.comp_def] using
      (e.symm.bijective.comp (h (fun y ↦ e (f (e.symm y))) hf')).comp e.bijective
  · intro h g hg
    simpa [Function.comp_def] using
      (e.bijective.comp (h (fun x ↦ e.symm (g (e x)))
        (hasPolymorphism_of_transportSem e hg))).comp e.symm.bijective

/-- Polymorphisms of the constant expansion of a transported language pull back via conjugation
along `e : D₁ ≃ D₂` to polymorphisms of the original constant expansion. -/
theorem hasPolymorphism_withConsts_of_transportSem {D₁ D₂ Rel J : Type*}
    [DecidableEq D₁] [DecidableEq D₂] (e : D₁ ≃ D₂)
    (arity : Rel → ℕ) (sem : Rel → List D₁ → Bool)
    {f : (J → D₂) → D₂}
    (hf : CSP.HasPolymorphism (arityWithConsts arity)
      (semWithConsts (transportSem e sem)) f) :
    CSP.HasPolymorphism (arityWithConsts arity) (semWithConsts sem)
      (fun x : J → D₁ ↦ e.symm (f (fun j ↦ e (x j)))) := by
  intro r a ha
  cases r with
  | inl rel =>
    exact hasPolymorphism_of_transportSem e (fun r' ↦ hf (Sum.inl r')) rel a ha
  | inr d =>
    have h := hf (Sum.inr (e d)) (fun j i ↦ e (a j i)) fun j ↦ by
      have hj := CSP.mem_relation_iff.mp (ha j)
      rw [CSP.mem_relation_iff]
      dsimp only [arityWithConsts] at a hj ⊢
      simpa only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, semWithConsts, decide_eq_true_eq,
        EmbeddingLike.apply_eq_iff_eq] using hj
    rw [CSP.mem_relation_iff] at h ⊢
    dsimp only [arityWithConsts] at a h ⊢
    simpa only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, semWithConsts, decide_eq_true_eq,
      e.symm_apply_eq] using h

end

end Cslib.Complexity.FinCSP
