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
public import Mathlib.Data.Set.Card

import Mathlib.Data.Finset.Max

/-!
# Congruences, Simplicity, and Cyclic Relations on Idempotent Algebras

Shared definitions and elementary shift lemmas used by both the simple absorption-free branch
(`CslibFrontier.Logics.Polymorphism.Cyclic.Affine`) and the main cyclic-term induction
(`CslibFrontier.Logics.Polymorphism.Cyclic`).

## Main definitions

* `Cslib.Logic.Polymorphism.IdemAlg.IsCong`: congruence relation on an idempotent algebra `A`,
  with induced `IsCong.setoid` and quotient algebra `IsCong.quotAlg`.
* `Cslib.Logic.Polymorphism.IdemAlg.IsSimple`: simplicity of an idempotent algebra `A`.
* `Cslib.Logic.Polymorphism.IdemAlg.rot`, `Cslib.Logic.Polymorphism.IdemAlg.rotTuple`,
  `Cslib.Logic.Polymorphism.IdemAlg.IsCyclicRel`: one-step cyclic shift and cyclic relations
  [Barto and Kozik][BartoKozik2012], Section 4.1 Definition 4.3 (p. 19).

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.IsCong.quotAlg_op_mk`,
  `Cslib.Logic.Polymorphism.IdemAlg.IsCong.quotAlg_eval_mk`,
  `Cslib.Logic.Polymorphism.IdemAlg.IsCong.quotAlg_lift_hom`,
  `Cslib.Logic.Polymorphism.IdemAlg.hasTaylorTerm_quotient`: canonical quotient homomorphism laws
  for basic operations, formal terms, and congruence-compatible homomorphisms, and descent of Taylor
  terms to congruence quotients.
* `Cslib.Logic.Polymorphism.IdemAlg.isSubalg_quotLeft`,
  `Cslib.Logic.Polymorphism.IdemAlg.isSubalg_quotPair`: subalgebra closure of binary relations
  projected from a subalgebra modulo a congruence on one or both coordinates.
* `Cslib.Logic.Polymorphism.IdemAlg.IsCong.eval_mem`,
  `Cslib.Logic.Polymorphism.IdemAlg.IsCong.restrict`,
  `Cslib.Logic.Polymorphism.IdemAlg.IsCong.isSubalg_class`,
  `Cslib.Logic.Polymorphism.IdemAlg.IsCong.inter`,
  `Cslib.Logic.Polymorphism.IdemAlg.isCong_syntactic`: term-evaluation preservation, restriction to
  a subalgebra, subalgebra closure of congruence classes, binary intersection, and syntactic
  congruence of a subset.
* `Cslib.Logic.Polymorphism.IdemAlg.exists_maxProperCong`: every finite nontrivial idempotent
  algebra admits a maximal proper congruence with a simple nontrivial quotient.
* `Cslib.Logic.Polymorphism.IdemAlg.rotTuple_iterate_apply`,
  `Cslib.Logic.Polymorphism.IdemAlg.IsCyclicRel.shift_mem`: iterated cyclic shift formula and
  closure of cyclic relations under arbitrary cyclic shifts.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
-/

public section

namespace Cslib.Logic.Polymorphism.IdemAlg

/-- Congruence predicate on an idempotent algebra `A`. -/
@[expose] def IsCong {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) (θ : SetRel α α) : Prop :=
  Equivalence (fun a b => (a, b) ∈ θ) ∧ (A.prod A).IsSubalg θ

/-- `Setoid` induced by a congruence `θ` on `A`. -/
@[expose] def IsCong.setoid {sig : AlgSig} {α : Type*} {A : IdemAlg sig α} {θ : SetRel α α}
    (hθ : A.IsCong θ) : Setoid α :=
  ⟨fun a b => (a, b) ∈ θ, hθ.1⟩

/-- Quotient idempotent algebra `A / θ` induced by a congruence `θ` on `A`. -/
@[expose] noncomputable def IsCong.quotAlg {sig : AlgSig} {α : Type*} {A : IdemAlg sig α}
    {θ : SetRel α α} (hθ : A.IsCong θ) : IdemAlg sig (Quotient hθ.setoid) where
  op f x := Quotient.mk hθ.setoid (A.op f (fun i => @Quotient.out α hθ.setoid (x i)))
  op_idem f q := by
    rw [A.op_idem]
    exact @Quotient.out_eq α hθ.setoid q

/-- The quotient map `Quotient.mk hθ.setoid : A → hθ.quotAlg` preserves every basic operation. -/
theorem IsCong.quotAlg_op_mk {sig : AlgSig} {α : Type*} {A : IdemAlg sig α} {θ : SetRel α α}
    (hθ : A.IsCong θ) {n : ℕ} (f : sig.toLanguage.Functions n) (x : Fin n → α) :
    hθ.quotAlg.op f (fun i => Quotient.mk hθ.setoid (x i)) = Quotient.mk hθ.setoid (A.op f x) :=
  Quotient.sound <| hθ.2.op_mem f
    (fun i => (@Quotient.out α hθ.setoid (Quotient.mk hθ.setoid (x i)), x i))
    fun i => @Quotient.exact α hθ.setoid _ _
      (@Quotient.out_eq α hθ.setoid (Quotient.mk hθ.setoid (x i)))

/-- Lifting a congruence-compatible algebra homomorphism yields a quotient-algebra homomorphism. -/
theorem IsCong.quotAlg_lift_hom {sig : AlgSig} {α β : Type*}
    {A : IdemAlg sig α} {B : IdemAlg sig β} {σ : SetRel α α} {τ : SetRel β β}
    (hσ : A.IsCong σ) (hτ : B.IsCong τ) (f : α → β)
    (hf : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → α),
      f (A.op g x) = B.op g (f ∘ x))
    (hcompat : ∀ a₁ a₂ : α, (a₁, a₂) ∈ σ → (f a₁, f a₂) ∈ τ)
    {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → Quotient hσ.setoid) :
    Quotient.lift (fun a => Quotient.mk hτ.setoid (f a))
        (fun _ _ h => Quotient.sound (hcompat _ _ h)) (hσ.quotAlg.op g x) =
      hτ.quotAlg.op g (Quotient.lift (fun a => Quotient.mk hτ.setoid (f a))
        (fun _ _ h => Quotient.sound (hcompat _ _ h)) ∘ x) := by
  choose u hu using fun i => Quotient.exists_rep (x i)
  rw [show x = fun i => Quotient.mk hσ.setoid (u i) from funext fun i => (hu i).symm,
    hσ.quotAlg_op_mk,
    show (Quotient.lift (fun a => Quotient.mk hτ.setoid (f a))
        (fun _ _ h => Quotient.sound (hcompat _ _ h)) ∘ fun i => Quotient.mk hσ.setoid (u i)) =
      fun i => Quotient.mk hτ.setoid (f (u i)) from rfl,
    hτ.quotAlg_op_mk]
  exact congrArg (Quotient.mk hτ.setoid) (hf g u)

/-- Projecting the left coordinate of a binary subalgebra `R` from a subalgebra `B` modulo a
congruence `τ` on `B` yields a binary subalgebra of `(B / τ) × C`. -/
theorem isSubalg_quotLeft {sig : AlgSig} {α β : Type*}
    {A : IdemAlg sig α} {C : IdemAlg sig β} {B : Set α} (hB : A.IsSubalg B)
    {τ : SetRel B B} (hτ : hB.subtypeAlg.IsCong τ)
    {R : SetRel α β} (hR : (A.prod C).IsSubalg R) :
    (hτ.quotAlg.prod C).IsSubalg
      {p : Quotient hτ.setoid × β |
        ∃ a : B, Quotient.mk hτ.setoid a = p.1 ∧ (a.val, p.2) ∈ R} := by
  intro _ g x hx
  choose a hqa haR using hx
  exact ⟨hB.subtypeAlg.op g a,
    (hτ.quotAlg_op_mk g a).symm.trans (congrArg (hτ.quotAlg.op g) (funext hqa)),
    hR.op_mem g (fun i => ((a i).val, (x i).2)) haR⟩

/-- Projecting both coordinates of a binary subalgebra `T` on `A` from `B × B` modulo a
congruence `τ` on `B` yields a binary subalgebra of `(B / τ) × (B / τ)`. -/
theorem isSubalg_quotPair {sig : AlgSig} {α : Type*}
    {A : IdemAlg sig α} {B : Set α} (hB : A.IsSubalg B)
    {τ : SetRel B B} (hτ : hB.subtypeAlg.IsCong τ)
    {T : SetRel α α} (hT : (A.prod A).IsSubalg T) :
    (hτ.quotAlg.prod hτ.quotAlg).IsSubalg
      {p : Quotient hτ.setoid × Quotient hτ.setoid |
        ∃ x₁ x₂ : B, Quotient.mk hτ.setoid x₁ = p.1 ∧ Quotient.mk hτ.setoid x₂ = p.2 ∧
          (x₁.val, x₂.val) ∈ T} := by
  intro _ g x hx
  choose x₁ x₂ hq₁ hq₂ hT₁₂ using hx
  exact ⟨hB.subtypeAlg.op g x₁, hB.subtypeAlg.op g x₂,
    (hτ.quotAlg_op_mk g x₁).symm.trans (congrArg (hτ.quotAlg.op g) (funext hq₁)),
    (hτ.quotAlg_op_mk g x₂).symm.trans (congrArg (hτ.quotAlg.op g) (funext hq₂)),
    hT.op_mem g (fun i => ((x₁ i).val, (x₂ i).val)) hT₁₂⟩

/-- The quotient map `Quotient.mk hθ.setoid : A → hθ.quotAlg` preserves evaluation of every
formal term. -/
theorem IsCong.quotAlg_eval_mk {sig : AlgSig} {α : Type*} {A : IdemAlg sig α} {θ : SetRel α α}
    (hθ : A.IsCong θ) {ι : Type*} (s : sig.toLanguage.Term ι) (x : ι → α) :
    hθ.quotAlg.eval s (fun i => Quotient.mk hθ.setoid (x i)) =
      Quotient.mk hθ.setoid (A.eval s x) := by
  induction s with
  | var _ => rfl
  | func f _ ih =>
    simp only [eval, FirstOrder.Language.Term.realize_func, funMap_toStructure, ih]
    exact hθ.quotAlg_op_mk f _

/-- A Taylor term descends to every quotient algebra `A / θ`. -/
theorem hasTaylorTerm_quotient {sig : AlgSig} {α : Type*} {A : IdemAlg sig α}
    (ht : A.HasTaylorTerm) {θ : SetRel α α} (hθ : A.IsCong θ) :
    hθ.quotAlg.HasTaylorTerm := by
  obtain ⟨k, t, hT⟩ := ht
  refine ⟨k, t, fun i => ?_⟩
  obtain ⟨u, v, huv, heq⟩ := hT i
  refine ⟨u, v, huv, fun q₁ q₂ => ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
  have hite : ∀ w : Fin k → Bool,
      (fun j => if w j then Quotient.mk hθ.setoid x else Quotient.mk hθ.setoid y) =
        fun j => Quotient.mk hθ.setoid (if w j then x else y) := fun w =>
    funext fun j => by cases w j <;> rfl
  rw [hite u, hite v, hθ.quotAlg_eval_mk t, hθ.quotAlg_eval_mk t, heq x y]

/-- The equality relation `SetRel.id` is a congruence on every idempotent algebra. -/
theorem isCong_id {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) : A.IsCong SetRel.id :=
  ⟨⟨fun _ => rfl, Eq.symm, Eq.trans⟩, fun _ f _ hx => congrArg (A.op f) (funext hx)⟩

/-- The universal relation `Set.univ` is a congruence on every idempotent algebra. -/
theorem isCong_univ {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) :
    A.IsCong (Set.univ : SetRel α α) :=
  ⟨⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩, isSubalg_univ _⟩

/-- A congruence `θ` on `A` preserves evaluation of every formal term. -/
theorem IsCong.eval_mem {sig : AlgSig} {α : Type*} {A : IdemAlg sig α} {θ : SetRel α α}
    (hθ : A.IsCong θ) {ι : Type*} (t : sig.toLanguage.Term ι) {x y : ι → α}
    (hxy : ∀ i, (x i, y i) ∈ θ) : (A.eval t x, A.eval t y) ∈ θ :=
  eval_prod A A t (fun i => (x i, y i)) ▸ hθ.2.eval_mem t (x := fun i => (x i, y i)) hxy

/-- Restricting a congruence `θ` of `A` to a subalgebra `S` yields a congruence on
`hS.subtypeAlg`. -/
theorem IsCong.restrict {sig : AlgSig} {α : Type*} {A : IdemAlg sig α} {θ : SetRel α α}
    (hθ : A.IsCong θ) {S : Set α} (hS : A.IsSubalg S) :
    hS.subtypeAlg.IsCong {p : S × S | (p.1.val, p.2.val) ∈ θ} :=
  ⟨⟨fun x => hθ.1.refl x.val, fun h => hθ.1.symm h, fun h1 h2 => hθ.1.trans h1 h2⟩,
    fun _ f x hx => hθ.2.op_mem f (fun i => ((x i).1.val, (x i).2.val)) hx⟩

/-- Every congruence class `{b | (a₀, b) ∈ θ}` of a congruence `θ` on an idempotent algebra `A`
is a subalgebra of `A`. -/
theorem IsCong.isSubalg_class {sig : AlgSig} {α : Type*} {A : IdemAlg sig α} {θ : SetRel α α}
    (hθ : A.IsCong θ) (a₀ : α) : A.IsSubalg {b : α | (a₀, b) ∈ θ} := fun _ f x hx => by
  simpa only [Set.mem_ofPred_eq, prod_op, Function.comp_def, A.op_idem] using
    hθ.2.op_mem f (fun i => (a₀, x i)) hx

/-- The intersection of two congruences on `A` is a congruence on `A`. -/
theorem IsCong.inter {sig : AlgSig} {α : Type*} {A : IdemAlg sig α} {θ₁ θ₂ : SetRel α α}
    (h₁ : A.IsCong θ₁) (h₂ : A.IsCong θ₂) : A.IsCong (θ₁ ∩ θ₂) :=
  ⟨⟨fun a => ⟨h₁.1.refl a, h₂.1.refl a⟩, fun h => ⟨h₁.1.symm h.1, h₂.1.symm h.2⟩,
    fun h k => ⟨h₁.1.trans h.1 k.1, h₂.1.trans h.2 k.2⟩⟩, h₁.2.inter h₂.2⟩

/-- The syntactic congruence of a subset `S` in an idempotent algebra `A`: pairs indistinguishable
for membership in `S` under all unary polynomial contexts `x ↦ t(x, r)` form a congruence of `A`. -/
theorem isCong_syntactic {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) (S : Set α) :
    A.IsCong {q : α × α | ∀ (n : ℕ) (t : sig.toLanguage.Term (Fin (n + 1))) (r : Fin n → α),
      A.eval t (Fin.cons q.1 r) ∈ S ↔ A.eval t (Fin.cons q.2 r) ∈ S} := by
  classical
  refine ⟨⟨fun _ _ _ _ => Iff.rfl, fun h n t r => (h n t r).symm,
    fun h1 h2 n t r => (h1 n t r).trans (h2 n t r)⟩, fun k f xs hxs => ?_⟩
  have hsingle (u : Fin k → α) (i : Fin k) {a b : α}
      (hab : ∀ (n : ℕ) (t : sig.toLanguage.Term (Fin (n + 1))) (r : Fin n → α),
        A.eval t (Fin.cons a r) ∈ S ↔ A.eval t (Fin.cons b r) ∈ S)
      (n : ℕ) (t : sig.toLanguage.Term (Fin (n + 1))) (r : Fin n → α) :
      A.eval t (Fin.cons (A.op f (Function.update u i a)) r) ∈ S ↔
        A.eval t (Fin.cons (A.op f (Function.update u i b)) r) ∈ S := by
    let t' : sig.toLanguage.Term (Fin (k + n + 1)) :=
      t.subst (Fin.cases (.func f fun j => if j = i then .var 0 else .var (Fin.castAdd n j).succ)
        fun l => .var (Fin.natAdd k l).succ)
    have hev (z : α) : A.eval t' (Fin.cons z (Fin.append u r)) =
        A.eval t (Fin.cons (A.op f (Function.update u i z)) r) := by
      simp only [t', eval, FirstOrder.Language.Term.realize_subst]
      refine congrArg (A.eval t) (funext (Fin.cases ?_ fun l => ?_))
      · simp only [Fin.cases_zero, Fin.cons_zero, FirstOrder.Language.Term.realize_func,
          funMap_toStructure]
        refine congrArg (A.op f) (funext fun j => ?_)
        rcases eq_or_ne j i with rfl | hj
        · simp only [↓reduceIte, FirstOrder.Language.Term.realize_var, Fin.cons_zero,
            Function.update_self]
        · simp only [hj, ↓reduceIte, FirstOrder.Language.Term.realize_var, Fin.cons_succ,
            Fin.append_left, Function.update_of_ne hj]
      · simp only [Fin.cases_succ, Fin.cons_succ, FirstOrder.Language.Term.realize_var,
          Fin.append_right]
    simpa only [hev] using hab (k + n) t' (Fin.append u r)
  have hfin (s : Finset (Fin k)) (n : ℕ) (t : sig.toLanguage.Term (Fin (n + 1))) (r : Fin n → α) :
      A.eval t (Fin.cons (A.op f (Prod.fst ∘ xs)) r) ∈ S ↔
        A.eval t (Fin.cons (A.op f fun j => if j ∈ s then (xs j).2 else (xs j).1) r) ∈ S := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty, ↓reduceIte, Function.comp_def]
    | @insert i s hi ih =>
      refine ih.trans ?_
      let u : Fin k → α := fun j => if j ∈ s then (xs j).2 else (xs j).1
      have h1 : Function.update u i (xs i).1 = u :=
        Function.update_eq_self_iff.mpr (by simp only [u, hi, ↓reduceIte])
      have h2 : Function.update u i (xs i).2 = fun j =>
          if j ∈ insert i s then (xs j).2 else (xs j).1 := funext fun j => by
        rcases eq_or_ne j i with rfl | hj
        · simp only [Function.update_self, Finset.mem_insert_self, ↓reduceIte]
        · simp only [Function.update_of_ne hj, u, Finset.mem_insert, hj, false_or]
      simpa only [h1, h2] using hsingle u i (hxs i) n t r
  simpa only [Set.mem_ofPred_eq, prod_op, Finset.mem_univ, ↓reduceIte, Function.comp_def] using
    hfin Finset.univ

/-- When a congruence equals `SetRel.id`, `Quotient.mk` induces a bijection to the quotient. -/
noncomputable def IsCong.equivOfEqId {sig : AlgSig} {α : Type*} {A : IdemAlg sig α}
    {θ : SetRel α α} (hθ : A.IsCong θ) (hid : θ = SetRel.id) : α ≃ Quotient hθ.setoid :=
  Equiv.ofBijective (Quotient.mk hθ.setoid)
    ⟨fun _ _ h => SetRel.mem_id.mp (hid ▸ Quotient.exact h), Quotient.mk_surjective⟩

/-- Applying `IsCong.equivOfEqId` returns `Quotient.mk hθ.setoid a`. -/
@[simp]
theorem IsCong.equivOfEqId_apply {sig : AlgSig} {α : Type*} {A : IdemAlg sig α}
    {θ : SetRel α α} (hθ : A.IsCong θ) (hid : θ = SetRel.id) (a : α) :
    hθ.equivOfEqId hid a = Quotient.mk hθ.setoid a := by
  rfl

/-- The equivalence `IsCong.equivOfEqId` preserves every basic operation. -/
theorem IsCong.equivOfEqId_op {sig : AlgSig} {α : Type*} {A : IdemAlg sig α}
    {θ : SetRel α α} (hθ : A.IsCong θ) (hid : θ = SetRel.id)
    {n : ℕ} (f : sig.toLanguage.Functions n) (x : Fin n → α) :
    hθ.equivOfEqId hid (A.op f x) = hθ.quotAlg.op f (hθ.equivOfEqId hid ∘ x) := by
  exact (hθ.quotAlg_op_mk f x).symm

/-- The inverse of `IsCong.equivOfEqId` preserves every basic operation. -/
theorem IsCong.equivOfEqId_symm_op {sig : AlgSig} {α : Type*} {A : IdemAlg sig α}
    {θ : SetRel α α} (hθ : A.IsCong θ) (hid : θ = SetRel.id)
    {n : ℕ} (f : sig.toLanguage.Functions n) (x : Fin n → Quotient hθ.setoid) :
    (hθ.equivOfEqId hid).symm (hθ.quotAlg.op f x) = A.op f ((hθ.equivOfEqId hid).symm ∘ x) :=
  equiv_symm_hom (hθ.equivOfEqId hid) (hθ.equivOfEqId_op hid) f x

/-- `A` is simple if its only congruences are equality (`SetRel.id`) and `Set.univ`. -/
@[expose] def IsSimple {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) : Prop :=
  ∀ θ : SetRel α α, A.IsCong θ → θ = SetRel.id ∨ θ = Set.univ

/-- Every finite nontrivial (`2 ≤ Nat.card α`) idempotent algebra admits a maximal proper
congruence `σ ≠ Set.univ`, whose quotient `hσ.quotAlg` is simple and nontrivial. -/
theorem exists_maxProperCong {sig : AlgSig} {α : Type*} [Finite α]
    (A : IdemAlg sig α) (hcard : 2 ≤ Nat.card α) :
    ∃ (σ : SetRel α α) (hσ : A.IsCong σ),
      σ ≠ Set.univ ∧ hσ.quotAlg.IsSimple ∧ 2 ≤ Nat.card (Quotient hσ.setoid) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : Nontrivial α :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [← Nat.card_eq_fintype_card]; omega)
  let props : Finset (Finset (α × α)) :=
    Finset.univ.filter fun s => A.IsCong (s : Set (α × α)) ∧ (s : Set (α × α)) ≠ Set.univ
  have hid_mem : (SetRel.id : Set (α × α)).toFinset ∈ props := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [Set.coe_toFinset]
      exact isCong_id A
    · rw [Set.coe_toFinset]
      obtain ⟨a, b, hab⟩ := exists_pair_ne α
      exact fun hU => hab (show (a, b) ∈ (SetRel.id : Set (α × α)) from hU.symm ▸ trivial)
  obtain ⟨s, hs_mem, hs_max⟩ := Finset.exists_max_image props Finset.card ⟨_, hid_mem⟩
  obtain ⟨hσ, hσne⟩ := (Finset.mem_filter.mp hs_mem).2
  refine ⟨(s : Set (α × α)), hσ, hσne, fun η hη => ?_, ?_⟩
  · let τ : SetRel α α := {p | (Quotient.mk hσ.setoid p.1, Quotient.mk hσ.setoid p.2) ∈ η}
    have hτ : A.IsCong τ :=
      ⟨⟨fun _ => hη.1.refl _, fun h => hη.1.symm h, fun h1 h2 => hη.1.trans h1 h2⟩,
        fun _ f x hx => by
          simpa only [τ, Set.mem_ofPred_eq, prod_op, Function.comp_def, hσ.quotAlg_op_mk] using
            hη.2.op_mem f
              (fun i => (Quotient.mk hσ.setoid (x i).1, Quotient.mk hσ.setoid (x i).2)) hx⟩
    by_cases hτU : τ = Set.univ
    · right
      refine Set.eq_univ_of_forall fun ⟨u, v⟩ => ?_
      obtain ⟨a, rfl⟩ := Quotient.exists_rep u
      obtain ⟨b, rfl⟩ := Quotient.exists_rep v
      exact show (a, b) ∈ τ from hτU.symm ▸ trivial
    · left
      have hτ_mem : τ.toFinset ∈ props := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩ <;> rwa [Set.coe_toFinset]
      have hsub : s ⊆ τ.toFinset := fun ⟨a, b⟩ hab =>
        Set.mem_toFinset.mpr (show (Quotient.mk hσ.setoid a, Quotient.mk hσ.setoid b) ∈ η from
          (Quotient.sound hab : Quotient.mk hσ.setoid a = _) ▸ hη.1.refl _)
      have heq_fin : s = τ.toFinset := Finset.eq_of_subset_of_card_le hsub (hs_max _ hτ_mem)
      ext ⟨u, v⟩
      obtain ⟨a, rfl⟩ := Quotient.exists_rep u
      obtain ⟨b, rfl⟩ := Quotient.exists_rep v
      exact ⟨fun huv => Quotient.sound (show (a, b) ∈ (s : Set (α × α)) by
          rw [heq_fin, Set.coe_toFinset]; exact huv),
        fun huv => (huv : Quotient.mk hσ.setoid a = _) ▸ hη.1.refl _⟩
  · obtain ⟨⟨a, b⟩, hab⟩ : ∃ p : α × α, p ∉ (s : Set (α × α)) := by
      by_contra hall; push Not at hall; exact hσne (Set.eq_univ_of_forall hall)
    have : Fintype (Quotient hσ.setoid) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff_nontrivial.mpr
      ⟨⟨Quotient.mk hσ.setoid a, Quotient.mk hσ.setoid b, fun h => hab (Quotient.exact h)⟩⟩

/-- One-step cyclic successor on `Fin k`. -/
@[expose] def rot {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- One-step cyclic left shift of a `k`-tuple. -/
@[expose] def rotTuple {α : Type*} {k : ℕ} (x : Fin k → α) : Fin k → α :=
  fun i => x (rot i)

/-- A `k`-ary relation `R ⊆ Fin k → α` is cyclic if it is closed under `rotTuple`
[Barto and Kozik][BartoKozik2012], Section 4.1 Definition 4.3 (p. 19). -/
@[expose] def IsCyclicRel {α : Type*} {k : ℕ} (R : Set (Fin k → α)) : Prop :=
  ∀ x ∈ R, rotTuple x ∈ R

/-- Coordinate formula for the `m`-fold iterate of `rotTuple`. -/
theorem rotTuple_iterate_apply {α : Type*} {p : ℕ} (m : ℕ)
    (x : Fin p → α) (i : Fin p) :
    (rotTuple^[m] x) i = x ⟨(i.val + m) % p, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by
  induction m generalizing i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
  | succ m ih =>
    rw [Function.iterate_succ_apply', rotTuple, ih]
    refine congrArg x (Fin.ext ?_)
    simp only [rot, Nat.mod_add_mod, Nat.add_right_comm, Nat.add_assoc]

/-- A cyclic `p`-ary relation is closed under arbitrary cyclic shifts `i ↦ x ((i + k) % p)`. -/
theorem IsCyclicRel.shift_mem {α : Type*} {p : ℕ} {R : Set (Fin p → α)}
    (hcyc : IsCyclicRel R) (k : ℕ) {x : Fin p → α} (hx : x ∈ R) :
    (fun i : Fin p => x ⟨(i.val + k) % p, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) ∈ R := by
  suffices rotTuple^[k] x ∈ R by
    rwa [show (fun i : Fin p => x ⟨(i.val + k) % p, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) =
        rotTuple^[k] x from funext fun i => (rotTuple_iterate_apply k x i).symm]
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact hcyc _ ih

end Cslib.Logic.Polymorphism.IdemAlg
