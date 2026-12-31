/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.Bridge
public import CslibFrontier.Logics.Polymorphism.Critical
public import CslibFrontier.Logics.Polymorphism.Cyclic.Affine
public import CslibFrontier.Logics.Polymorphism.Cyclic.Basic
public import CslibFrontier.Logics.Polymorphism.FourTypes.Basic
public import CslibFrontier.Logics.Polymorphism.IdemAlg
public import Mathlib.Algebra.BigOperators.Fin

import CslibFrontier.Logics.Polymorphism.FourTypes.Simple
import Mathlib.Algebra.Group.PUnit
import Mathlib.Tactic.FinCases

/-!
# Congruence Centralizers, Abelian Congruences, and Monolith Bridges

This module develops term-condition centralizers, abelian-congruence affine-group structure,
monolith-preserving congruence bridges, and the critical rectangularity dichotomy for idempotent
algebras `IdemAlg` over a positive-arity signature `AlgSig` and over the single-operation weak
near-unanimity signature `wnuSig m`:

1. **Term condition and centralizer congruence** (`TermCondition`, `centralizerCong`,
   `IsAbelianOver`, `isCong_centralizerCong_spec`): for a congruence `σ` and a reflexive relation
   `δ` of an arbitrary idempotent algebra `A`, `centralizerCong A σ δ` is the largest congruence
   `γ` satisfying `TermCondition A γ δ σ` and always contains `σ`.
2. **Abelian and central congruences in special-WNU algebras**
   (`exists_affineGroup_of_isAbelianOver`, `exists_map_sum_of_termCondition_univ`): whenever a
   congruence `δ` is abelian over a congruence `σ` in a special-WNU algebra
   `A : IdemAlg (wnuSig m) α`, every `δ`-class `B = {b | (a₀, b) ∈ δ}` is a subalgebra whose
   `σ`-quotient carries an `AffineGroup` in which `wnuOp m` acts as the coordinatewise sum
   `∑ i : Fin m, x i` (via the Mal'cev specialization `w(x, z, y, …, y)` and
   `op_eq_sum_of_affineGroup_isSpecialWNUTerm`). Globally, when `A` is finite and
   `TermCondition A Set.univ δ σ` holds, `δ` admits a `wnuOp m`-to-sum map into a finite
   `AddCommGroup` vanishing precisely on `σ` and invariant modulo `σ` in both coordinates.
3. **Monolith bridges** (`IsMonolithBridge`, `IsMonolithBridge.symm`,
   `isMonolithBridge_criticalBridge`, `IsMonolithBridge.comp_of_isAbelianOver`,
   `isAbelianOver_iff_of_isMonolithBridge`): an `IsMonolithBridge` refines `IsCongBridge` with
   diagonal projection (`diag_proj`) and a witness pair in `(σ₁star \ σ₁) × (σ₂star \ σ₂)`
   (`monolith_pair`). Relational composition preserves `IsMonolithBridge` across an abelian unique
   congruence cover in a special-WNU algebra, and any monolith bridge between unique congruence
   covers in special-WNU algebras transports `IsAbelianOver` in both directions.
4. **Critical rectangularity dichotomy**
   (`isCriticalRel_isRectangularAt_binary_or_abelianMonolith`): every critical relation `R`
   rectangular at every coordinate (`∀ i, IsRectangularAt R i`) over finite special-WNU algebras is
   either empty-indexed (`IsEmpty ι`), the exact graph of a `wnuSig m` quotient isomorphism on two
   distinct coordinates covering `ι`, or has an abelian unique congruence cover above `conAt R i`
   at every coordinate `i : ι`.

## Boundary behavior

* **Empty index (`IsEmpty ι`):** `isCriticalRel_isRectangularAt_binary_or_abelianMonolith` returns
  the `IsEmpty ι` branch directly (even when `m = 1`).
* **Singleton index (nonempty `Subsingleton ι`):** `IsSubdirectPi R` forces `R = Set.univ`, so no
  critical relation exists (contradicting `R ≠ Set.univ`).
* **Empty carrier:** `exists_map_sum_of_termCondition_univ` applies to empty carriers `α` via the
  trivial group `PUnit.{u + 1}`.
* **Arity `m = 1`:** `IsSpecialWNUTerm (wnuTerm 1)` is uninhabited (since `IsWNUTerm` requires
  `2 ≤ m`), so `exists_affineGroup_of_isAbelianOver`, `exists_map_sum_of_termCondition_univ`,
  `IsMonolithBridge.comp_of_isAbelianOver`, and `isAbelianOver_iff_of_isMonolithBridge` hold
  vacuously at `m = 1`, while `isCriticalRel_isRectangularAt_binary_or_abelianMonolith` admits only
  `IsEmpty ι`.
* **Diagonal projection and monolith pair:** a bare `IsCongBridge` need not preserve abelianness
  of unique monolith covers when the bridge bypasses the monolith; `IsMonolithBridge` records both
  `diag_proj` and `monolith_pair` explicitly.

## Provenance

This is an independent formulation motivated by congruence centralizers, abelian monoliths, and
monolith-bridge composition in finite-domain CSP dichotomy proofs. Background universal-algebraic
and polymorphism notions follow [Barto and Kozik][BartoKozik2012],
[Barto, Krokhin, and Willard][BartoKrokhinWillard2017], and
[Burris and Sankappanavar][BurrisSankappanavar1981].

## Main definitions

* `Cslib.Logic.Polymorphism.IdemAlg.TermCondition`: the `C(γ, δ; σ)` centralizer term condition on
  an idempotent algebra `A`.
* `Cslib.Logic.Polymorphism.IdemAlg.centralizerCong`: the centralizer relation `C(σ, δ)` of pairs
  interchangeable in the first slot of every term whose remaining inputs are `δ`-related modulo `σ`.
* `Cslib.Logic.Polymorphism.IdemAlg.IsAbelianOver`: abelianness `TermCondition A δ δ σ` of `δ` over
  `σ`.
* `Cslib.Logic.Polymorphism.IdemAlg.IsMonolithBridge`: congruence bridge extended with diagonal
  projection and a non-congruent monolith witness pair.

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.isCong_centralizerCong_spec`: `centralizerCong A σ δ` is a
  congruence containing `σ` and is the largest congruence `γ` satisfying `TermCondition A γ δ σ`.
* `Cslib.Logic.Polymorphism.IdemAlg.IsMonolithBridge.mem_centralizerCong_iff`: two diagonal entries
  of a monolith bridge between unique congruence covers in special-WNU algebras agree modulo the
  centralizer on one side iff they do on the other.
* `Cslib.Logic.Polymorphism.IdemAlg.exists_affineGroup_of_isAbelianOver`: for congruences `σ` and
  `δ` of a special-WNU algebra `A` with `IsAbelianOver A δ σ`, every `δ`-class has an affine
  `σ`-quotient whose `wnuOp m` is coordinatewise addition.
* `Cslib.Logic.Polymorphism.IdemAlg.exists_map_sum_of_termCondition_univ`: for congruences `σ` and
  `δ` of a finite special-WNU algebra `A` with `TermCondition A Set.univ δ σ`, `δ` admits a
  `wnuOp m`-to-sum map into a finite `AddCommGroup` vanishing precisely on `σ` and invariant modulo
  `σ` in both coordinates.
* `Cslib.Logic.Polymorphism.IdemAlg.IsMonolithBridge.comp_of_isAbelianOver`: relational composition
  preserves `IsMonolithBridge` across an abelian unique congruence cover in a special-WNU algebra.
* `Cslib.Logic.Polymorphism.IdemAlg.isAbelianOver_iff_of_isMonolithBridge`: an `IsMonolithBridge`
  between unique congruence covers in special-WNU algebras preserves and reflects `IsAbelianOver`.
* `Cslib.Logic.Polymorphism.IdemAlg.isCriticalRel_isRectangularAt_binary_or_abelianMonolith`:
  every critical relation rectangular at every coordinate over finite special-WNU algebras is
  empty-indexed, a binary quotient-isomorphism graph, or has an abelian unique cover above every
  `conAt R i`.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
* [S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*][BurrisSankappanavar1981]
-/

namespace Cslib.Logic.Polymorphism.IdemAlg

universe u v w

public section

/-! ### Core definitions -/

/-- The term condition `C(γ, δ; σ)` in `A`: whenever `(a, b) ∈ γ` and `(x i, y i) ∈ δ` for all `i`,
evaluating a term `t` yields `(t(a, x), t(a, y)) ∈ σ → (t(b, x), t(b, y)) ∈ σ`. -/
@[expose] def TermCondition {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α)
    (γ δ σ : SetRel α α) : Prop :=
  ∀ (n : ℕ) (t : sig.toLanguage.Term (Fin (n + 1)))
    (a b : α) (x y : Fin n → α),
    (a, b) ∈ γ →
    (∀ i : Fin n, (x i, y i) ∈ δ) →
    (A.eval t (Fin.cons a x), A.eval t (Fin.cons a y)) ∈ σ →
    (A.eval t (Fin.cons b x), A.eval t (Fin.cons b y)) ∈ σ

/-- The centralizer relation of `δ` modulo `σ` in `A`: pairs `(p.1, p.2)` that yield `σ`-equivalent
pairs on the same `δ`-related parameter vectors `(x, y)` for every formal term `t`. -/
@[expose] def centralizerCong {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α)
    (σ δ : SetRel α α) : SetRel α α :=
  {p | ∀ (n : ℕ) (t : sig.toLanguage.Term (Fin (n + 1))) (x y : Fin n → α),
    (∀ i : Fin n, (x i, y i) ∈ δ) →
    ((A.eval t (Fin.cons p.1 x), A.eval t (Fin.cons p.1 y)) ∈ σ ↔
     (A.eval t (Fin.cons p.2 x), A.eval t (Fin.cons p.2 y)) ∈ σ)}

/-- `δ` is abelian over `σ` in `A` if `TermCondition A δ δ σ` holds. -/
@[expose] def IsAbelianOver {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α)
    (δ σ : SetRel α α) : Prop :=
  TermCondition A δ δ σ

/-- A monolith-preserving congruence bridge from `(A, σ₁, σ₁star)` to `(B, σ₂, σ₂star)`: a
congruence bridge closed under projecting any entry onto its first-coordinate diagonal pair and
containing a witness pair in `(σ₁star \ σ₁) × (σ₂star \ σ₂)`. -/
structure IsMonolithBridge {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    (A : IdemAlg sig α) (B : IdemAlg sig β)
    (σ₁ σ₁star : SetRel α α) (σ₂ σ₂star : SetRel β β)
    (δ : SetRel (α × α) (β × β)) : Prop extends IsCongBridge A B σ₁ σ₂ δ where
  diag_proj : ∀ a₁ a₂ b₁ b₂, ((a₁, a₂), (b₁, b₂)) ∈ δ → ((a₁, a₁), (b₁, b₁)) ∈ δ
  monolith_pair : ∃ a₁ a₂ b₁ b₂, ((a₁, a₂), (b₁, b₂)) ∈ δ ∧
    (a₁, a₂) ∈ σ₁star ∧ (a₁, a₂) ∉ σ₁ ∧ (b₁, b₂) ∈ σ₂star ∧ (b₁, b₂) ∉ σ₂

/-! ### Basic monolith-bridge combinators -/

/-- Reversing a monolith bridge via `SetRel.inv` yields a monolith bridge in the opposite
direction. -/
theorem IsMonolithBridge.symm {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    {A : IdemAlg sig α} {B : IdemAlg sig β}
    {σ₁ σ₁star : SetRel α α} {σ₂ σ₂star : SetRel β β}
    {δ : SetRel (α × α) (β × β)}
    (hδ : IsMonolithBridge A B σ₁ σ₁star σ₂ σ₂star δ) :
    IsMonolithBridge B A σ₂ σ₂star σ₁ σ₁star δ.inv where
  isSubalg := isSubalg_inv hδ.isSubalg
  saturated _ _ _ _ _ _ _ _ h hb₁ hb₂ ha₁ ha₂ :=
    hδ.saturated _ _ _ _ _ _ _ _ h ha₁ ha₂ hb₁ hb₂
  mem_iff _ _ _ _ h := (hδ.mem_iff _ _ _ _ h).symm
  diag_left := hδ.diag_right
  diag_right := hδ.diag_left
  swap _ _ _ _ h := hδ.swap _ _ _ _ h
  nontrivial :=
    let ⟨a₁, a₂, b₁, b₂, hmem, _, _, _, hb⟩ := hδ.monolith_pair
    ⟨b₁, b₂, a₁, a₂, hmem, hb⟩
  diag_proj _ _ _ _ h := hδ.diag_proj _ _ _ _ h
  monolith_pair :=
    let ⟨a₁, a₂, b₁, b₂, hmem, ha₁, ha₂, hb₁, hb₂⟩ := hδ.monolith_pair
    ⟨b₁, b₂, a₁, a₂, hmem, hb₁, hb₂, ha₁, ha₂⟩

/-- For a critical relation `R` rectangular at distinct coordinates `i ≠ j` and any strict
congruence extensions `conAt R i ⊂ σ₁star` and `conAt R j ⊂ σ₂star`, `criticalBridge R i j` is a
monolith bridge. -/
theorem isMonolithBridge_criticalBridge {sig : AlgSig.{w}}
    {ι : Type u} [DecidableEq ι] {α : ι → Type v}
    (A : ∀ i, IdemAlg sig (α i)) {R : Set (∀ i, α i)}
    (hR : IsCriticalRel A R) {i j : ι} (hij : i ≠ j)
    (hi : IsRectangularAt R i) (hj : IsRectangularAt R j)
    {σ₁star : SetRel (α i) (α i)} {σ₂star : SetRel (α j) (α j)}
    (h1c : (A i).IsCong σ₁star) (h1s : conAt R i ⊂ σ₁star)
    (h2c : (A j).IsCong σ₂star) (h2s : conAt R j ⊂ σ₂star) :
    IsMonolithBridge (A i) (A j) (conAt R i) σ₁star (conAt R j) σ₂star (criticalBridge R i j) :=
  { toIsCongBridge := isCongBridge_criticalBridge A hR hij hi hj
    diag_proj := fun _ _ _ _ ⟨t, ht₁, _⟩ => ⟨t, ht₁, ht₁⟩
    monolith_pair := exists_monolith_pair_criticalBridge A hR hij h1c h1s h2c h2s }

end

/-! ### Internal term-condition and relational-closure helpers -/

/-- Monotonicity of `TermCondition`: contravariant in its first two relation arguments at a fixed
modulus `σ`. -/
private theorem termCondition_mono {sig : AlgSig.{w}} {α : Type u} {A : IdemAlg sig α}
    {γ₁ γ₂ δ₁ δ₂ σ : SetRel α α}
    (htc : TermCondition A γ₂ δ₂ σ) (hγ : γ₁ ⊆ γ₂) (hδ : δ₁ ⊆ δ₂) :
    TermCondition A γ₁ δ₁ σ :=
  fun n t a b x y hab hxy => htc n t a b x y (hγ hab) fun i => hδ (hxy i)

/-- Multivariable form of `TermCondition`: when `δ` is reflexive, an entire `Fin r`-tuple of
`γ`-related inputs may be substituted simultaneously in a `Fin r ⊕ Fin n` term (by induction on `r`,
moving untouched slots into the `δ`-parameter block via reflexivity). -/
private theorem termCondition_eval_sum {sig : AlgSig.{w}} {α : Type u} {A : IdemAlg sig α}
    {γ δ σ : SetRel α α} (htc : TermCondition A γ δ σ) (hδ_refl : ∀ x : α, (x, x) ∈ δ)
    {r n : ℕ} (t : sig.toLanguage.Term (Fin r ⊕ Fin n))
    (a b : Fin r → α) (x y : Fin n → α)
    (hab : ∀ i : Fin r, (a i, b i) ∈ γ) (hxy : ∀ j : Fin n, (x j, y j) ∈ δ)
    (h : (A.eval t (Sum.elim a x), A.eval t (Sum.elim a y)) ∈ σ) :
    (A.eval t (Sum.elim b x), A.eval t (Sum.elim b y)) ∈ σ := by
  induction r generalizing n with
  | zero =>
    have hab_eq : a = b := funext fun i => i.elim0
    rwa [← hab_eq]
  | succ r ih =>
    let f : Fin (r + 1) ⊕ Fin n → Fin (r + n + 1) :=
      Sum.elim (Fin.cases 0 fun i => (finSumFinEquiv (Sum.inl i)).succ)
        fun j => (finSumFinEquiv (Sum.inr j)).succ
    let x' : Fin (r + n) → α := Sum.elim (Fin.tail a) x ∘ finSumFinEquiv.symm
    let y' : Fin (r + n) → α := Sum.elim (Fin.tail a) y ∘ finSumFinEquiv.symm
    have hcomp : ∀ (c : α) (z : Fin n → α),
        Fin.cons c (Sum.elim (Fin.tail a) z ∘ finSumFinEquiv.symm) ∘ f =
          Sum.elim (Fin.cons c (Fin.tail a)) z := by
      intro c z
      funext v
      cases v with
      | inl i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          simp only [Function.comp_apply, Sum.elim_inl, Fin.cases_succ, Fin.cons_succ, f,
            Equiv.symm_apply_apply]
      | inr j =>
        simp only [Function.comp_apply, Sum.elim_inr, Fin.cons_succ, f, Equiv.symm_apply_apply]
    have hxy' : ∀ k : Fin (r + n), (x' k, y' k) ∈ δ := by
      intro k
      dsimp only [x', y', Function.comp_apply]
      cases finSumFinEquiv.symm k with
      | inl i => exact hδ_refl (Fin.tail a i)
      | inr j => exact hxy j
    have hstep := htc (r + n) (t.relabel f) (a 0) (b 0) x' y' (hab 0) hxy' (by
      simp only [eval, FirstOrder.Language.Term.realize_relabel, x', y', hcomp, Fin.cons_self_tail]
      exact h)
    simp only [eval, FirstOrder.Language.Term.realize_relabel, x', y', hcomp] at hstep
    let g : Fin (r + 1) ⊕ Fin n → Fin r ⊕ Fin (n + 1) :=
      Sum.elim (Fin.cases (Sum.inr 0) Sum.inl) fun j => Sum.inr j.succ
    have hcomp' : ∀ (u : Fin r → α) (z : Fin n → α),
        Sum.elim u (Fin.cons (b 0) z) ∘ g = Sum.elim (Fin.cons (b 0) u) z := by
      intro u z
      funext v
      cases v with
      | inl i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => rfl
      | inr j => rfl
    have hfin := ih (t.relabel g) (Fin.tail a) (Fin.tail b)
      (Fin.cons (b 0) x) (Fin.cons (b 0) y)
      (fun i => hab i.succ)
      (fun j => Fin.cases (hδ_refl (b 0)) hxy j) (by
        simp only [eval, FirstOrder.Language.Term.realize_relabel, hcomp']
        exact hstep)
    simp only [eval, FirstOrder.Language.Term.realize_relabel, hcomp', Fin.cons_self_tail] at hfin
    exact hfin

/-- `TermCondition` is preserved under passing to `linkedRel` in the first relation slot when the
relation is symmetric. -/
private theorem termCondition_left_linkedRel {sig : AlgSig.{w}} {α : Type u} {A : IdemAlg sig α}
    {γ δ σ : SetRel α α} (hγ_symm : ∀ {x y : α}, (x, y) ∈ γ → (y, x) ∈ γ)
    (htc : TermCondition A γ δ σ) :
    TermCondition A (linkedRel γ) δ σ := by
  rintro n t a b x y ⟨k, hab⟩ hxy h
  induction k generalizing b with
  | zero => exact SetRel.mem_id.mp hab ▸ h
  | succ k ih =>
    obtain ⟨c, hac, d, hcd, hbd⟩ := hab
    exact htc n t d b x y (hγ_symm hbd) hxy (htc n t c d x y hcd hxy (ih c hac))

/-! ### Internal special-WNU Mal'cev and affine-group helpers -/

/-- Formal ternary Mal'cev specialization `w(x, z, y, …, y)` of `wnuOp m` (for `2 ≤ m`). -/
private def wnuMaltsevTerm {m : ℕ} [NeZero m] : (wnuSig m).toLanguage.Term (Fin 3) :=
  .func (wnuOp m) fun i => if i.val = 0 then .var 0 else if i.val = 1 then .var 2 else .var 1

/-- Product-algebra operation applied to a single-coordinate update. -/
private theorem prod_op_update {sig : AlgSig.{w}} {α β : Type*}
    (A : IdemAlg sig α) (B : IdemAlg sig β) {n : ℕ} (o : sig.toLanguage.Functions n)
    (f : Fin n → α × β) (k : Fin n) (p : α × β) :
    (A.prod B).op o (Function.update f k p) =
      (A.op o (Function.update (fun i => (f i).1) k p.1),
       B.op o (Function.update (fun i => (f i).2) k p.2)) :=
  Prod.ext (congrArg (A.op o) (Function.comp_update Prod.fst f k p))
    (congrArg (B.op o) (Function.comp_update Prod.snd f k p))

/-- In a special-WNU algebra, `TermCondition A γ δ σ` for an equivalence `σ`, a reflexive
compatible relation `δ`, and a relation `γ` containing the converse of `δ` forces every
single-dissenter output `w(c, …, b, …, c)` for `(b, c) ∈ δ` to lie in the `σ`-class of `b`
(proving `σ`-injectivity of the single-dissenter map on `δ`-pairs via `termCondition_eval_sum` and
applying special-WNU idempotency). -/
private theorem wnu_dissenter_rel_of_termCondition {m : ℕ} [NeZero m] {α : Type u}
    {A : IdemAlg (wnuSig m) α} (hw : A.IsSpecialWNUTerm (wnuTerm m))
    {σ γ δ : SetRel α α} (hσ : Equivalence fun x y => (x, y) ∈ σ)
    (hδ_refl : ∀ x : α, (x, x) ∈ δ) (hδ_subalg : (A.prod A).IsSubalg δ)
    (hδ_inv : ∀ {x y : α}, (x, y) ∈ δ → (y, x) ∈ γ)
    (htc : TermCondition A γ δ σ) {b c : α} (hbc : (b, c) ∈ δ) (i : Fin m) :
    (A.op (wnuOp m) (Function.update (fun _ => c) i b), b) ∈ σ := by
  set d : α := A.op (wnuOp m) (Function.update (fun _ => c) i b)
  have hwnu (j : Fin m) : A.op (wnuOp m) (Function.update (fun _ => c) j b) = d := by
    simpa only [eval_wnuTerm] using hw.1.2 c b j i
  have hspec (j : Fin m) : A.op (wnuOp m) (Function.update (fun _ => c) j d) = d := by
    rw [← hwnu j]
    simpa only [eval_wnuTerm] using hw.2 c b j
  have hupd (p q : α × α) (hp : p ∈ δ) (hq : q ∈ δ) :
      (A.op (wnuOp m) (Function.update (fun _ => p.1) i q.1),
       A.op (wnuOp m) (Function.update (fun _ => p.2) i q.2)) ∈ δ := by
    have h := hδ_subalg.op_mem (wnuOp m) (Function.update (fun _ => p) i q) fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simpa only [Function.update_self] using hq
      · simpa only [Function.update_of_ne hj] using hp
    rwa [prod_op_update] at h
  have hbd : (b, d) ∈ δ := by
    simpa only [Function.update_eq_self, A.op_idem] using hupd (b, c) (b, b) hbc (hδ_refl b)
  have hdc : (d, c) ∈ δ := by
    simpa only [Function.update_eq_self, A.op_idem] using hupd (c, c) (b, c) (hδ_refl c) hbc
  have hcb_γ : (c, b) ∈ γ := hδ_inv hbc
  have hcd_γ : (c, d) ∈ γ := hδ_inv hdc
  let v : ℕ → Fin m → α := fun k j => if j.val < k then d else b
  have hchain : ∀ k ≤ m, (b, A.op (wnuOp m) (v k)) ∈ σ := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [v, A.op_idem, hσ.refl]
    | succ k ih =>
      intro hk
      let idx : Fin m := ⟨k, hk⟩
      let t : (wnuSig m).toLanguage.Term (Fin m ⊕ Fin 1) :=
        .func (wnuOp m) fun j => if j = idx then .var (Sum.inr 0) else .var (Sum.inl j)
      have heval (u : Fin m → α) (z : α) :
          A.eval t (Sum.elim u fun _ => z) = A.op (wnuOp m) (Function.update u idx z) := by
        simp only [t, eval, FirstOrder.Language.Term.realize_func, funMap_toStructure]
        exact congrArg (A.op (wnuOp m)) <| funext fun j => by by_cases hj : j = idx <;> simp [hj]
      have hvk_b : Function.update (v k) idx b = v k :=
        Function.update_eq_self_iff.mpr (by simp [v, idx])
      have hvk_d : Function.update (v k) idx d = v (k + 1) := funext fun j => by
        simp only [Function.update_apply, v, idx, Fin.ext_iff]
        split_ifs <;> first | rfl | omega
      have hres := termCondition_eval_sum htc hδ_refl t (fun _ => c) (v k)
        (fun _ => b) (fun _ => d)
        (fun j => by dsimp only [v]; split_ifs <;> assumption)
        (fun _ => hbd) (by rw [heval, heval, hwnu idx, hspec idx]; exact hσ.refl d)
      exact hσ.trans (ih (Nat.le_of_succ_le hk)) (by simpa only [heval, hvk_b, hvk_d] using hres)
  exact hσ.symm <| by simpa [v, A.op_idem] using hchain m le_rfl

/-- Both Mal'cev identities `p(b, c, c) ≡ b` and `p(c, c, b) ≡ b (mod σ)` hold for `wnuMaltsevTerm`
on every pair `(b, c) ∈ δ` satisfying the hypotheses of `wnu_dissenter_rel_of_termCondition`. -/
private theorem wnuMaltsevTerm_rel_of_termCondition {m : ℕ} [NeZero m] {α : Type u}
    {A : IdemAlg (wnuSig m) α} (hw : A.IsSpecialWNUTerm (wnuTerm m))
    {σ γ δ : SetRel α α} (hσ : A.IsCong σ) (hγ : Equivalence fun x y => (x, y) ∈ γ)
    (hδ_refl : ∀ x : α, (x, x) ∈ δ) (hδ_subalg : (A.prod A).IsSubalg δ) (hδ_sub : δ ⊆ γ)
    (htc : TermCondition A γ δ σ) {b c : α} (hbc : (b, c) ∈ δ) :
    (A.eval wnuMaltsevTerm ![b, c, c], b) ∈ σ ∧ (A.eval wnuMaltsevTerm ![c, c, b], b) ∈ σ := by
  have hm : 2 ≤ m := hw.1.1
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, hm⟩
  have hof (k : Fin m) (x y z : α)
      (harg : (fun i : Fin m => if i.val = 0 then x else if i.val = 1 then z else y) =
        Function.update (fun _ => c) k b) :
      (A.eval wnuMaltsevTerm ![x, y, z], b) ∈ σ := by
    have hev : A.eval wnuMaltsevTerm ![x, y, z] =
        A.op (wnuOp m) (fun i => if i.val = 0 then x else if i.val = 1 then z else y) := by
      simp only [wnuMaltsevTerm, eval, FirstOrder.Language.Term.realize_func, funMap_toStructure]
      exact congrArg (A.op (wnuOp m)) <| funext fun i => by split_ifs <;> rfl
    rw [hev, harg]
    exact wnu_dissenter_rel_of_termCondition hw hσ.1 hδ_refl hδ_subalg
      (fun h => hγ.symm (hδ_sub h)) htc hbc k
  refine ⟨hof i₀ b c c <| funext fun i => ?_, hof i₁ c c b <| funext fun i => ?_⟩
  · rcases eq_or_ne i i₀ with rfl | hi
    · simp [i₀]
    · simp [hi, show i ≠ 0 from hi]
  · rcases eq_or_ne i i₁ with rfl | hi
    · simp [i₁]
    · simp [hi, show i.val ≠ 1 from Fin.val_ne_of_ne hi]

/-- In an abelian special-WNU algebra (`IsAbelianOver Q Set.univ SetRel.id`) with basepoint `z₀`,
the Mal'cev operation `p x y z = Q.eval wnuMaltsevTerm ![x, y, z]` satisfies the Mal'cev identities
and is preserved by every formal term `s` (by `termCondition_eval_sum`). -/
private theorem isAbelian_maltsev_identities {m : ℕ} [NeZero m] {γ : Type u}
    (Q : IdemAlg (wnuSig m) γ) (hw : Q.IsSpecialWNUTerm (wnuTerm m))
    (hab : IsAbelianOver Q Set.univ SetRel.id) (z₀ : γ) :
    let p : γ → γ → γ → γ := fun x y z => Q.eval wnuMaltsevTerm ![x, y, z]
    (∀ b c : γ, p b c c = b) ∧
    (∀ b c : γ, p c c b = b) ∧
    (∀ (k : ℕ) (s : (wnuSig m).toLanguage.Term (Fin k)) (x y : Fin k → γ),
      Q.eval s (fun i => p (x i) z₀ (y i)) = p (Q.eval s x) z₀ (Q.eval s y)) := by
  intro p
  have hp_spec (b c : γ) : p b c c = b ∧ p c c b = b :=
    wnuMaltsevTerm_rel_of_termCondition hw (isCong_id Q) (isCong_univ Q).1
      (fun _ => trivial) (isSubalg_univ (Q.prod Q)) Set.Subset.rfl hab trivial
  have hp_l (b c : γ) : p b c c = b := (hp_spec b c).1
  have hp_r (b c : γ) : p c c b = b := (hp_spec b c).2
  let pm {κ : Type} (e₀ e₁ e₂ : (wnuSig m).toLanguage.Term κ) :=
    wnuMaltsevTerm.subst ![e₀, e₁, e₂]
  have heval_p {κ : Type} (e₀ e₁ e₂ : (wnuSig m).toLanguage.Term κ) (env : κ → γ) :
      Q.eval (pm e₀ e₁ e₂) env = p (Q.eval e₀ env) (Q.eval e₁ env) (Q.eval e₂ env) :=
    Q.eval_subst_vec3 wnuMaltsevTerm e₀ e₁ e₂ env
  have hp_cancel {u v : γ} (huv : p u v z₀ = z₀) : u = v := by
    let t : (wnuSig m).toLanguage.Term (Fin 3) := pm (.var 1) (.var 2) (.var 0)
    have ht (a b c : γ) : Q.eval t (Fin.cons a ![b, c]) = p b c a := heval_p ..
    have hstep := SetRel.mem_id.mp <| hab 2 t z₀ v ![u, v] ![v, v] trivial (fun _ => trivial) <|
      SetRel.mem_id.mpr <| by rw [ht, ht, huv, hp_r]
    rwa [ht, ht, hp_l, hp_l] at hstep
  refine ⟨hp_l, hp_r, fun k s x y => ?_⟩
  let T : (wnuSig m).toLanguage.Term (Fin k ⊕ Fin (k + 1)) :=
    pm (s.subst fun i => pm (.var (Sum.inl i)) (.var (Sum.inr 0)) (.var (Sum.inr i.succ)))
      (pm (s.relabel Sum.inl) (.var (Sum.inr 0)) (s.relabel fun i => Sum.inr i.succ))
      (.var (Sum.inr 0))
  have hT_eval (a b : Fin k → γ) :
      Q.eval T (Sum.elim a (Fin.cons z₀ b)) =
        p (Q.eval s fun i => p (a i) z₀ (b i)) (p (Q.eval s a) z₀ (Q.eval s b)) z₀ := by
    simp only [T, heval_p, eval, FirstOrder.Language.Term.realize_subst,
      FirstOrder.Language.Term.realize_relabel, FirstOrder.Language.Term.realize_var,
      Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_succ, Function.comp_def]
  have hstep := SetRel.mem_id.mp <| termCondition_eval_sum hab (fun _ => trivial) T
    (fun _ => z₀) x (Fin.cons z₀ y) (Fin.cons z₀ fun _ => z₀) (fun _ => trivial) (fun _ => trivial)
    (SetRel.mem_id.mpr <| by simp only [hT_eval, hp_r, eval_const])
  rw [hT_eval, hT_eval] at hstep
  simp only [hp_l, hp_r, eval_const] at hstep
  exact hp_cancel hstep

/-- Every inhabited abelian special-WNU algebra admits an `AffineGroup` (without assuming
finiteness), taking `0 := z₀`, `x + y := p x z₀ y`, and `-x := p z₀ x z₀` and deducing
associativity, left inverse, and commutativity by applying term additivity to `wnuMaltsevTerm`. -/
private theorem exists_affineGroup_of_isAbelian {m : ℕ} [NeZero m] {γ : Type u}
    (Q : IdemAlg (wnuSig m) γ) (hw : Q.IsSpecialWNUTerm (wnuTerm m))
    (hab : IsAbelianOver Q Set.univ SetRel.id) (z₀ : γ) :
    ∃ G : AffineGroup Q, let _ : AddCommGroup γ := G.grp; (0 : γ) = z₀ := by
  obtain ⟨hp_l, hp_r, hadd⟩ := isAbelian_maltsev_identities Q hw hab z₀
  let p (x y z : γ) : γ := Q.eval wnuMaltsevTerm ![x, y, z]
  have hinter (x₁ x₂ x₃ y₁ y₂ y₃ : γ) :
      p (p x₁ z₀ y₁) (p x₂ z₀ y₂) (p x₃ z₀ y₃) = p (p x₁ x₂ x₃) z₀ (p y₁ y₂ y₃) := by
    have hvec : (fun i : Fin 3 => p (![x₁, x₂, x₃] i) z₀ (![y₁, y₂, y₃] i)) =
        ![p x₁ z₀ y₁, p x₂ z₀ y₂, p x₃ z₀ y₃] := funext fun i => by fin_cases i <;> rfl
    exact (congrArg (Q.eval wnuMaltsevTerm) hvec).symm.trans
      (hadd 3 wnuMaltsevTerm ![x₁, x₂, x₃] ![y₁, y₂, y₃])
  let : Add γ := ⟨fun x y => p x z₀ y⟩
  let : Zero γ := ⟨z₀⟩
  let : Neg γ := ⟨fun x => p z₀ x z₀⟩
  exact ⟨⟨{
    add_assoc := fun a b c => by
      have h := hinter a z₀ b z₀ z₀ c
      simp only [p, hp_l, hp_r] at h
      exact h.symm
    zero_add := fun y => hp_r y z₀
    add_zero := fun x => hp_l x z₀
    neg_add_cancel := fun x => by
      have h := hinter z₀ x z₀ z₀ z₀ x
      simp only [p, hp_l, hp_r] at h
      exact h.symm
    add_comm := fun a b => by
      have h := hinter z₀ z₀ b a z₀ z₀
      simp only [p, hp_l, hp_r] at h
      exact h
    nsmul := nsmulRec
    zsmul := zsmulRec
  }, fun f x y => hadd _ (.func f .var) x y⟩, rfl⟩

/-! ### Internal monolith-slice and bridge-transport helpers -/

/-- Left monolith projection of a bridge `δ`: pairs in `σ₁star` paired by `δ` with some pair in
`σ₂star`. -/
private def bridgeLeftSlice {α : Type u} {β : Type v}
    (σ₁star : SetRel α α) (σ₂star : SetRel β β) (δ : SetRel (α × α) (β × β)) : SetRel α α :=
  {p | p ∈ σ₁star ∧ ∃ b₁ b₂ : β, (p, (b₁, b₂)) ∈ δ ∧ (b₁, b₂) ∈ σ₂star}

/-- A reflexive, symmetric, `σ`-saturated compatible relation inside `σstar` strictly containing
`σ` (the shared interface for monolith projections of bridges and critical bridges). -/
private structure IsMonolithSlice {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α)
    (σ σstar R : SetRel α α) : Prop where
  /-- `R` stays inside `σstar`. -/
  subset : R ⊆ σstar
  /-- `R` is reflexive. -/
  refl : ∀ x : α, (x, x) ∈ R
  /-- `R` is symmetric. -/
  symm : ∀ {x y : α}, (x, y) ∈ R → (y, x) ∈ R
  /-- `R` is a subalgebra of `A.prod A`. -/
  isSubalg : (A.prod A).IsSubalg R
  /-- `R` is closed under replacing either entry by a `σ`-equivalent element. -/
  saturated : ∀ {x y x' y' : α}, (x, y) ∈ R → (x, x') ∈ σ → (y, y') ∈ σ → (x', y') ∈ R
  /-- `R` strictly contains `σ`. -/
  ssubset : σ ⊂ R

/-- The left monolith slice of an `IsMonolithBridge` is an `IsMonolithSlice` whenever `σ₁ ⊆ σ₁star`
and `σ₁`, `σ₁star`, `σ₂star` are congruences (reflexivity of `σ₂` follows from `diag_right` and
`mem_iff`). -/
private theorem bridgeLeftSlice_isMonolithSlice {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    {A : IdemAlg sig α} {B : IdemAlg sig β}
    {σ₁ σ₁star : SetRel α α} {σ₂ σ₂star : SetRel β β}
    (hσ₁ : A.IsCong σ₁) (hσ₁star : A.IsCong σ₁star) (hσ₁sub : σ₁ ⊆ σ₁star)
    (hσ₂star : B.IsCong σ₂star)
    {δ : SetRel (α × α) (β × β)} (hδ : IsMonolithBridge A B σ₁ σ₁star σ₂ σ₂star δ) :
    IsMonolithSlice A σ₁ σ₁star (bridgeLeftSlice σ₁star σ₂star δ) := by
  have hσ₂_refl : ∀ b : β, (b, b) ∈ σ₂ := fun b =>
    let ⟨a, ha⟩ := hδ.diag_right b
    (hδ.mem_iff a a b b ha).mp (hσ₁.1.refl a)
  exact
    { subset := fun _ h => h.1
      refl := fun x =>
        let ⟨b, hb⟩ := hδ.diag_left x
        ⟨hσ₁star.1.refl x, b, b, hb, hσ₂star.1.refl b⟩
      symm := fun ⟨hxy, b₁, b₂, hmem, hb⟩ =>
        ⟨hσ₁star.1.symm hxy, b₂, b₁, hδ.swap _ _ _ _ hmem, hσ₂star.1.symm hb⟩
      isSubalg := fun _ f p hp => by
        choose b₁ b₂ hmem hb using fun i => (hp i).2
        exact ⟨hσ₁star.2.op_mem f p fun i => (hp i).1,
          B.op f b₁, B.op f b₂,
          hδ.isSubalg.op_mem f (fun i => (p i, (b₁ i, b₂ i))) hmem,
          hσ₂star.2.op_mem f (fun i => (b₁ i, b₂ i)) hb⟩
      saturated := fun ⟨hxy, b₁, b₂, hmem, hb⟩ hx hy =>
        ⟨hσ₁star.1.trans (hσ₁star.1.symm (hσ₁sub hx)) (hσ₁star.1.trans hxy (hσ₁sub hy)),
          b₁, b₂,
          hδ.saturated _ _ _ _ b₁ b₂ b₁ b₂ hmem hx hy (hσ₂_refl b₁) (hσ₂_refl b₂),
          hb⟩
      ssubset :=
        ⟨fun ⟨x, y⟩ hxy =>
          let ⟨b, hb⟩ := hδ.diag_left x
          ⟨hσ₁sub hxy, b, b,
            hδ.saturated x x x y b b b b hb (hσ₁.1.refl x) hxy (hσ₂_refl b) (hσ₂_refl b),
            hσ₂star.1.refl b⟩,
        fun h =>
          let ⟨_, _, b₁, b₂, hmem, ha₁, ha₂, hb₁, _⟩ := hδ.monolith_pair
          ha₂ (h ⟨ha₁, b₁, b₂, hmem, hb₁⟩)⟩ }

/-- Under `TermCondition A σstar R σ` in a special-WNU algebra, `wnuMaltsevTerm` makes any monolith
slice `R` transitive (hence a congruence strictly containing `σ`), forcing `σstar ⊆ R` when
`σstar` uniquely covers `σ`. -/
private theorem IsMonolithSlice.subset_of_termCondition {m : ℕ} [NeZero m] {α : Type u}
    {A : IdemAlg (wnuSig m) α} (hw : A.IsSpecialWNUTerm (wnuTerm m))
    {σ σstar R : SetRel α α} (hσ : A.IsCong σ)
    (hc : A.IsCong σstar ∧ σ ⊂ σstar ∧ ∀ θ, A.IsCong θ → σ ⊂ θ → σstar ⊆ θ)
    (hR : IsMonolithSlice A σ σstar R) (htc : TermCondition A σstar R σ) :
    σstar ⊆ R := by
  have htrans : ∀ {a b c : α}, (a, b) ∈ R → (b, c) ∈ R → (a, c) ∈ R := by
    intro a b c hab hbc
    have h1 := (wnuMaltsevTerm_rel_of_termCondition hw hσ hc.1.1 hR.refl hR.isSubalg hR.subset
      htc hab).1
    have h2 := (wnuMaltsevTerm_rel_of_termCondition hw hσ hc.1.1 hR.refl hR.isSubalg hR.subset
      htc (hR.symm hbc)).2
    have hmem := hR.isSubalg.eval_mem wnuMaltsevTerm (x := ![(a, b), (b, b), (b, c)]) fun i => by
      fin_cases i
      · exact hab
      · exact hR.refl b
      · exact hbc
    have hcomp₁ : Prod.fst ∘ ![(a, b), (b, b), (b, c)] = ![a, b, b] := by
      funext i
      fin_cases i <;> rfl
    have hcomp₂ : Prod.snd ∘ ![(a, b), (b, b), (b, c)] = ![b, b, c] := by
      funext i
      fin_cases i <;> rfl
    rw [eval_prod, hcomp₁, hcomp₂] at hmem
    exact hR.saturated hmem h1 h2
  exact hc.2.2 R ⟨⟨hR.refl, hR.symm, @htrans⟩, hR.isSubalg⟩ hR.ssubset

/-- If two monolith slices `R₁, R₂` of a unique cover `σstar` over `σ` in a special-WNU algebra
satisfy `TermCondition A R₁ R₂ σ`, then `σstar` is abelian over `σ` (lifting `R₁` to `σstar` via
`linkedRel` and then lifting `R₂` to `σstar` via `subset_of_termCondition`). -/
private theorem isAbelianOver_of_isMonolithSlice_termCondition {m : ℕ} [NeZero m] {α : Type u}
    {A : IdemAlg (wnuSig m) α} (hw : A.IsSpecialWNUTerm (wnuTerm m))
    {σ σstar R₁ R₂ : SetRel α α} (hσ : A.IsCong σ)
    (hc : A.IsCong σstar ∧ σ ⊂ σstar ∧ ∀ θ, A.IsCong θ → σ ⊂ θ → σstar ⊆ θ)
    (hR₁ : IsMonolithSlice A σ σstar R₁) (hR₂ : IsMonolithSlice A σ σstar R₂)
    (htc : TermCondition A R₁ R₂ σ) :
    IsAbelianOver A σstar σ := by
  have hcong₁ : A.IsCong (linkedRel R₁) :=
    ⟨⟨linkedRel_refl R₁, linkedRel_symm, linkedRel_trans⟩,
      isSubalg_linkedRel hR₁.isSubalg fun a => ⟨a, hR₁.refl a⟩⟩
  have hss₁ : σ ⊂ linkedRel R₁ :=
    hR₁.ssubset.trans_subset fun p hp => ⟨1, p.1, rfl, p.2, hp, hR₁.refl p.2⟩
  have hsub₁ : σstar ⊆ linkedRel R₁ := hc.2.2 (linkedRel R₁) hcong₁ hss₁
  have htc₁ : TermCondition A σstar R₂ σ :=
    termCondition_mono (termCondition_left_linkedRel hR₁.symm htc) hsub₁ Set.Subset.rfl
  have hsub₂ : σstar ⊆ R₂ := hR₂.subset_of_termCondition hw hσ hc htc₁
  exact termCondition_mono htc₁ Set.Subset.rfl hsub₂

/-- Along an `IsMonolithBridge`, evaluating a term on a diagonal bridge pair in the leading slot
and bridge-related pairs in the remaining slots relates outputs modulo `σ₁` iff modulo `σ₂`. -/
private theorem eval_cons_mem_iff_of_bridge {sig : AlgSig.{w}}
    {α : Type u} {β : Type v} {A : IdemAlg sig α} {B : IdemAlg sig β}
    {σ₁ σ₁star : SetRel α α} {σ₂ σ₂star : SetRel β β}
    {δ : SetRel (α × α) (β × β)} (hδ : IsMonolithBridge A B σ₁ σ₁star σ₂ σ₂star δ)
    {n : ℕ} (t : sig.toLanguage.Term (Fin (n + 1))) (x y : Fin n → α) (u v : Fin n → β)
    (huvδ : ∀ i, ((x i, y i), (u i, v i)) ∈ δ) (p : α) (q : β) (hpq : ((p, p), (q, q)) ∈ δ) :
    (A.eval t (Fin.cons p x), A.eval t (Fin.cons p y)) ∈ σ₁ ↔
    (B.eval t (Fin.cons q u), B.eval t (Fin.cons q v)) ∈ σ₂ := by
  let px : Fin (n + 1) → α := Fin.cons p x
  let py : Fin (n + 1) → α := Fin.cons p y
  let qu : Fin (n + 1) → β := Fin.cons q u
  let qv : Fin (n + 1) → β := Fin.cons q v
  let z : Fin (n + 1) → (α × α) × (β × β) := fun i => ((px i, py i), (qu i, qv i))
  have hz : ∀ i, z i ∈ δ := fun i => by
    cases i using Fin.cases with
    | zero => exact hpq
    | succ j => exact huvδ j
  have hmem := hδ.isSubalg.eval_mem t hz
  simp only [z, eval_prod, Function.comp_def] at hmem
  exact hδ.mem_iff _ _ _ _ hmem

/-- Abelianness of `σ₂star` over `σ₂` pulls back along an `IsMonolithBridge` to the term condition
on `bridgeLeftSlice σ₁star σ₂star δ` modulo `σ₁` (using `diag_proj`, `swap`, and `mem_iff`). -/
private theorem termCondition_bridgeLeftSlice_of_isAbelianOver {sig : AlgSig.{w}}
    {α : Type u} {β : Type v} {A : IdemAlg sig α} {B : IdemAlg sig β}
    {σ₁ σ₁star : SetRel α α} {σ₂ σ₂star : SetRel β β}
    {δ : SetRel (α × α) (β × β)} (hδ : IsMonolithBridge A B σ₁ σ₁star σ₂ σ₂star δ)
    (hab : IsAbelianOver B σ₂star σ₂) :
    TermCondition A (bridgeLeftSlice σ₁star σ₂star δ) (bridgeLeftSlice σ₁star σ₂star δ) σ₁ := by
  intro n t a b x y ⟨_, c, d, hcdδ, hcd⟩ hxy h
  choose u v huvδ huv using fun i => (hxy i).2
  have heval := eval_cons_mem_iff_of_bridge hδ t x y u v huvδ
  have hB1 : (B.eval t (Fin.cons c u), B.eval t (Fin.cons c v)) ∈ σ₂ :=
    (heval a c (hδ.diag_proj a b c d hcdδ)).mp h
  have hB2 : (B.eval t (Fin.cons d u), B.eval t (Fin.cons d v)) ∈ σ₂ :=
    hab n t c d u v hcd huv hB1
  exact (heval b d (hδ.diag_proj b a d c (hδ.swap a b c d hcdδ))).mpr hB2

/-- Forward transfer of `IsAbelianOver` across an `IsMonolithBridge` between unique congruence
covers in special-WNU algebras (using `IsMonolithBridge.symm` to put the target slice on the
left). -/
private theorem isAbelianOver_of_isMonolithBridge {m : ℕ} [NeZero m] {α : Type u} {β : Type v}
    {A : IdemAlg (wnuSig m) α} {B : IdemAlg (wnuSig m) β}
    (hwB : B.IsSpecialWNUTerm (wnuTerm m))
    {σ₁ σ₁star : SetRel α α} {σ₂ σ₂star : SetRel β β}
    (hσ₂ : B.IsCong σ₂) (hσ₁star : A.IsCong σ₁star)
    (hc₂ : B.IsCong σ₂star ∧ σ₂ ⊂ σ₂star ∧ ∀ θ, B.IsCong θ → σ₂ ⊂ θ → σ₂star ⊆ θ)
    {δ : SetRel (α × α) (β × β)} (hδ : IsMonolithBridge A B σ₁ σ₁star σ₂ σ₂star δ)
    (habA : IsAbelianOver A σ₁star σ₁) :
    IsAbelianOver B σ₂star σ₂ := by
  have hR := bridgeLeftSlice_isMonolithSlice hσ₂ hc₂.1 hc₂.2.1.subset hσ₁star hδ.symm
  have htc := termCondition_bridgeLeftSlice_of_isAbelianOver hδ.symm habA
  exact isAbelianOver_of_isMonolithSlice_termCondition hwB hσ₂ hc₂ hR hR htc

/-! ### Internal critical-relation helpers -/

/-- A binary critical relation `R` (with `i₀ ≠ j₀` covering `ι`) that is rectangular at both `i₀`
and `j₀` is the exact graph of a `wnuSig m` algebra isomorphism between `A i₀ / conAt R i₀` and
`A j₀ / conAt R j₀`. -/
private theorem isCriticalRel_binary_quot_equiv {m : ℕ} [NeZero m]
    {ι : Type u} [DecidableEq ι] {α : ι → Type v}
    (A : ∀ i, IdemAlg (wnuSig m) (α i)) {R : Set (∀ i, α i)}
    (hcrit : IsCriticalRel A R) {i₀ j₀ : ι} (hne : i₀ ≠ j₀) (hcov : ∀ k : ι, k = i₀ ∨ k = j₀)
    (hrect₀ : IsRectangularAt R i₀) (hrect₁ : IsRectangularAt R j₀) :
    ∃ (hσ₀ : (A i₀).IsCong (conAt R i₀)) (hσ₁ : (A j₀).IsCong (conAt R j₀))
      (e : Quotient hσ₀.setoid ≃ Quotient hσ₁.setoid),
      (∀ x : Fin m → Quotient hσ₀.setoid,
        e (hσ₀.quotAlg.op (wnuOp m) x) = hσ₁.quotAlg.op (wnuOp m) (e ∘ x)) ∧
      ∀ t, t ∈ R ↔ Quotient.mk hσ₁.setoid (t j₀) = e (Quotient.mk hσ₀.setoid (t i₀)) := by
  have hcong (i : ι) (hi : IsRectangularAt R i) :=
    isCong_conAt_of_isRectangularAt A hcrit.2.1.1 (hcrit.1 i) hi
  let hσ₀ := (hcong i₀ hrect₀).1
  let hσ₁ := (hcong j₀ hrect₁).1
  have hupd_eq {i j : ι} (hij : i ≠ j) (hcov' : ∀ k : ι, k = i ∨ k = j) {t u : ∀ k, α k}
      (hj : t j = u j) : Function.update t i (u i) = u := funext fun k => by
    rcases hcov' k with rfl | rfl
    · exact Function.update_self ..
    · rw [Function.update_of_ne hij.symm, hj]
  have hcon_of_eq {i j : ι} (hij : i ≠ j) (hcov' : ∀ k : ι, k = i ∨ k = j)
      (hi : IsRectangularAt R i) {t₁ t₂ : ∀ k, α k} (ht₁ : t₁ ∈ R) (ht₂ : t₂ ∈ R)
      (hj : t₁ j = t₂ j) : (t₁ i, t₂ i) ∈ conAt R i :=
    ((hcong i hi).2 _ _).mpr
      ⟨t₁, by rwa [Function.update_eq_self], by rwa [hupd_eq hij hcov' hj]⟩
  have hcon_lift {i j : ι} (hij : i ≠ j) (hcov' : ∀ k : ι, k = j ∨ k = i)
      (hj : IsRectangularAt R j) {t₁ t₂ : ∀ k, α k} (ht₁ : t₁ ∈ R) (ht₂ : t₂ ∈ R)
      (h : (t₁ i, t₂ i) ∈ conAt R i) : (t₁ j, t₂ j) ∈ conAt R j := by
    have ht₁' : Function.update t₁ i (t₂ i) ∈ R := (h t₁).mp (by rwa [Function.update_eq_self])
    simpa only [Function.update_of_ne hij.symm] using
      hcon_of_eq hij.symm hcov' hj ht₁' ht₂ (Function.update_self ..)
  have hcov_sw (k : ι) : k = j₀ ∨ k = i₀ := (hcov k).symm
  choose f hfR hfi using hcrit.1 i₀
  choose g hgR hgj using hcrit.1 j₀
  let e : Quotient hσ₀.setoid ≃ Quotient hσ₁.setoid :=
    { toFun := Quotient.lift (fun a => Quotient.mk hσ₁.setoid (f a j₀)) fun a₁ a₂ h =>
        Quotient.sound <| hcon_lift hne hcov_sw hrect₁ (hfR a₁) (hfR a₂) (by rwa [hfi, hfi])
      invFun := Quotient.lift (fun b => Quotient.mk hσ₀.setoid (g b i₀)) fun b₁ b₂ h =>
        Quotient.sound <| hcon_lift hne.symm hcov hrect₀ (hgR b₁) (hgR b₂) (by rwa [hgj, hgj])
      left_inv := fun q => Quotient.inductionOn q fun a => Quotient.sound <|
        have h := hcon_of_eq hne hcov hrect₀ (hgR (f a j₀)) (hfR a) (hgj (f a j₀))
        by rwa [hfi a] at h
      right_inv := fun q => Quotient.inductionOn q fun b => Quotient.sound <|
        have h := hcon_of_eq hne.symm hcov_sw hrect₁ (hfR (g b i₀)) (hgR b) (hfi (g b i₀))
        by rwa [hgj b] at h }
  refine ⟨hσ₀, hσ₁, e, fun x => ?_, fun t => ?_⟩
  · choose a ha using fun k => Quotient.mk_surjective (s := hσ₀.setoid) (x k)
    have hx_eq : x = fun k => Quotient.mk hσ₀.setoid (a k) := funext fun k => (ha k).symm
    have hex_eq : e ∘ x = fun k => Quotient.mk hσ₁.setoid (f (a k) j₀) :=
      funext fun k => congrArg e (ha k).symm
    rw [hex_eq, hx_eq, hσ₀.quotAlg_op_mk, hσ₁.quotAlg_op_mk]
    exact Quotient.sound <| hcon_of_eq hne.symm hcov_sw hrect₁ (hfR _)
      (hcrit.2.1.1.op_mem (wnuOp m) (fun k => f (a k)) fun k => hfR (a k))
      ((hfi _).trans (congrArg _ (funext fun k => (hfi (a k)).symm)))
  · refine ⟨fun ht => Quotient.sound <|
        hcon_of_eq hne.symm hcov_sw hrect₁ ht (hfR (t i₀)) (hfi (t i₀)).symm,
      fun heq => hupd_eq hne.symm hcov_sw (hfi (t i₀)) ▸
        ((hσ₁.1.symm (Quotient.exact heq)) (f (t i₀))).mp ?_⟩
    simpa only [Function.update_eq_self] using hfR (t i₀)

/-- For three pairwise distinct coordinates `i, j, k` of a critical relation `R` rectangular at `i`
and `k`, the left monolith slices of `criticalBridge R i j` and `criticalBridge R i k` satisfy
`TermCondition` modulo `conAt R i` (by evaluating `t` on the four witness combinations and
transferring congruence across coordinate `k`). -/
private theorem termCondition_criticalBridge_of_distinct {sig : AlgSig.{w}}
    {ι : Type u} [DecidableEq ι] {α : ι → Type v}
    (A : ∀ r, IdemAlg sig (α r)) {R : Set (∀ r, α r)}
    (hcrit : IsCriticalRel A R) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hrect_i : IsRectangularAt R i) (hrect_k : IsRectangularAt R k)
    (σstar : SetRel (α i) (α i)) :
    TermCondition (A i)
      (bridgeLeftSlice σstar Set.univ (criticalBridge R i j))
      (bridgeLeftSlice σstar Set.univ (criticalBridge R i k))
      (conAt R i) := by
  intro n t a b x y hab hxy h
  obtain ⟨_, c₁, c₂, ⟨u, hu₁, hu₂⟩, _⟩ := hab
  choose _ d₁ d₂ hvk _ using hxy
  choose v hv₁ hv₂ using hvk
  let u₁ := Function.update (Function.update u i a) j c₁
  let u₂ := Function.update (Function.update u i b) j c₂
  let v₁ (l : Fin n) := Function.update (Function.update (v l) i (x l)) k (d₁ l)
  let v₂ (l : Fin n) := Function.update (Function.update (v l) i (y l)) k (d₂ l)
  let w (u₀ : ∀ r, α r) (v₀ : Fin n → ∀ r, α r) := (IdemAlg.pi A).eval t (Fin.cons u₀ v₀)
  have hmem {u₀ v₀} (hu₀ : u₀ ∈ R) (hv₀ : ∀ l, v₀ l ∈ R) : w u₀ v₀ ∈ R :=
    hcrit.2.1.1.eval_mem t fun l => Fin.cases hu₀ hv₀ l
  have heval_i {u₀ v₀ a₀ x₀} (hu₀ : u₀ i = a₀) (hv₀ : ∀ l, v₀ l i = x₀ l) :
      w u₀ v₀ i = (A i).eval t (Fin.cons a₀ x₀) :=
    (eval_pi ..).trans <| congrArg _ <| funext fun l => Fin.cases hu₀ hv₀ l
  have heq_rk (u₀ : ∀ r, α r) {r : ι} (hri : r ≠ i) (hrk : r ≠ k) : w u₀ v₁ r = w u₀ v₂ r := by
    refine (eval_pi ..).trans <| (congrArg _ <| funext <| Fin.cases rfl fun l => ?_).trans
      (eval_pi ..).symm
    simp [v₁, v₂, hri, hrk]
  have heq_k (v₀ : Fin n → ∀ r, α r) : w u₁ v₀ k = w u₂ v₀ k := by
    refine (eval_pi ..).trans <| (congrArg _ <| funext <| Fin.cases ?_ fun _ => rfl).trans
      (eval_pi ..).symm
    simp [u₁, u₂, hik.symm, hjk.symm]
  have hupd_pair {u₀ : ∀ r, α r} (h0 : w u₀ v₁ k = w u₁ v₁ k) :
      Function.update (w u₀ v₁) i (w u₀ v₂ i) = Function.update (w u₀ v₂) k (w u₁ v₁ k) := by
    funext r
    rcases eq_or_ne r i with rfl | hri
    · simp [hik]
    · rcases eq_or_ne r k with rfl | hrk
      · simp [hri, h0]
      · simp [hri, hrk, heq_rk u₀ hri hrk]
  have hu_at (z : α i) (c : α j) : Function.update (Function.update u i z) j c i = z := by
    simp [hij]
  have hv_at (l : Fin n) (z : α i) (d : α k) :
      Function.update (Function.update (v l) i z) k d i = z := by
    simp [hik]
  have h12 : (w u₁ v₁ i, w u₁ v₂ i) ∈ conAt R i := by
    rwa [heval_i (hu_at a c₁) (fun l => hv_at l (x l) (d₁ l)),
      heval_i (hu_at a c₁) (fun l => hv_at l (y l) (d₂ l))]
  have hw2_k1 : Function.update (w u₁ v₂) k (w u₁ v₁ k) ∈ R :=
    hupd_pair rfl ▸ (h12 (w u₁ v₁)).mp (by simpa only [Function.update_eq_self] using hmem hu₁ hv₁)
  have hw4_k1 : Function.update (w u₂ v₂) k (w u₁ v₁ k) ∈ R :=
    hrect_k (w u₁ v₂) (w u₂ v₂) (w u₁ v₂ k) (w u₁ v₁ k)
      (by simpa only [Function.update_eq_self] using hmem hu₁ hv₂) hw2_k1
      (by simpa only [heq_k v₂, Function.update_eq_self] using hmem hu₂ hv₂)
  have hw3_i3 : Function.update (w u₂ v₁) i (w u₂ v₁ i) ∈ R := by
    simpa only [Function.update_eq_self] using hmem hu₂ hv₁
  have hw3_i4 : Function.update (w u₂ v₁) i (w u₂ v₂ i) ∈ R :=
    (hupd_pair (heq_k v₁).symm).symm ▸ hw4_k1
  rw [← heval_i (hu_at b c₂) (fun l => hv_at l (x l) (d₁ l)),
    ← heval_i (hu_at b c₂) (fun l => hv_at l (y l) (d₂ l))]
  exact fun s => ⟨hrect_i (w u₂ v₁) s _ _ hw3_i3 hw3_i4, hrect_i (w u₂ v₁) s _ _ hw3_i4 hw3_i3⟩

/-- At any coordinate `i` of a rectangular critical relation `R` carrying at least two other
distinct coordinates `j, k`, if `α i` is finite and `A i` has a special WNU term, then `conAt R i`
has a unique strict upper cover `σstar` that is abelian over `conAt R i`. -/
private theorem criticalRel_isAbelianOver_of_three_coords {m : ℕ} [NeZero m]
    {ι : Type u} [DecidableEq ι] {α : ι → Type v}
    (A : ∀ r, IdemAlg (wnuSig m) (α r)) {R : Set (∀ r, α r)}
    (hcrit : IsCriticalRel A R) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    [Finite (α i)] (hwi : (A i).IsSpecialWNUTerm (wnuTerm m))
    (hrect_i : IsRectangularAt R i) (hrect_j : IsRectangularAt R j)
    (hrect_k : IsRectangularAt R k) :
    ∃ σstar : SetRel (α i) (α i),
      (A i).IsCong σstar ∧ conAt R i ⊂ σstar ∧
      (∀ θ, (A i).IsCong θ → conAt R i ⊂ θ → σstar ⊆ θ) ∧
      IsAbelianOver (A i) σstar (conAt R i) := by
  have hmir := isMeetIrredCong_conAt_of_isCriticalRel_isRectangularAt A hcrit hrect_i
  obtain ⟨σstar, hc, _⟩ := exists_unique_cover_of_isMeetIrredCong (A i) hmir
  have hslice (l : ι) (hil : i ≠ l) (hrect_l : IsRectangularAt R l) :
      IsMonolithSlice (A i) (conAt R i) σstar
        (bridgeLeftSlice σstar Set.univ (criticalBridge R i l)) :=
    bridgeLeftSlice_isMonolithSlice hmir.1 hc.1 hc.2.1.subset (isCong_univ (A l))
      (isMonolithBridge_criticalBridge A hcrit hil hrect_i hrect_l hc.1 hc.2.1 (isCong_univ (A l))
        (Set.ssubset_univ_iff.mpr (hcrit.2.2 l)))
  exact ⟨σstar, hc.1, hc.2.1, hc.2.2,
    isAbelianOver_of_isMonolithSlice_termCondition hwi hmir.1 hc
      (hslice j hij hrect_j) (hslice k hik hrect_k)
      (termCondition_criticalBridge_of_distinct A hcrit hij hik hjk hrect_i hrect_k σstar)⟩

public section

/-! ### Headline theorems -/

/-- For a congruence `σ` and a reflexive relation `δ` of an idempotent algebra `A`,
`centralizerCong A σ δ` is a congruence containing `σ`, and every congruence `γ` satisfies
`TermCondition A γ δ σ` iff `γ ⊆ centralizerCong A σ δ`. -/
theorem isCong_centralizerCong_spec {sig : AlgSig.{w}} {α : Type u}
    (A : IdemAlg sig α) {σ δ : SetRel α α} (hσ : A.IsCong σ) (hδ_refl : ∀ x : α, (x, x) ∈ δ) :
    A.IsCong (centralizerCong A σ δ) ∧
    σ ⊆ centralizerCong A σ δ ∧
    ∀ γ : SetRel α α, A.IsCong γ →
      (TermCondition A γ δ σ ↔ γ ⊆ centralizerCong A σ δ) := by
  have hsymm : ∀ {a b : α}, (a, b) ∈ centralizerCong A σ δ → (b, a) ∈ centralizerCong A σ δ :=
    fun h n t x y hxy => (h n t x y hxy).symm
  have htc_c : TermCondition A (centralizerCong A σ δ) δ σ :=
    fun n t _ _ x y hab hxy h => (hab n t x y hxy).mp h
  have hsubalg : (A.prod A).IsSubalg (centralizerCong A σ δ) := by
    intro r f p hp n t x y hxy
    let t' : sig.toLanguage.Term (Fin r ⊕ Fin n) :=
      t.subst (Fin.cases (.func f fun i => .var (Sum.inl i)) fun j => .var (Sum.inr j))
    have heval (u : Fin r → α) (z : Fin n → α) :
        A.eval t' (Sum.elim u z) = A.eval t (Fin.cons (A.op f u) z) := by
      simp only [t', eval, FirstOrder.Language.Term.realize_subst]
      congr 1
      funext v
      cases v using Fin.cases with
      | zero =>
        simp only [Fin.cases_zero, Fin.cons_zero, FirstOrder.Language.Term.realize_func,
          FirstOrder.Language.Term.realize_var, funMap_toStructure, Sum.elim_inl]
      | succ j =>
        simp only [Fin.cases_succ, Fin.cons_succ, FirstOrder.Language.Term.realize_var,
          Sum.elim_inr]
    have hdir (a b : Fin r → α) (hab : ∀ i, (a i, b i) ∈ centralizerCong A σ δ)
        (h : (A.eval t (Fin.cons (A.op f a) x), A.eval t (Fin.cons (A.op f a) y)) ∈ σ) :
        (A.eval t (Fin.cons (A.op f b) x), A.eval t (Fin.cons (A.op f b) y)) ∈ σ := by
      rw [← heval b x, ← heval b y]
      rw [← heval a x, ← heval a y] at h
      exact termCondition_eval_sum htc_c hδ_refl t' a b x y hab hxy h
    exact ⟨hdir (Prod.fst ∘ p) (Prod.snd ∘ p) hp,
      hdir (Prod.snd ∘ p) (Prod.fst ∘ p) fun i => hsymm (hp i)⟩
  have hσ_sub : σ ⊆ centralizerCong A σ δ := by
    rintro ⟨a, b⟩ hab n t x y _
    have hcongr (z : Fin n → α) :
        (A.eval t (Fin.cons a z), A.eval t (Fin.cons b z)) ∈ σ :=
      hσ.eval_mem t (Fin.cases hab fun j => hσ.1.refl (z j))
    have hx := hcongr x
    have hy := hcongr y
    exact ⟨fun h => hσ.1.trans (hσ.1.symm hx) (hσ.1.trans h hy),
      fun h => hσ.1.trans hx (hσ.1.trans h (hσ.1.symm hy))⟩
  refine ⟨⟨⟨fun _ _ _ _ _ _ => Iff.rfl, hsymm,
      fun h1 h2 n t x y hxy => (h1 n t x y hxy).trans (h2 n t x y hxy)⟩, hsubalg⟩,
    hσ_sub, fun γ hγ => ⟨fun htc ⟨a, b⟩ hab n t x y hxy =>
      ⟨htc n t a b x y hab hxy, htc n t b a x y (hγ.1.symm hab) hxy⟩,
      fun hsub n t _ _ x y hab hxy h => (hsub hab n t x y hxy).mp h⟩⟩

/-- One-directional pullback of centralizer congruence membership across an `IsMonolithBridge` into
a unique congruence cover in a special-WNU algebra, without requiring abelianness. -/
private theorem mem_centralizerCong_of_bridge {m : ℕ} [NeZero m] {α : Type u} {β : Type v}
    {A : IdemAlg (wnuSig m) α} {B : IdemAlg (wnuSig m) β}
    (hwA : A.IsSpecialWNUTerm (wnuTerm m))
    {σ₁ σ₁star : SetRel α α} {σ₂ σ₂star : SetRel β β}
    (hσ₁ : A.IsCong σ₁) (hσ₂star : B.IsCong σ₂star)
    (hc₁ : A.IsCong σ₁star ∧ σ₁ ⊂ σ₁star ∧ ∀ θ, A.IsCong θ → σ₁ ⊂ θ → σ₁star ⊆ θ)
    {δ : SetRel (α × α) (β × β)} (hδ : IsMonolithBridge A B σ₁ σ₁star σ₂ σ₂star δ)
    {a b : α} {c d : β} (hac : ((a, a), (c, c)) ∈ δ) (hbd : ((b, b), (d, d)) ∈ δ)
    (hcd : (c, d) ∈ centralizerCong B σ₂ σ₂star) :
    (a, b) ∈ centralizerCong A σ₁ σ₁star := by
  let S := bridgeLeftSlice σ₁star σ₂star δ
  have hs := bridgeLeftSlice_isMonolithSlice hσ₁ hc₁.1 hc₁.2.1.subset hσ₂star hδ
  have hab : (a, b) ∈ centralizerCong A σ₁ S := by
    intro n t x y hxy
    choose u v huvδ huv using fun i => (hxy i).2
    have heval := eval_cons_mem_iff_of_bridge hδ t x y u v huvδ
    exact (heval a c hac).trans ((hcd n t u v huv).trans (heval b d hbd).symm)
  obtain ⟨hZ, hle, htc⟩ := isCong_centralizerCong_spec A hσ₁ hs.refl
  by_cases h : centralizerCong A σ₁ S ⊆ σ₁
  · exact (isCong_centralizerCong_spec A hσ₁ hc₁.1.1.refl).2.1 (h hab)
  have hμ := hc₁.2.2 _ hZ ⟨hle, h⟩
  have heq : S = σ₁star := Set.Subset.antisymm hs.subset
    (hs.subset_of_termCondition hwA hσ₁ hc₁ ((htc _ hc₁.1).mpr hμ))
  rwa [heq] at hab

/-- Two diagonal entries of a monolith bridge agree modulo the centralizer on one side
exactly when they do on the other, even for nonabelian monoliths. -/
theorem IsMonolithBridge.mem_centralizerCong_iff {m : ℕ} [NeZero m] {α : Type u} {β : Type v}
    {A : IdemAlg (wnuSig m) α} {B : IdemAlg (wnuSig m) β}
    (hwA : A.IsSpecialWNUTerm (wnuTerm m)) (hwB : B.IsSpecialWNUTerm (wnuTerm m))
    {σ₁ σ₁star : SetRel α α} {σ₂ σ₂star : SetRel β β}
    (hσ₁ : A.IsCong σ₁) (hσ₂ : B.IsCong σ₂)
    (hc₁ : A.IsCong σ₁star ∧ σ₁ ⊂ σ₁star ∧ ∀ θ, A.IsCong θ → σ₁ ⊂ θ → σ₁star ⊆ θ)
    (hc₂ : B.IsCong σ₂star ∧ σ₂ ⊂ σ₂star ∧ ∀ θ, B.IsCong θ → σ₂ ⊂ θ → σ₂star ⊆ θ)
    {δ : SetRel (α × α) (β × β)} (hδ : IsMonolithBridge A B σ₁ σ₁star σ₂ σ₂star δ)
    {a b : α} {c d : β} (hac : ((a, a), (c, c)) ∈ δ) (hbd : ((b, b), (d, d)) ∈ δ) :
    (a, b) ∈ centralizerCong A σ₁ σ₁star ↔ (c, d) ∈ centralizerCong B σ₂ σ₂star :=
  ⟨mem_centralizerCong_of_bridge hwB hσ₂ hc₁.1 hc₂ hδ.symm hac hbd,
    mem_centralizerCong_of_bridge hwA hσ₁ hc₂.1 hc₁ hδ hac hbd⟩

/-- Shared constructor giving an `AffineGroup` on the `σ`-quotient of a `δ`-class with identity
equal to the class of `a₀` and `wnuOp m` acting as coordinatewise sum. -/
private theorem exists_affineGroup_of_isAbelianOver_zero {m : ℕ} [NeZero m] {α : Type u}
    (A : IdemAlg (wnuSig m) α) (hw : A.IsSpecialWNUTerm (wnuTerm m))
    {σ δ : SetRel α α} (hσ : A.IsCong σ) (hδ : A.IsCong δ)
    (hab : IsAbelianOver A δ σ) (a₀ : α) :
    let hσB := hσ.restrict (hδ.isSubalg_class a₀)
    ∃ G : AffineGroup hσB.quotAlg,
      let _ : AddCommGroup (Quotient hσB.setoid) := G.grp
      (0 : Quotient hσB.setoid) = Quotient.mk hσB.setoid ⟨a₀, hδ.1.refl a₀⟩ ∧
      ∀ x : Fin m → Quotient hσB.setoid,
        hσB.quotAlg.op (wnuOp m) x = ∑ i : Fin m, x i := by
  let hB := hδ.isSubalg_class a₀
  let hσB := hσ.restrict hB
  have hwQ : hσB.quotAlg.IsSpecialWNUTerm (wnuTerm m) := (hw.subtype hB).quotAlg hσB
  have habQ : IsAbelianOver hσB.quotAlg Set.univ SetRel.id := by
    intro n t a b x y _ _ h
    obtain ⟨a', rfl⟩ := Quotient.exists_rep a
    obtain ⟨b', rfl⟩ := Quotient.exists_rep b
    choose x' hx' using fun i => Quotient.exists_rep (x i)
    choose y' hy' using fun i => Quotient.exists_rep (y i)
    have hcons (c : {b | (a₀, b) ∈ δ}) (z : Fin n → {b | (a₀, b) ∈ δ}) :
        hσB.quotAlg.eval t (Fin.cons (Quotient.mk hσB.setoid c)
          (fun i => Quotient.mk hσB.setoid (z i))) =
        Quotient.mk hσB.setoid ⟨A.eval t (Fin.cons c.val (fun i => (z i).val)),
          hB.eval_mem t (fun i => Fin.cases c.property (fun j => (z j).property) i)⟩ :=
      (congrArg (hσB.quotAlg.eval t) (Fin.comp_cons (Quotient.mk hσB.setoid) c z).symm).trans <|
        (hσB.quotAlg_eval_mk t _).trans <| congrArg (Quotient.mk hσB.setoid) <| Subtype.ext <|
          (hB.subtypeAlg_eval_val t _).trans <| congrArg (A.eval t) (Fin.comp_cons Subtype.val c z)
    rw [← funext hx', ← funext hy', SetRel.mem_id, hcons, hcons] at h ⊢
    exact Quotient.sound <| hab n t a'.val b'.val (Subtype.val ∘ x') (Subtype.val ∘ y')
      (hδ.1.trans (hδ.1.symm a'.property) b'.property)
      (fun i => hδ.1.trans (hδ.1.symm (x' i).property) (y' i).property)
      (Quotient.exact h)
  obtain ⟨G, h0⟩ := exists_affineGroup_of_isAbelian hσB.quotAlg hwQ habQ
    (Quotient.mk hσB.setoid ⟨a₀, hδ.1.refl a₀⟩)
  refine ⟨G, h0, ?_⟩
  let _ : AddCommGroup (Quotient hσB.setoid) := G.grp
  exact op_eq_sum_of_affineGroup_isSpecialWNUTerm hwQ G.op_add

/-- For congruences `σ` and `δ` of a special-WNU algebra `A` with `IsAbelianOver A δ σ`, every
`δ`-class `B = {b | (a₀, b) ∈ δ}` is a subalgebra whose `σ`-quotient admits an `AffineGroup` in
which `wnuOp m` acts as the coordinatewise sum `∑ i : Fin m, x i`. -/
theorem exists_affineGroup_of_isAbelianOver {m : ℕ} [NeZero m] {α : Type u}
    (A : IdemAlg (wnuSig m) α) (hw : A.IsSpecialWNUTerm (wnuTerm m))
    {σ δ : SetRel α α} (hσ : A.IsCong σ) (hδ : A.IsCong δ)
    (hab : IsAbelianOver A δ σ) (a₀ : α) :
    let B : Set α := {b | (a₀, b) ∈ δ}
    ∃ (hB : A.IsSubalg B) (hσB : hB.subtypeAlg.IsCong {p : B × B | (p.1.val, p.2.val) ∈ σ})
      (G : AffineGroup hσB.quotAlg),
      let _ : AddCommGroup (Quotient hσB.setoid) := G.grp
      ∀ x : Fin m → Quotient hσB.setoid,
        hσB.quotAlg.op (wnuOp m) x = ∑ i : Fin m, x i := by
  obtain ⟨G, _, hop⟩ := exists_affineGroup_of_isAbelianOver_zero A hw hσ hδ hab a₀
  exact ⟨hδ.isSubalg_class a₀, hσ.restrict _, G, hop⟩

/-- For congruences `σ` and `δ` of a finite special-WNU algebra `A` satisfying
`TermCondition A Set.univ δ σ`, the subalgebra `δ` admits a `wnuOp m`-to-sum map into a finite
`AddCommGroup` vanishing precisely on `σ` and invariant modulo `σ` in both coordinates. -/
theorem exists_map_sum_of_termCondition_univ {m : ℕ} [NeZero m] {α : Type u} [Finite α]
    (A : IdemAlg (wnuSig m) α) (hw : A.IsSpecialWNUTerm (wnuTerm m))
    {σ δ : SetRel α α} (hσ : A.IsCong σ) (hδ : A.IsCong δ)
    (hcent : TermCondition A Set.univ δ σ) :
    ∃ (G : Type u) (_ : AddCommGroup G) (_ : Finite G) (f : δ → G),
      (∀ u : Fin m → δ, f (hδ.2.subtypeAlg.op (wnuOp m) u) = ∑ k, f (u k)) ∧
      (∀ p : δ, f p = 0 ↔ p.val ∈ σ) ∧
      ∀ p q : δ, (p.val.1, q.val.1) ∈ σ → (p.val.2, q.val.2) ∈ σ → f p = f q := by
  classical
  obtain h | hne := isEmpty_or_nonempty α
  · exact ⟨PUnit.{u + 1}, inferInstance, inferInstance, 0, fun u => (h.false (u 0).val.1).elim,
      fun p => (h.false p.val.1).elim, fun p => (h.false p.val.1).elim⟩
  obtain ⟨a₀⟩ := hne
  let M := hδ.2.subtypeAlg
  let diag (x : α) : δ := ⟨(x, x), hδ.1.refl x⟩
  have hΘ := isCong_syntactic M (Subtype.val ⁻¹' σ)
  let mk := Quotient.mk hΘ.setoid
  have hmk_diag (x y : α) : mk (diag x) = mk (diag y) := Quotient.sound fun n t r => by
    simp only [Set.mem_preimage, M, hδ.2.subtypeAlg_eval_val, eval_prod, Fin.comp_cons, diag]
    exact ⟨hcent n t x y _ _ trivial fun i => (r i).property,
      hcent n t y x _ _ trivial fun i => (r i).property⟩
  have hΘ_sat {p q : δ} (h1 : (p.val.1, q.val.1) ∈ σ) (h2 : (p.val.2, q.val.2) ∈ σ) :
      mk p = mk q := Quotient.sound fun n t r => by
    have hside {a b : α} (hab : (a, b) ∈ σ) (s : Fin n → α) :
        (A.eval t (Fin.cons a s), A.eval t (Fin.cons b s)) ∈ σ :=
      hσ.eval_mem t (Fin.cases hab fun i => hσ.1.refl (s i))
    simp only [Set.mem_preimage, M, hδ.2.subtypeAlg_eval_val, eval_prod, Fin.comp_cons]
    exact ⟨fun h => hσ.1.trans (hσ.1.symm (hside h1 _)) (hσ.1.trans h (hside h2 _)),
      fun h => hσ.1.trans (hside h1 _) (hσ.1.trans h (hσ.1.symm (hside h2 _)))⟩
  have hdis {b c : α} (hbc : (b, c) ∈ δ) :=
    wnu_dissenter_rel_of_termCondition hw hσ.1 hδ.1.refl hδ.2 (fun _ => trivial) hcent hbc
  have hmk_op {w₁ w₂ : Fin m → δ} (h : ∀ i, mk (w₁ i) = mk (w₂ i)) :
      mk (M.op (wnuOp m) w₁) = mk (M.op (wnuOp m) w₂) :=
    Quotient.sound <| hΘ.2.op_mem (wnuOp m) (fun i => (w₁ i, w₂ i)) fun i => Quotient.exact (h i)
  let k₁ : Fin m := ⟨0, NeZero.pos m⟩
  let k₂ : Fin m := ⟨1, hw.1.1⟩
  have hk_ne : k₂ ≠ k₁ := Fin.ne_of_val_ne Nat.one_ne_zero
  have hupd_op (f : Fin m → δ) (k : Fin m) (p : δ) :
      (M.op (wnuOp m) (Function.update f k p)).val =
        (A.op (wnuOp m) (Function.update (fun i => (f i).val.1) k p.val.1),
         A.op (wnuOp m) (Function.update (fun i => (f i).val.2) k p.val.2)) :=
    (congrArg ((A.prod A).op (wnuOp m)) (Function.comp_update Subtype.val f k p)).trans
      (prod_op_update A A (wnuOp m) (fun i => (f i).val) k p.val)
  let img x : Set _ := {g | ∃ (b : α) (hb : (x, b) ∈ δ), mk ⟨(x, b), hb⟩ = g}
  obtain ⟨z₀, hz₀⟩ : ∃ z, ∀ x ∈ (Set.univ : Set α), img x ⊆ img z :=
    (Set.toFinite _).induction_on (motive := fun s _ => ∃ z, ∀ x ∈ s, img x ⊆ img z) _
      ⟨a₀, fun _ h => h.elim⟩ fun {x _} _ _ ⟨y, hy⟩ => by
      let u := Function.update (fun _ : Fin m => y) k₁ x
      have hstep (k : Fin m) : img (u k) ⊆ img (A.op (wnuOp m) u) := fun _ ⟨b, hb, h⟩ => by
        let v := Function.update (fun i => diag (u i)) k ⟨(u k, b), hb⟩
        let v' := Function.update (fun _ => diag (u k)) k ⟨(u k, b), hb⟩
        have h1 : (M.op (wnuOp m) v).val.1 = A.op (wnuOp m) u := by
          simp only [v, hupd_op, diag, Function.update_eq_self]
        rw [← h, ← h1]
        refine ⟨(M.op (wnuOp m) v).val.2, (M.op (wnuOp m) v).property,
          (hmk_op (w₂ := v') fun i => (eq_or_ne i k).elim (fun e => e ▸ rfl) fun hi => by
            simpa only [v, v', Function.update_of_ne hi] using hmk_diag (u i) (u k)).trans (hΘ_sat
            (by simpa only [v', hupd_op, diag, Function.update_eq_self, A.op_idem] using
              hσ.1.refl _)
            (by simpa only [v', hupd_op, diag] using hdis (hδ.1.symm hb) k))⟩
      exact ⟨A.op (wnuOp m) u, fun w hw_mem => hw_mem.elim
        (fun h => h ▸ by simpa only [u, Function.update_self] using hstep k₁)
        (fun h => (hy w h).trans (by simpa only [u, Function.update_of_ne hk_ne] using hstep k₂))⟩
  let hσS := hσ.restrict (hδ.isSubalg_class z₀)
  obtain ⟨ag, h0, hag⟩ := exists_affineGroup_of_isAbelianOver_zero A hw hσ hδ
    (fun n t a b x y _ => hcent n t a b x y trivial) z₀
  let _ : AddCommGroup (Quotient hσS.setoid) := ag.grp
  let fz : Quotient hσS.setoid → Quotient hΘ.setoid :=
    Quotient.lift (fun b => mk ⟨(z₀, b.val), b.property⟩) fun _ _ h => hΘ_sat (hσ.1.refl z₀) h
  have hinj : Function.Injective fz := fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun b c hbc => by
    let base := Function.update (fun _ => diag z₀) k₂ ⟨(c.val, z₀), hδ.1.symm c.property⟩
    let args (y : {b | (z₀, b) ∈ δ}) := Function.update base k₁ ⟨(z₀, y.val), y.property⟩
    have hsame : (M.op (wnuOp m) (args b)).val ∈ σ ↔ (M.op (wnuOp m) (args c)).val ∈ σ :=
      (Quotient.exact <| hmk_op (w₁ := args b) (w₂ := args c) fun i => (eq_or_ne i k₁).elim
        (fun h => h ▸ hbc) fun h => by simp only [args, Function.update_of_ne h])
        0 (.var 0) finZeroElim
    have h1 (y : {b | (z₀, b) ∈ δ}) : ((M.op (wnuOp m) (args y)).val.1, c.val) ∈ σ := by
      have eq : (fun i => (base i).val.1) = _ := Function.comp_update (fun p : δ => p.val.1) _ k₂ _
      simpa only [args, hupd_op, eq, Function.comp_def, diag, Function.update_comm hk_ne,
        Function.update_eq_self] using hdis (hδ.1.symm c.property) k₂
    have h2 (y : {b | (z₀, b) ∈ δ}) : ((M.op (wnuOp m) (args y)).val.2, y.val) ∈ σ := by
      have eq : (fun i => (base i).val.2) = fun _ => z₀ :=
        (Function.comp_update (fun p : δ => p.val.2) _ k₂ _).trans (Function.update_eq_self ..)
      simpa only [args, hupd_op, eq] using hdis (hδ.1.symm y.property) k₁
    exact Quotient.sound <| hσ.1.trans (hσ.1.symm (h2 b)) <| hσ.1.trans
      (hσ.1.symm (hsame.mpr (hσ.1.trans (h1 c) (hσ.1.symm (h2 c))))) (h1 b)
  let e : Quotient hσS.setoid ≃ Quotient hΘ.setoid := Equiv.ofBijective fz ⟨hinj, fun g =>
    Quotient.inductionOn g fun p =>
      let ⟨b, hb, eq⟩ := hz₀ p.val.1 trivial ⟨p.val.2, p.property, rfl⟩
      ⟨Quotient.mk hσS.setoid ⟨b, hb⟩, eq⟩⟩
  have he0 : e 0 = mk (diag z₀) := congrArg e h0
  refine ⟨Quotient hσS.setoid, inferInstance, inferInstance, fun p => e.symm (mk p), fun u => ?_,
    fun p => (e.symm_apply_eq.trans (Iff.of_eq (congrArg (mk p = ·) he0))).trans
      ⟨fun h => (Quotient.exact h 0 (.var 0) finZeroElim).mpr (hσ.1.refl z₀), fun h =>
        (hΘ_sat (p := p) (q := diag p.val.1) (hσ.1.refl p.val.1) (hσ.1.symm h)).trans
          (hmk_diag p.val.1 z₀)⟩,
    fun _ _ h1 h2 => congrArg e.symm (hΘ_sat h1 h2)⟩
  choose r hr using fun i => Quotient.exists_rep (e.symm (mk (u i)))
  exact e.symm_apply_eq.mpr <| (hmk_op fun i =>
      (e.apply_symm_apply _).symm.trans (congrArg e (hr i).symm)).trans <| by
    rw [show (fun i => e.symm (mk (u i))) = _ from (funext hr).symm, ← hag, hσS.quotAlg_op_mk]
    exact congrArg mk (Subtype.ext (Prod.ext (A.op_idem (wnuOp m) z₀) rfl))

/-- Relational composition `δ₁.comp δ₂` of two monolith bridges across an abelian unique congruence
cover `(σ₂, σ₂star)` in a special-WNU algebra `B` is again a monolith bridge. -/
theorem IsMonolithBridge.comp_of_isAbelianOver {m : ℕ} [NeZero m]
    {α β γ : Type*}
    {A : IdemAlg (wnuSig m) α} {B : IdemAlg (wnuSig m) β} {C : IdemAlg (wnuSig m) γ}
    (hwB : B.IsSpecialWNUTerm (wnuTerm m))
    {σ₁ σ₁star : SetRel α α} {σ₂ σ₂star : SetRel β β} {σ₃ σ₃star : SetRel γ γ}
    (hσ₂ : B.IsCong σ₂)
    (hc₂ : B.IsCong σ₂star ∧ σ₂ ⊂ σ₂star ∧ ∀ θ, B.IsCong θ → σ₂ ⊂ θ → σ₂star ⊆ θ)
    (hab : IsAbelianOver B σ₂star σ₂)
    (hσ₃star : C.IsCong σ₃star)
    {δ₁ : SetRel (α × α) (β × β)} {δ₂ : SetRel (β × β) (γ × γ)}
    (hδ₁ : IsMonolithBridge A B σ₁ σ₁star σ₂ σ₂star δ₁)
    (hδ₂ : IsMonolithBridge B C σ₂ σ₂star σ₃ σ₃star δ₂) :
    IsMonolithBridge A C σ₁ σ₁star σ₃ σ₃star (δ₁.comp δ₂) := by
  have hS := bridgeLeftSlice_isMonolithSlice hσ₂ hc₂.1 hc₂.2.1.subset hσ₃star hδ₂
  have hsub : σ₂star ⊆ bridgeLeftSlice σ₂star σ₃star δ₂ :=
    hS.subset_of_termCondition hwB hσ₂ hc₂ (termCondition_mono hab Set.Subset.rfl hS.subset)
  obtain ⟨a₁, a₂, b₁, b₂, h₁, ha₁, ha₂, hb₁, hb₂⟩ := hδ₁.monolith_pair
  obtain ⟨_, c₁, c₂, h₂, hc₁⟩ := hsub hb₁
  let hpair : ((a₁, a₂), (c₁, c₂)) ∈ δ₁.comp δ₂ := ⟨(b₁, b₂), h₁, h₂⟩
  exact
    { toIsCongBridge := hδ₁.toIsCongBridge.comp hσ₂.1.refl hδ₂.toIsCongBridge
        ⟨a₁, a₂, c₁, c₂, hpair, ha₂⟩
      diag_proj := fun x₁ x₂ z₁ z₂ ⟨⟨y₁, y₂⟩, hy₁, hy₂⟩ =>
        ⟨(y₁, y₁), hδ₁.diag_proj x₁ x₂ y₁ y₂ hy₁, hδ₂.diag_proj y₁ y₂ z₁ z₂ hy₂⟩
      monolith_pair := ⟨a₁, a₂, c₁, c₂, hpair, ha₁, ha₂, hc₁,
        fun hc => hb₂ ((hδ₂.mem_iff b₁ b₂ c₁ c₂ h₂).mpr hc)⟩ }

/-- A monolith bridge between unique congruence covers `(σ₁, σ₁star)` and `(σ₂, σ₂star)` in
special-WNU algebras preserves and reflects `IsAbelianOver`. -/
theorem isAbelianOver_iff_of_isMonolithBridge {m : ℕ} [NeZero m]
    {α β : Type*}
    {A : IdemAlg (wnuSig m) α} {B : IdemAlg (wnuSig m) β}
    (hwA : A.IsSpecialWNUTerm (wnuTerm m)) (hwB : B.IsSpecialWNUTerm (wnuTerm m))
    {σ₁ σ₁star : SetRel α α} {σ₂ σ₂star : SetRel β β}
    (hσ₁ : A.IsCong σ₁) (hσ₂ : B.IsCong σ₂)
    (hc₁ : A.IsCong σ₁star ∧ σ₁ ⊂ σ₁star ∧ ∀ θ, A.IsCong θ → σ₁ ⊂ θ → σ₁star ⊆ θ)
    (hc₂ : B.IsCong σ₂star ∧ σ₂ ⊂ σ₂star ∧ ∀ θ, B.IsCong θ → σ₂ ⊂ θ → σ₂star ⊆ θ)
    {δ : SetRel (α × α) (β × β)} (hδ : IsMonolithBridge A B σ₁ σ₁star σ₂ σ₂star δ) :
    IsAbelianOver A σ₁star σ₁ ↔ IsAbelianOver B σ₂star σ₂ :=
  ⟨isAbelianOver_of_isMonolithBridge hwB hσ₂ hc₁.1 hc₂ hδ,
    isAbelianOver_of_isMonolithBridge hwA hσ₁ hc₂.1 hc₁ hδ.symm⟩

/-- Every critical relation `R` rectangular at every coordinate over finite special-WNU algebras is
either empty-indexed, a binary `wnuSig m` quotient-isomorphism graph on two distinct coordinates
covering `ι`, or has an abelian unique congruence cover above every `conAt R i`. -/
theorem isCriticalRel_isRectangularAt_binary_or_abelianMonolith {m : ℕ} [NeZero m]
    {ι : Type u} [DecidableEq ι] {α : ι → Type v} [∀ i, Finite (α i)]
    (A : ∀ i, IdemAlg (wnuSig m) (α i))
    (hw : ∀ i, (A i).IsSpecialWNUTerm (wnuTerm m))
    {R : Set (∀ i, α i)} (hcrit : IsCriticalRel A R) (hrect : ∀ i : ι, IsRectangularAt R i) :
    IsEmpty ι ∨
    (∃ (i₀ j₀ : ι) (hσ₀ : (A i₀).IsCong (conAt R i₀)) (hσ₁ : (A j₀).IsCong (conAt R j₀))
      (e : Quotient hσ₀.setoid ≃ Quotient hσ₁.setoid),
      i₀ ≠ j₀ ∧ (∀ k : ι, k = i₀ ∨ k = j₀) ∧
      (∀ x : Fin m → Quotient hσ₀.setoid,
        e (hσ₀.quotAlg.op (wnuOp m) x) = hσ₁.quotAlg.op (wnuOp m) (e ∘ x)) ∧
      ∀ t, t ∈ R ↔ Quotient.mk hσ₁.setoid (t j₀) = e (Quotient.mk hσ₀.setoid (t i₀))) ∨
    (∀ i : ι, ∃ σstar : SetRel (α i) (α i),
      (A i).IsCong σstar ∧ conAt R i ⊂ σstar ∧
      (∀ θ, (A i).IsCong θ → conAt R i ⊂ θ → σstar ⊆ θ) ∧
      IsAbelianOver (A i) σstar (conAt R i)) := by
  by_cases hemp : IsEmpty ι
  · exact .inl hemp
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hemp
    by_cases htwo : ∃ j₀ : ι, j₀ ≠ i₀
    · obtain ⟨j₀, hji⟩ := htwo
      have hij : i₀ ≠ j₀ := hji.symm
      by_cases hthree : ∃ k₀ : ι, k₀ ≠ i₀ ∧ k₀ ≠ j₀
      · obtain ⟨k₀, hki, hkj⟩ := hthree
        refine .inr (.inr fun i => ?_)
        by_cases hi₀ : i = i₀
        · subst hi₀
          exact criticalRel_isAbelianOver_of_three_coords A hcrit hij hki.symm hkj.symm
            (hw i) (hrect i) (hrect j₀) (hrect k₀)
        · by_cases hj₀ : i = j₀
          · subst hj₀
            exact criticalRel_isAbelianOver_of_three_coords A hcrit hji hkj.symm hki.symm
              (hw i) (hrect i) (hrect i₀) (hrect k₀)
          · exact criticalRel_isAbelianOver_of_three_coords A hcrit hi₀ hj₀ hij
              (hw i) (hrect i) (hrect i₀) (hrect j₀)
      · have hcov (k : ι) : k = i₀ ∨ k = j₀ := by
          by_contra hk
          exact hthree ⟨k, fun h => hk (.inl h), fun h => hk (.inr h)⟩
        obtain ⟨hσ₀, hσ₁, e, hhom, hgraph⟩ :=
          isCriticalRel_binary_quot_equiv A hcrit hij hcov (hrect i₀) (hrect j₀)
        exact .inr (.inl ⟨i₀, j₀, hσ₀, hσ₁, e, hij, hcov, hhom, hgraph⟩)
    · exfalso
      refine hcrit.2.1.2.1 (Set.eq_univ_of_forall fun u => ?_)
      obtain ⟨t, ht, hti⟩ := hcrit.1 i₀ (u i₀)
      have hut : u = t := funext fun k => by
        have hk : k = i₀ := not_not.mp (not_exists.mp htwo k)
        subst hk
        exact hti.symm
      exact hut ▸ ht

end

/-! ### Non-vacuity and boundary witnesses -/

/-- Separation witness for `IsAbelianOver`: the ternary-sum algebra on `ZMod 2` is abelian over
`SetRel.id`, whereas the Boolean meet-semilattice `(Bool, &&)` fails `IsAbelianOver` over
`SetRel.id`. -/
private example :
    let Z2 : IdemAlg (wnuSig 3) (ZMod 2) :=
      wnuAlg 3 (fun x => ∑ k : Fin 3, x k) fun a => by fin_cases a <;> rfl
    let B : IdemAlg (wnuSig 2) Bool :=
      wnuAlg 2 (fun x => x 0 && x 1) Bool.and_self
    IsAbelianOver Z2 Set.univ SetRel.id ∧ ¬ IsAbelianOver B Set.univ SetRel.id := by
  intro Z2 B
  have hZ2_sub : ∀ {κ : Type} (t : (wnuSig 3).toLanguage.Term κ) (u v u' v' : κ → ZMod 2),
      (∀ i, u i + v i = u' i + v' i) →
      Z2.eval t u + Z2.eval t v = Z2.eval t u' + Z2.eval t v' := by
    intro κ t
    induction t with
    | var i => exact fun _ _ _ _ h => h i
    | @func l f ts ih =>
      rcases f with ⟨rfl⟩
      intro u v u' v' h
      simp only [eval, FirstOrder.Language.Term.realize_func, funMap_toStructure,
        show PLift.up rfl = wnuOp 3 from rfl, Z2, wnuAlg_op, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => ih k u v u' v' h
  refine ⟨fun n t a b x y _ _ h => ?_, fun hab => ?_⟩
  · have heq := hZ2_sub t (Fin.cons a x) (Fin.cons a y) (Fin.cons b x) (Fin.cons b y)
      fun i : Fin (n + 1) => by
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        exact (by decide : ∀ p q : ZMod 2, p + p = q + q) a b
      | succ j => simp only [Fin.cons_succ]
    have h0 : Z2.eval t (Fin.cons a x) = Z2.eval t (Fin.cons a y) := h
    rw [h0] at heq
    exact (by decide : ∀ p q r : ZMod 2, p + p = q + r → q = r) _ _ _ heq
  · have h := hab 1 (wnuTerm 2) false true ![false] ![true] trivial (fun _ => trivial) rfl
    exact Bool.noConfusion (SetRel.mem_id.mp h)

/-- Non-vacuity witness for `IsMonolithBridge` and `IsMonolithBridge.symm`: the identity bridge on
the ternary-sum `ZMod 2` algebra is a monolith bridge between `SetRel.id` and `Set.univ`, and so is
its inverse. -/
private example :
    let Z2 : IdemAlg (wnuSig 3) (ZMod 2) :=
      wnuAlg 3 (fun x => ∑ k : Fin 3, x k) fun a => by fin_cases a <;> rfl
    let δ : SetRel (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) := SetRel.id
    IsMonolithBridge Z2 Z2 SetRel.id Set.univ SetRel.id Set.univ δ ∧
      IsMonolithBridge Z2 Z2 SetRel.id Set.univ SetRel.id Set.univ δ.inv := by
  intro Z2 δ
  have hδ : IsMonolithBridge Z2 Z2 SetRel.id Set.univ SetRel.id Set.univ δ :=
    { isSubalg := (isCong_id (Z2.prod Z2)).2
      saturated := fun _ _ _ _ _ _ _ _ h h1 h2 h3 h4 =>
        SetRel.mem_id.mp h1 ▸ SetRel.mem_id.mp h2 ▸
          SetRel.mem_id.mp h3 ▸ SetRel.mem_id.mp h4 ▸ h
      mem_iff := fun a₁ a₂ b₁ b₂ h => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SetRel.mem_id.mp h)
        exact Iff.rfl
      diag_left := fun a => ⟨a, rfl⟩
      diag_right := fun b => ⟨b, rfl⟩
      swap := fun _ _ _ _ h => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SetRel.mem_id.mp h)
        rfl
      nontrivial := ⟨0, 1, 0, 1, rfl, fun h => (by decide : (0 : ZMod 2) ≠ 1) (SetRel.mem_id.mp h)⟩
      diag_proj := fun _ _ _ _ h => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SetRel.mem_id.mp h)
        rfl
      monolith_pair := ⟨0, 1, 0, 1, rfl, trivial,
        fun h => (by decide : (0 : ZMod 2) ≠ 1) (SetRel.mem_id.mp h), trivial,
        fun h => (by decide : (0 : ZMod 2) ≠ 1) (SetRel.mem_id.mp h)⟩ }
  exact ⟨hδ, hδ.symm⟩

/-- Boundary witness: `IsCongBridge` alone does not imply `IsMonolithBridge.diag_proj` — the
swapped-pair bridge `{((a₁, a₂), (a₂, a₁))}` on `ZMod 2` fails `diag_proj` at `((0, 1), (1, 0))`. -/
private example :
    let Z2 : IdemAlg (wnuSig 3) (ZMod 2) :=
      wnuAlg 3 (fun x => ∑ k : Fin 3, x k) fun a => by fin_cases a <;> rfl
    let δ : SetRel (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) := {p | p.1.1 = p.2.2 ∧ p.1.2 = p.2.1}
    IsCongBridge Z2 Z2 SetRel.id SetRel.id δ ∧
      ¬ ∀ a₁ a₂ b₁ b₂, ((a₁, a₂), (b₁, b₂)) ∈ δ → ((a₁, a₁), (b₁, b₁)) ∈ δ := by
  intro Z2 δ
  refine ⟨
    { isSubalg := fun _ f _ hx =>
        ⟨congrArg (Z2.op f) (funext fun k => (hx k).1),
          congrArg (Z2.op f) (funext fun k => (hx k).2)⟩
      saturated := fun _ _ _ _ _ _ _ _ h h1 h2 h3 h4 =>
        SetRel.mem_id.mp h1 ▸ SetRel.mem_id.mp h2 ▸
          SetRel.mem_id.mp h3 ▸ SetRel.mem_id.mp h4 ▸ h
      mem_iff := fun _ _ _ _ ⟨h1, h2⟩ => by
        have h1' : _ = _ := h1
        have h2' : _ = _ := h2
        dsimp only at h1' h2'
        rw [SetRel.mem_id, SetRel.mem_id, h1', h2', eq_comm]
      diag_left := fun a => ⟨a, rfl, rfl⟩
      diag_right := fun b => ⟨b, rfl, rfl⟩
      swap := fun _ _ _ _ ⟨h1, h2⟩ => ⟨h2, h1⟩
      nontrivial := ⟨0, 1, 1, 0, ⟨rfl, rfl⟩,
        fun h => (by decide : (0 : ZMod 2) ≠ 1) (SetRel.mem_id.mp h)⟩ },
    fun h => (by decide : (0 : ZMod 2) ≠ 1) (h 0 1 1 0 ⟨rfl, rfl⟩).1⟩

/-- Boundary witness: on the empty index type `Empty` (even at `m = 1`), `R = ∅` is critical and
rectangular at every coordinate, hitting the `IsEmpty ι` branch of
`isCriticalRel_isRectangularAt_binary_or_abelianMonolith`. -/
private example :
    let α : Empty → Type := Empty.elim
    let A : ∀ i, IdemAlg (wnuSig 1) (α i) := fun i => i.elim
    let R : Set (∀ i, α i) := ∅
    IsCriticalRel A R ∧ (∀ i, IsRectangularAt R i) ∧ IsEmpty Empty := by
  intro α A R
  let t₀ : ∀ i : Empty, α i := isEmptyElim
  exact ⟨⟨isEmptyElim,
      ⟨fun _ f _ hx => by rcases f with ⟨rfl⟩; exact (hx 0).elim,
        fun hU => Set.notMem_empty t₀ (Set.eq_univ_iff_forall.mp hU t₀),
        fun S T _ _ hST => by
          by_cases hS : t₀ ∈ S
          · exact .inr (Set.ext fun t => ⟨False.elim, fun ht =>
              Set.notMem_empty t₀ ((Set.ext_iff.mp hST t₀).mpr
                ⟨hS, (funext isEmptyElim : t = t₀) ▸ ht⟩)⟩)
          · exact .inl (Set.ext fun t => ⟨False.elim, fun ht =>
              hS ((funext isEmptyElim : t = t₀) ▸ ht)⟩)⟩,
      isEmptyElim⟩,
    isEmptyElim, inferInstance⟩

end Cslib.Logic.Polymorphism.IdemAlg
