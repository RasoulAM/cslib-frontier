/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.ModelTheory.Substructures

/-!
# General Idempotent Algebras, Terms, Taylor Terms, and Projection Quotients

This module formalizes general finite-arity idempotent algebras (`IdemAlg`) over an arbitrary
positive-arity algebraic signature (`AlgSig`, wrapping Mathlib's `FirstOrder.Language.{w, 0}` with
no relation symbols and no nullary symbols), reusing `FirstOrder.Language.Term`,
`FirstOrder.Language.Term.subst`, `FirstOrder.Language.Functions.term`,
`FirstOrder.Language.Term.realize`, and `FirstOrder.Language.Substructure.closure`. On top of those
primitives it provides star-composition (`IdemAlg.star`, `IdemAlg.starFold`, `IdemAlg.starPow`),
subalgebras and generated subalgebras (`IdemAlg.IsSubalg`, `IdemAlg.IsSubalg.subtypeAlg`,
`IdemAlg.Subgen`), finite and indexed direct products (`IdemAlg.prod`, `IdemAlg.pi`, `IdemAlg.pow`),
Taylor terms (`IdemAlg.IsTaylorTerm`, `IdemAlg.HasTaylorTerm`), and 2-element projection quotients
of finite subpowers (`AlgProjQuotient`).

## Implementation note: bundled `IdemAlg` vs. `FirstOrder.Language.Structure`

`IdemAlg` stays bundled rather than taking `FirstOrder.Language.Structure` directly as a typeclass
for three reasons: (1) distinct algebras frequently share the same carrier (for example, `semilat`
and `proj` on `Bool` below); (2) finite products and powers `A.prod B`, `IdemAlg.pi F`, and
`A.pow n` are formed without introducing typeclass diamonds on product or function types; and
(3) Mathlib's `FirstOrder.Language.Structure` has no global `Prod` or `Pi` instances. Each
`A : IdemAlg sig α` converts to a structure via the plain (non-instance) definition `A.toStructure`,
so term evaluation (`IdemAlg.eval`) delegates directly to `FirstOrder.Language.Term.realize` (and
its lemmas `realize_var`, `realize_func`, `realize_subst`, `realize_function_term`) and generated
subalgebras (`IdemAlg.Subgen`) delegate directly to `FirstOrder.Language.Substructure.closure`.

The basic universal-algebraic constructions follow Chapter II of
[Burris and Sankappanavar][BurrisSankappanavar1981] and Section 1.2 of
[Barto and Kozik][BartoKozik2012]; Taylor terms and 2-element projection quotients follow
[Barto and Kozik][BartoKozik2012] Section 1.3 (Definition 1.1 and Theorem 1.2, p. 5) and
[Bodirsky][Bodirsky2026] Sections 42.3 and 49.5 (cf.
[Barto, Krokhin, and Willard][BartoKrokhinWillard2017] Section 4.4 Definition 39).

## Main definitions

* `Cslib.Logic.Polymorphism.AlgSig`: positive-arity algebraic signature wrapping
  `FirstOrder.Language.{w, 0}` with `isAlgebraic` and `noNullary`.
* `Cslib.Logic.Polymorphism.IdemAlg`: bundled idempotent algebra over `sig`, with
  `IdemAlg.toStructure`, term evaluation `IdemAlg.eval` (reusing
  `FirstOrder.Language.Term.realize`), and products `IdemAlg.prod`, `IdemAlg.pi`, `IdemAlg.pow`.
* `Cslib.Logic.Polymorphism.IdemAlg.star`, `Cslib.Logic.Polymorphism.IdemAlg.starFold`,
  `Cslib.Logic.Polymorphism.IdemAlg.starPow`: star-composition, right-nested list star-fold, and
  iterated star-power of `FirstOrder.Language.Term`s (with arities `starFoldArity`,
  `starPowArity`).
* `Cslib.Logic.Polymorphism.IdemAlg.IsSubalg`, `Cslib.Logic.Polymorphism.IdemAlg.Subgen`:
  subuniverses, induced subtype algebras, and generated subalgebras (via
  `FirstOrder.Language.Substructure.closure`).
* `Cslib.Logic.Polymorphism.IdemAlg.IsTaylorTerm`, `Cslib.Logic.Polymorphism.IdemAlg.HasTaylorTerm`:
  Taylor terms for idempotent algebras.
* `Cslib.Logic.Polymorphism.AlgProjQuotient`: surjective 2-element projection quotient of a finite
  subpower of an idempotent algebra.

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.map_eval`: every algebra homomorphism commutes with term
  evaluation.
* `Cslib.Logic.Polymorphism.IdemAlg.equiv_symm_hom`: the inverse of a bijective algebra
  homomorphism is an algebra homomorphism.
* `Cslib.Logic.Polymorphism.IdemAlg.eval_star`: evaluation law for star-composition of terms.
* `Cslib.Logic.Polymorphism.IdemAlg.HasTaylorTerm.of_prod_left`,
  `Cslib.Logic.Polymorphism.IdemAlg.HasTaylorTerm.of_prod_right`,
  `Cslib.Logic.Polymorphism.IdemAlg.HasTaylorTerm.subtype`,
  `Cslib.Logic.Polymorphism.IdemAlg.HasTaylorTerm.pow`,
  `Cslib.Logic.Polymorphism.IdemAlg.HasTaylorTerm.prod`,
  `Cslib.Logic.Polymorphism.IdemAlg.HasTaylorTerm.pi`: projection, subalgebra, and finite-product
  preservation of Taylor terms.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
* [M. Bodirsky, *Graph Homomorphisms and Universal Algebra*][Bodirsky2026]
* [S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*][BurrisSankappanavar1981]
-/

public section

namespace Cslib.Logic.Polymorphism

open FirstOrder.Language

universe u v w

/-! ### Signatures and idempotent algebras -/

/-- An algebraic signature of positive finite arities, wrapping Mathlib's
`FirstOrder.Language.{w, 0}` with no relation symbols and no nullary symbols
[Burris and Sankappanavar][BurrisSankappanavar1981], Chapter II. -/
structure AlgSig : Type (w + 1) where
  /-- Underlying first-order language of operation symbols. -/
  toLanguage : FirstOrder.Language.{w, 0}
  /-- No relation symbols. -/
  isAlgebraic : toLanguage.IsAlgebraic
  /-- No nullary (constant) operation symbols. -/
  noNullary : IsEmpty (toLanguage.Functions 0)

/-- A bundled idempotent algebra of signature `sig` on carrier `α`: every basic operation `f`
satisfies `op f (a, …, a) = a` [Burris and Sankappanavar][BurrisSankappanavar1981],
[Barto and Kozik][BartoKozik2012]. -/
@[ext]
structure IdemAlg (sig : AlgSig.{w}) (α : Type u) where
  /-- Interpretation of each `n`-ary operation symbol `f : sig.toLanguage.Functions n`. -/
  op : ∀ {n : ℕ}, sig.toLanguage.Functions n → (Fin n → α) → α
  /-- Idempotency: `op f (a, …, a) = a`. -/
  op_idem : ∀ {n : ℕ} (f : sig.toLanguage.Functions n) (a : α), op f (fun _ => a) = a

namespace IdemAlg

/-- View a bundled `IdemAlg` as a `FirstOrder.Language.Structure` on `α` (not registered as a
global instance, so multiple algebras on the same carrier coexist without typeclass diamonds). -/
@[expose, instance_reducible] def toStructure {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) :
    sig.toLanguage.Structure α where
  funMap := A.op
  RelMap {n} r _ := (sig.isAlgebraic n).elim r

@[simp]
theorem funMap_toStructure {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α)
    {n : ℕ} (f : sig.toLanguage.Functions n) (x : Fin n → α) :
    @Structure.funMap sig.toLanguage α A.toStructure n f x = A.op f x := rfl

/-- Evaluate a formal `sig.toLanguage.Term` in `A` via `FirstOrder.Language.Term.realize` at
`A.toStructure`. -/
abbrev eval {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) {ι : Type*}
    (t : sig.toLanguage.Term ι) (x : ι → α) : α :=
  @Term.realize sig.toLanguage α A.toStructure ι x t

/-- Direct product of two idempotent algebras over a common signature. -/
@[expose] def prod {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    (A : IdemAlg sig α) (B : IdemAlg sig β) : IdemAlg sig (α × β) where
  op f x := (A.op f (Prod.fst ∘ x), B.op f (Prod.snd ∘ x))
  op_idem f p := Prod.ext (A.op_idem f p.1) (B.op_idem f p.2)

@[simp]
theorem prod_op {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    (A : IdemAlg sig α) (B : IdemAlg sig β) {n : ℕ} (f : sig.toLanguage.Functions n)
    (x : Fin n → α × β) :
    (A.prod B).op f x = (A.op f (Prod.fst ∘ x), B.op f (Prod.snd ∘ x)) := rfl

/-- Indexed direct product of a family of idempotent algebras over a common signature. -/
@[expose] def pi {sig : AlgSig.{w}} {ι : Type u} {β : ι → Type v}
    (F : ∀ i, IdemAlg sig (β i)) : IdemAlg sig (∀ i, β i) where
  op f x i := (F i).op f (fun j => x j i)
  op_idem f x := funext fun i => (F i).op_idem f (x i)

@[simp]
theorem pi_op {sig : AlgSig.{w}} {ι : Type u} {β : ι → Type v}
    (F : ∀ i, IdemAlg sig (β i)) {n : ℕ} (f : sig.toLanguage.Functions n)
    (x : Fin n → ∀ i, β i) (i : ι) :
    (IdemAlg.pi F).op f x i = (F i).op f (fun j => x j i) := rfl

/-- Updating coordinate `i` of `(IdemAlg.pi F).op f x` with `(F i).op f y` equals applying `f`
coordinatewise to the updated tuples. -/
theorem update_pi_op {sig : AlgSig.{w}} {ι : Type u} [DecidableEq ι] {β : ι → Type v}
    (F : ∀ i, IdemAlg sig (β i)) {n : ℕ} (f : sig.toLanguage.Functions n)
    (x : Fin n → ∀ i, β i) (i : ι) (y : Fin n → β i) :
    Function.update ((IdemAlg.pi F).op f x) i ((F i).op f y) =
      (IdemAlg.pi F).op f (fun k => Function.update (x k) i (y k)) := by
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp only [Function.update_self, pi_op]
  · simp only [Function.update_of_ne hj, pi_op]

/-- `n`-th direct power `A^n` on `Fin n → α`. -/
abbrev pow {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) (n : ℕ) :
    IdemAlg sig (Fin n → α) :=
  IdemAlg.pi (fun _ : Fin n => A)

/-! ### Term evaluation and star-composition combinators -/

/-- Every formal term is idempotent in every `IdemAlg`. -/
@[simp]
theorem eval_const {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) {ι : Type*}
    (t : sig.toLanguage.Term ι) (a : α) :
    A.eval t (fun _ => a) = a := by
  induction t with
  | var _ => rfl
  | func f _ ih => simp only [Term.realize_func, funMap_toStructure, ih, A.op_idem]

/-- Every formal term `t : sig.toLanguage.Term (Fin k)` over an `AlgSig` has positive arity. -/
theorem term_arity_pos {sig : AlgSig} {k : ℕ} (t : sig.toLanguage.Term (Fin k)) : 0 < k := by
  induction t with
  | var i => exact Nat.zero_lt_of_lt i.isLt
  | @func l f _ ih =>
    cases l with
    | zero => exact sig.noNullary.elim f
    | succ _ => exact ih ⟨0, Nat.zero_lt_succ _⟩

theorem eval_prod {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    (A : IdemAlg sig α) (B : IdemAlg sig β) {ι : Type*} (t : sig.toLanguage.Term ι)
    (x : ι → α × β) :
    (A.prod B).eval t x = (A.eval t (Prod.fst ∘ x), B.eval t (Prod.snd ∘ x)) := by
  induction t with
  | var _ => rfl
  | func f _ ih =>
    simp only [Term.realize_func, funMap_toStructure, prod_op]
    exact Prod.ext
      (congrArg (A.op f) (funext fun j => congrArg Prod.fst (ih j)))
      (congrArg (B.op f) (funext fun j => congrArg Prod.snd (ih j)))

theorem eval_pi {sig : AlgSig.{w}} {ι : Type u} {β : ι → Type v}
    (F : ∀ i, IdemAlg sig (β i)) {κ : Type*} (t : sig.toLanguage.Term κ)
    (x : κ → ∀ i, β i) (i : ι) :
    (IdemAlg.pi F).eval t x i = (F i).eval t (fun j => x j i) := by
  induction t with
  | var _ => rfl
  | func _ _ ih =>
    simp only [Term.realize_func, funMap_toStructure, pi_op]
    congr 1; funext j; exact ih j

/-- Every homomorphism between `IdemAlg`s commutes with evaluation of every formal term,
delegating to `FirstOrder.Language.HomClass.realize_term`. -/
theorem map_eval {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    {A : IdemAlg sig α} {B : IdemAlg sig β} (g : α → β)
    (hg : ∀ {n : ℕ} (f : sig.toLanguage.Functions n) (x : Fin n → α),
      g (A.op f x) = B.op f (g ∘ x))
    {ι : Type*} (t : sig.toLanguage.Term ι) (x : ι → α) :
    g (A.eval t x) = B.eval t (g ∘ x) :=
  let : sig.toLanguage.Structure α := A.toStructure
  let : sig.toLanguage.Structure β := B.toStructure
  (HomClass.realize_term (F := sig.toLanguage.Hom α β)
    ⟨g, hg, fun {n} r => (sig.isAlgebraic n).elim r⟩).symm

/-- The inverse of a bijective algebra homomorphism is an algebra homomorphism. -/
theorem equiv_symm_hom {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    {A : IdemAlg sig α} {B : IdemAlg sig β} (e : α ≃ β)
    (he : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → α),
      e (A.op g x) = B.op g (e ∘ x))
    {n : ℕ} (g : sig.toLanguage.Functions n) (y : Fin n → β) :
    e.symm (B.op g y) = A.op g (e.symm ∘ y) :=
  e.injective <| by
    rw [e.apply_symm_apply, he]
    exact congrArg (B.op g) (funext fun i => (e.apply_symm_apply (y i)).symm)

/-- Evaluating a ternary term substituted with `![v₀, v₁, v₂]` at `x` applies `A.eval t` to the
triple of evaluated subterms `![A.eval v₀ x, A.eval v₁ x, A.eval v₂ x]`. -/
theorem eval_subst_vec3 {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) {κ : Type*}
    (t : sig.toLanguage.Term (Fin 3)) (v₀ v₁ v₂ : sig.toLanguage.Term κ) (x : κ → α) :
    A.eval (t.subst ![v₀, v₁, v₂]) x = A.eval t ![A.eval v₀ x, A.eval v₁ x, A.eval v₂ x] :=
  let _ := A.toStructure
  (Term.realize_subst ..).trans <|
    congrArg (A.eval t) (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (·.elim0)))))

/-- Star-composition `s * t` of an `m`-ary term `s` and an `n`-ary term `t`, yielding an
`(m * n)`-ary term `(s * t)(x_{a,b}) = s(t(x_{0,·}), …, t(x_{m-1,·}))` indexed via
`finProdFinEquiv` [Barto and Kozik][BartoKozik2012], Section 1.2 (p. 4) and Section 2.2
Proposition 2.4. -/
@[expose] def star {sig : AlgSig.{w}} {m n : ℕ}
    (s : sig.toLanguage.Term (Fin m)) (t : sig.toLanguage.Term (Fin n)) :
    sig.toLanguage.Term (Fin (m * n)) :=
  s.subst fun a => t.subst fun b => .var (finProdFinEquiv (a, b))

/-- Evaluating the star-composition `star s t` in `A` applies `s` to the evaluations of `t` on
each `n`-tuple `fun b => x (finProdFinEquiv (a, b))` for `a : Fin m`. -/
theorem eval_star {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) {m n : ℕ}
    (s : sig.toLanguage.Term (Fin m)) (t : sig.toLanguage.Term (Fin n)) (x : Fin (m * n) → α) :
    A.eval (star s t) x =
      A.eval s (fun a => A.eval t (fun b => x (finProdFinEquiv (a, b)))) := by
  simp only [star, Term.realize_subst, Term.realize_var]

/-- Arity of the right-nested star-fold of a list of `k`-ary terms. -/
@[expose] def starFoldArity {sig : AlgSig.{w}} {k : ℕ} :
    List (sig.toLanguage.Term (Fin k)) → ℕ
  | [] => 1
  | _ :: ps => k * starFoldArity ps

/-- Right-nested star-composition of a list of `k`-ary terms. -/
@[expose] def starFold {sig : AlgSig.{w}} {k : ℕ} :
    (l : List (sig.toLanguage.Term (Fin k))) → sig.toLanguage.Term (Fin (starFoldArity l))
  | [] => .var ⟨0, Nat.zero_lt_one⟩
  | p :: ps => star p (starFold ps)

/-- Evaluation law for a `cons` node of `starFold`. -/
theorem eval_starFold_cons {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) {k : ℕ}
    (p : sig.toLanguage.Term (Fin k)) (ps : List (sig.toLanguage.Term (Fin k)))
    (x : Fin (starFoldArity (p :: ps)) → α) :
    A.eval (starFold (p :: ps)) x =
      A.eval p (fun a => A.eval (starFold ps) (fun b => x (finProdFinEquiv (a, b)))) :=
  eval_star A p (starFold ps) x

/-- Arity of the `n`-fold star-power of a `k`-ary term. -/
@[expose] def starPowArity (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => k * starPowArity k n

/-- For `2 ≤ k` and `1 ≤ n`, the star-power arity `starPowArity k n` is at least `2`. -/
theorem two_le_starPowArity {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    2 ≤ starPowArity k n := by
  induction n with
  | zero => exact absurd hn (Nat.not_succ_le_zero 0)
  | succ m ih =>
    cases m with
    | zero => exact hk.trans_eq (Nat.mul_one k).symm
    | succ m =>
      exact (ih (Nat.succ_pos m)).trans
        (Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hk))

/-- `n`-fold star-power of a `k`-ary term `t`. -/
@[expose] def starPow {sig : AlgSig.{w}} {k : ℕ} (t : sig.toLanguage.Term (Fin k)) :
    (n : ℕ) → sig.toLanguage.Term (Fin (starPowArity k n))
  | 0 => .var ⟨0, Nat.zero_lt_one⟩
  | n + 1 => star t (starPow t n)

/-- Evaluation law for a successor `starPow`. -/
theorem eval_starPow_succ {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) {k : ℕ}
    (t : sig.toLanguage.Term (Fin k)) (n : ℕ) (x : Fin (starPowArity k (n + 1)) → α) :
    A.eval (starPow t (n + 1)) x =
      A.eval t (fun a => A.eval (starPow t n) (fun b => x (finProdFinEquiv (a, b)))) :=
  eval_star A t (starPow t n) x

/-- If a subset property on `α × β` pulls back along slice maps `a ↦ (a, b₀)` and `b ↦ (a₀, b)`
into properties admitting no proper nonempty witness on `α` or `β`, then it admits no proper
nonempty witness on `α × β`. -/
theorem prod_free_of_preimage {α : Type u} {β : Type v}
    {PA : Set α → Prop} {PB : Set β → Prop} {PAB : Set (α × β) → Prop}
    (hA : ∀ S : Set α, S.Nonempty → S ≠ Set.univ → ¬ PA S)
    (hB : ∀ S : Set β, S.Nonempty → S ≠ Set.univ → ¬ PB S)
    (hpreL : ∀ {S : Set (α × β)} (b₀ : β), PAB S → PA ((fun a => (a, b₀)) ⁻¹' S))
    (hpreR : ∀ {S : Set (α × β)} (a₀ : α), PAB S → PB ((fun b => (a₀, b)) ⁻¹' S)) :
    ∀ S : Set (α × β), S.Nonempty → S ≠ Set.univ → ¬ PAB S := by
  rintro S ⟨⟨a₀, b₀⟩, hab₀⟩ hSneU hS
  have hrow : ∀ a : α, (a, b₀) ∈ S := Set.eq_univ_iff_forall.mp <|
    by_contra fun hne => hA _ ⟨a₀, hab₀⟩ hne (hpreL b₀ hS)
  exact hSneU <| Set.eq_univ_of_forall fun ⟨a, b⟩ =>
    Set.eq_univ_iff_forall.mp
      (by_contra fun hne => hB _ ⟨b₀, hrow a⟩ hne (hpreR a hS)) b

/-- If a subset property `P` on `IdemAlg sig` pulls back along every algebra homomorphism, then
having no proper nonempty `P`-witness is preserved under finite indexed direct products
`IdemAlg.pi B`. -/
theorem pi_free_of_hom_preimage {sig : AlgSig.{w}}
    (P : ∀ {γ : Type u}, IdemAlg sig γ → Set γ → Prop)
    (hpre : ∀ {γ δ : Type u} {C : IdemAlg sig γ} {D : IdemAlg sig δ} {T : Set δ} (f : γ → δ),
      (∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → γ),
        f (C.op g x) = D.op g (f ∘ x)) →
      P D T → P C (f ⁻¹' T))
    {r : ℕ} {β : Fin r → Type u} {B : ∀ i, IdemAlg sig (β i)}
    (hB : ∀ i, ∀ S : Set (β i), S.Nonempty → S ≠ Set.univ → ¬ P (B i) S) :
    ∀ S : Set (∀ i, β i), S.Nonempty → S ≠ Set.univ → ¬ P (IdemAlg.pi B) S := by
  induction r with
  | zero =>
    rintro S ⟨x₀, hx₀⟩ hSneU _
    exact hSneU (Set.eq_univ_of_forall fun x => (funext fun i => Fin.elim0 i : x = x₀) ▸ hx₀)
  | succ r ih =>
    rintro S ⟨x₀, hx₀⟩ hSneU hS
    let B' : IdemAlg sig (∀ i : Fin r, β i.succ) := IdemAlg.pi fun i => B i.succ
    let φ : β 0 × (∀ i : Fin r, β i.succ) → (∀ i : Fin (r + 1), β i) :=
      fun p => Fin.cons p.1 p.2
    exact prod_free_of_preimage (PAB := P ((B 0).prod B')) (hB 0) (ih fun i => hB i.succ)
      (fun b₀ hT => hpre (C := B 0) (D := (B 0).prod B') (fun a => (a, b₀))
        (fun _ _ => Prod.ext rfl (B'.op_idem _ b₀).symm) hT)
      (fun a₀ hT => hpre (C := B') (D := (B 0).prod B') (fun b => (a₀, b))
        (fun _ _ => Prod.ext ((B 0).op_idem _ a₀).symm rfl) hT)
      (φ ⁻¹' S)
      ⟨(x₀ 0, Fin.tail x₀), by simpa only [Set.mem_preimage, φ, Fin.cons_self_tail] using hx₀⟩
      (fun hU => hSneU (Set.eq_univ_of_forall fun x => by
        simpa only [Set.mem_preimage, φ, Fin.cons_self_tail] using
          Set.eq_univ_iff_forall.mp hU (x 0, Fin.tail x)))
      (hpre (C := (B 0).prod B') (D := IdemAlg.pi B) φ
        (fun _ _ => funext fun i => Fin.cases rfl (fun _ => rfl) i) hS)

/-! ### Subalgebras and generated subalgebras -/

/-- A subset `S ⊆ α` is a subalgebra (subuniverse) of `A` if it is closed under every basic
operation `A.op f` [Burris and Sankappanavar][BurrisSankappanavar1981],
[Barto and Kozik][BartoKozik2012]. -/
@[expose] def IsSubalg {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) (S : Set α) : Prop :=
  ∀ (n : ℕ) (f : sig.toLanguage.Functions n) (x : Fin n → α), (∀ i, x i ∈ S) → A.op f x ∈ S

theorem IsSubalg.op_mem {sig : AlgSig.{w}} {α : Type u} {A : IdemAlg sig α} {S : Set α}
    (hS : A.IsSubalg S) {n : ℕ} (f : sig.toLanguage.Functions n) (x : Fin n → α)
    (hx : ∀ i, x i ∈ S) : A.op f x ∈ S :=
  hS n f x hx

theorem IsSubalg.eval_mem {sig : AlgSig.{w}} {α : Type u} {A : IdemAlg sig α} {S : Set α}
    (hS : A.IsSubalg S) {ι : Type*} (t : sig.toLanguage.Term ι) {x : ι → α}
    (hx : ∀ i, x i ∈ S) : A.eval t x ∈ S :=
  let : sig.toLanguage.Structure α := A.toStructure
  Term.realize_mem (S := ⟨S, fun {n} => hS n⟩) t x hx

theorem isSubalg_univ {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) :
    A.IsSubalg Set.univ :=
  fun _ _ _ _ => trivial

/-- By idempotency, every singleton `{a}` is a subalgebra of `A`. -/
theorem isSubalg_singleton {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) (a : α) :
    A.IsSubalg {a} := by
  intro _ f x hx
  have h : x = fun _ => a := funext hx
  rw [h, A.op_idem]
  rfl

theorem IsSubalg.inter {sig : AlgSig.{w}} {α : Type u} {A : IdemAlg sig α} {S T : Set α}
    (hS : A.IsSubalg S) (hT : A.IsSubalg T) : A.IsSubalg (S ∩ T) :=
  fun n f x hx => ⟨hS n f x (fun i => (hx i).1), hT n f x (fun i => (hx i).2)⟩

theorem isSubalg_iInter {sig : AlgSig.{w}} {α : Type u} {ι : Sort*} {A : IdemAlg sig α}
    {S : ι → Set α} (hS : ∀ i, A.IsSubalg (S i)) : A.IsSubalg (⋂ i, S i) :=
  fun n f x hx => Set.mem_iInter.mpr fun i => hS i n f x fun j => Set.mem_iInter.mp (hx j) i

theorem IsSubalg.prod {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    {A : IdemAlg sig α} {B : IdemAlg sig β} {S : Set α} {T : Set β}
    (hS : A.IsSubalg S) (hT : B.IsSubalg T) : (A.prod B).IsSubalg (S ×ˢ T) :=
  fun n f _ hx => ⟨hS n f _ (fun i => (hx i).1), hT n f _ (fun i => (hx i).2)⟩

/-- The image of a subalgebra `S` of `A` under a homomorphism `f : A → B` is a subalgebra of `B`,
delegating to `FirstOrder.Language.Substructure.map`. -/
theorem IsSubalg.image {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    {A : IdemAlg sig α} {B : IdemAlg sig β} (f : α → β)
    (hf : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → α),
      f (A.op g x) = B.op g (f ∘ x))
    {S : Set α} (hS : A.IsSubalg S) : B.IsSubalg (f '' S) :=
  let : sig.toLanguage.Structure α := A.toStructure
  let : sig.toLanguage.Structure β := B.toStructure
  let φ : sig.toLanguage.Hom α β := ⟨f, hf, fun {n} r => (sig.isAlgebraic n).elim r⟩
  fun _ => (Substructure.map φ ⟨S, fun {n} => hS n⟩).fun_mem

/-- The preimage of a subalgebra `T` of `B` under a homomorphism `f : A → B` is a subalgebra of `A`,
delegating to `FirstOrder.Language.Substructure.comap`. -/
theorem IsSubalg.preimage {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    {A : IdemAlg sig α} {B : IdemAlg sig β} (f : α → β)
    (hf : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → α),
      f (A.op g x) = B.op g (f ∘ x))
    {T : Set β} (hT : B.IsSubalg T) : A.IsSubalg (f ⁻¹' T) :=
  let : sig.toLanguage.Structure α := A.toStructure
  let : sig.toLanguage.Structure β := B.toStructure
  let φ : sig.toLanguage.Hom α β := ⟨f, hf, fun {n} r => (sig.isAlgebraic n).elim r⟩
  fun _ => (Substructure.comap φ ⟨T, fun {n} => hT n⟩).fun_mem

/-- Restricting an `IdemAlg` to the subtype of a subalgebra `S`. -/
@[expose] def IsSubalg.subtypeAlg {sig : AlgSig.{w}} {α : Type u} {A : IdemAlg sig α}
    {S : Set α} (hS : A.IsSubalg S) : IdemAlg sig S where
  op f x := ⟨A.op f (Subtype.val ∘ x), hS _ f (Subtype.val ∘ x) (fun i => (x i).property)⟩
  op_idem f a := Subtype.ext (A.op_idem f a.val)

@[simp]
theorem IsSubalg.subtypeAlg_op_val {sig : AlgSig.{w}} {α : Type u} {A : IdemAlg sig α}
    {S : Set α} (hS : A.IsSubalg S) {n : ℕ} (f : sig.toLanguage.Functions n) (x : Fin n → S) :
    (hS.subtypeAlg.op f x).val = A.op f (Subtype.val ∘ x) := rfl

theorem IsSubalg.subtypeAlg_eval_val {sig : AlgSig.{w}} {α : Type u} {A : IdemAlg sig α}
    {S : Set α} (hS : A.IsSubalg S) {ι : Type*} (t : sig.toLanguage.Term ι) (x : ι → S) :
    (hS.subtypeAlg.eval t x).val = A.eval t (Subtype.val ∘ x) :=
  map_eval Subtype.val (fun _ _ => rfl) t x

/-- Subalgebra of `A` generated by a subset `G ⊆ α`, delegating to
`FirstOrder.Language.Substructure.closure` on `A.toStructure`. -/
abbrev Subgen {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) (G : Set α) : Set α :=
  (@Substructure.closure sig.toLanguage α A.toStructure G : Set α)

/-- Every generator belongs to `A.Subgen G`. -/
theorem mem_subgen {sig : AlgSig.{w}} {α : Type u} {A : IdemAlg sig α} {G : Set α}
    {x : α} (hx : x ∈ G) : x ∈ A.Subgen G :=
  let : sig.toLanguage.Structure α := A.toStructure
  Substructure.subset_closure hx

/-- `A.Subgen G` is a subalgebra of `A`. -/
theorem isSubalg_subgen {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) (G : Set α) :
    A.IsSubalg (A.Subgen G) :=
  let : sig.toLanguage.Structure α := A.toStructure
  fun _ f x hx => (Substructure.closure sig.toLanguage G).fun_mem f x hx

/-- `A.Subgen G` is the least subalgebra of `A` containing `G`. -/
theorem subgen_subset {sig : AlgSig.{w}} {α : Type u} {A : IdemAlg sig α} {G S : Set α}
    (hS : A.IsSubalg S) (hGS : G ⊆ S) : A.Subgen G ⊆ S :=
  let : sig.toLanguage.Structure α := A.toStructure
  (Substructure.closure_le (S := ⟨S, fun {n} => hS n⟩)).mpr hGS

/-! ### Taylor terms and 2-element projection quotients -/

/-- A `k`-ary formal term `t` is a Taylor term for `A` if for every coordinate `i : Fin k`, `A`
satisfies a two-variable identity `t(u ↦ x, y) = t(v ↦ x, y)` whose masks `u, v : Fin k → Bool`
disagree at coordinate `i` [Barto and Kozik][BartoKozik2012], Section 1.3 (p. 5);
[Barto, Krokhin, and Willard][BartoKrokhinWillard2017], Section 4.4 Definition 39 (p. 17).
Idempotency holds automatically because `A` is an `IdemAlg`. -/
@[expose] def IsTaylorTerm {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) {k : ℕ}
    (t : sig.toLanguage.Term (Fin k)) : Prop :=
  ∀ i : Fin k, ∃ u v : Fin k → Bool, u i ≠ v i ∧
    ∀ x y : α,
      A.eval t (fun j => if u j then x else y) = A.eval t (fun j => if v j then x else y)

/-- `A` admits a Taylor term if some formal term `t : sig.toLanguage.Term (Fin k)` satisfies
`A.IsTaylorTerm t`. -/
@[expose] def HasTaylorTerm {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) : Prop :=
  ∃ (k : ℕ) (t : sig.toLanguage.Term (Fin k)), A.IsTaylorTerm t

/-- Every idempotent algebra on a subsingleton carrier (including the empty carrier) trivially
admits the unary variable term as a Taylor term. -/
theorem HasTaylorTerm.of_subsingleton {sig : AlgSig.{w}} {α : Type u} [Subsingleton α]
    (A : IdemAlg sig α) : A.HasTaylorTerm :=
  ⟨1, .var ⟨0, by decide⟩, fun _ =>
    ⟨fun _ => true, fun _ => false, fun h => Bool.noConfusion h, fun _ _ => Subsingleton.elim _ _⟩⟩

/-- Projecting a Taylor term of `A.prod B` to `A` when `β` is nonempty. -/
theorem HasTaylorTerm.of_prod_left {sig : AlgSig.{w}} {α : Type u} {β : Type v} [Nonempty β]
    {A : IdemAlg sig α} {B : IdemAlg sig β} (ht : (A.prod B).HasTaylorTerm) :
    A.HasTaylorTerm := by
  obtain ⟨b₀⟩ := ‹Nonempty β›
  obtain ⟨k, t, hT⟩ := ht
  refine ⟨k, t, fun i => ?_⟩
  obtain ⟨u, v, huv, heq⟩ := hT i
  refine ⟨u, v, huv, fun x y => ?_⟩
  have h := congrArg Prod.fst (heq (x, b₀) (y, b₀))
  simpa only [eval_prod, Function.comp_def, apply_ite Prod.fst] using h

/-- Projecting a Taylor term of `A.prod B` to `B` when `α` is nonempty. -/
theorem HasTaylorTerm.of_prod_right {sig : AlgSig.{w}} {α : Type u} {β : Type v} [Nonempty α]
    {A : IdemAlg sig α} {B : IdemAlg sig β} (ht : (A.prod B).HasTaylorTerm) :
    B.HasTaylorTerm := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  obtain ⟨k, t, hT⟩ := ht
  refine ⟨k, t, fun i => ?_⟩
  obtain ⟨u, v, huv, heq⟩ := hT i
  refine ⟨u, v, huv, fun x y => ?_⟩
  have h := congrArg Prod.snd (heq (a₀, x) (a₀, y))
  simpa only [eval_prod, Function.comp_def, apply_ite Prod.snd] using h

/-- Restricting a Taylor term of `A` to a subalgebra `S`. -/
theorem HasTaylorTerm.subtype {sig : AlgSig.{w}} {α : Type u} {A : IdemAlg sig α}
    (ht : A.HasTaylorTerm) {S : Set α} (hS : A.IsSubalg S) :
    hS.subtypeAlg.HasTaylorTerm := by
  obtain ⟨k, t, hT⟩ := ht
  refine ⟨k, t, fun i => ?_⟩
  obtain ⟨u, v, huv, heq⟩ := hT i
  exact ⟨u, v, huv, fun x y => Subtype.ext <| by
    simpa only [IsSubalg.subtypeAlg_eval_val, Function.comp_def, apply_ite Subtype.val] using
      heq x.val y.val⟩

/-- Every finite direct power `A.pow m` inherits a Taylor term from `A`. -/
theorem HasTaylorTerm.pow {sig : AlgSig.{w}} {α : Type u} {A : IdemAlg sig α}
    (ht : A.HasTaylorTerm) (m : ℕ) :
    (A.pow m).HasTaylorTerm := by
  obtain ⟨k, t, hT⟩ := ht
  refine ⟨k, t, fun i => ?_⟩
  obtain ⟨u, v, huv, heq⟩ := hT i
  exact ⟨u, v, huv, fun x y => funext fun r => by
    simpa only [pow, eval_pi, apply_ite (fun f : Fin m → α => f r)] using heq (x r) (y r)⟩

/-- Direct products of two idempotent algebras admitting Taylor terms admit a Taylor term (via
star-composition `star s t`). -/
theorem HasTaylorTerm.prod {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    {A : IdemAlg sig α} {B : IdemAlg sig β}
    (htA : A.HasTaylorTerm) (htB : B.HasTaylorTerm) :
    (A.prod B).HasTaylorTerm := by
  obtain ⟨m, s, hs⟩ := htA
  obtain ⟨n, t, ht⟩ := htB
  refine ⟨m * n, star s t, fun i => ?_⟩
  obtain ⟨⟨a₀, b₀⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨uA, vA, huvA, heqA⟩ := hs a₀
  obtain ⟨uB, vB, huvB, heqB⟩ := ht b₀
  let mask (q : Fin m → Bool) (j : Fin (m * n)) : Bool :=
    if q (finProdFinEquiv.symm j).1 then uB (finProdFinEquiv.symm j).2
    else vB (finProdFinEquiv.symm j).2
  refine ⟨mask uA, mask vA, ?_, fun x y => ?_⟩
  · simp only [mask, Equiv.symm_apply_apply]
    cases hu : uA a₀ <;> cases hv : vA a₀
    · exact absurd (hu.trans hv.symm) huvA
    · exact huvB.symm
    · exact huvB
    · exact absurd (hu.trans hv.symm) huvA
  · simp only [mask, eval_prod, eval_star, Function.comp_def, apply_ite Prod.fst,
      apply_ite Prod.snd, Equiv.symm_apply_apply]
    refine Prod.ext ?_ ?_
    · have hA (q : Fin m → Bool) :
          (fun a => A.eval t (fun b =>
            if (if q a then uB b else vB b) then x.1 else y.1)) =
            fun a => if q a then A.eval t (fun b => if uB b then x.1 else y.1)
              else A.eval t (fun b => if vB b then x.1 else y.1) :=
        funext fun a => by cases q a <;> rfl
      rw [hA uA, hA vA]
      exact heqA _ _
    · have hB (q : Fin m → Bool) (a : Fin m) :
          B.eval t (fun b => if (if q a then uB b else vB b) then x.2 else y.2) =
            B.eval t (fun b => if uB b then x.2 else y.2) := by
        cases q a
        · exact (heqB x.2 y.2).symm
        · rfl
      simp only [hB]

/-- Every `Fin`-indexed direct product of idempotent algebras admitting Taylor terms admits a
Taylor term. -/
theorem HasTaylorTerm.pi {sig : AlgSig.{w}} {r : ℕ} {β : Fin r → Type u}
    {B : ∀ i, IdemAlg sig (β i)} (hB : ∀ i, (B i).HasTaylorTerm) :
    (IdemAlg.pi B).HasTaylorTerm := by
  induction r with
  | zero =>
    have : Subsingleton (∀ i : Fin 0, β i) := ⟨fun _ _ => funext fun i => Fin.elim0 i⟩
    exact HasTaylorTerm.of_subsingleton _
  | succ r ih =>
    obtain ⟨k, t, ht⟩ := (hB 0).prod (ih fun i => hB i.succ)
    refine ⟨k, t, fun i => let ⟨u, v, huv, heq⟩ := ht i; ⟨u, v, huv, fun x y => ?_⟩⟩
    have h := heq (x 0, Fin.tail x) (y 0, Fin.tail y)
    refine funext <| Fin.cases ?_ fun j => ?_
    · simpa only [eval_pi, eval_prod, Function.comp_def, apply_ite Prod.fst,
        apply_ite (fun f : ∀ i, β i => f 0)] using congrArg Prod.fst h
    · simpa only [eval_pi, eval_prod, Function.comp_def, apply_ite Prod.snd,
        apply_ite (fun f : ∀ i, β i => f j.succ),
        apply_ite (fun f : ∀ i : Fin r, β i.succ => f j), Fin.tail] using
        congrFun (congrArg Prod.snd h) j

end IdemAlg

/-- A surjective 2-element projection quotient of a finite subpower of `A`: a subuniverse
`dom ⊆ (Fin dim → α)` of `A.pow dim` equipped with a surjection `coord : dom → Bool` on which
every basic operation `f : sig.toLanguage.Functions n` acts as a coordinate projection
[Barto and Kozik][BartoKozik2012], Section 1.3 Theorem 1.2 (p. 5); [Bodirsky][Bodirsky2026],
Section 42.3 Corollary 42.16. -/
structure AlgProjQuotient {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) where
  /-- Dimension `dim` of the host finite power `A.pow dim`. -/
  dim : ℕ
  /-- Subuniverse `dom ⊆ (Fin dim → α)` of `A.pow dim`. -/
  dom : Set (Fin dim → α)
  /-- Subalgebra closure of `dom` in `A.pow dim`. -/
  isSubalg : (A.pow dim).IsSubalg dom
  /-- Quotient map `coord : dom → Bool`. -/
  coord : dom → Bool
  /-- Surjectivity of `coord` onto `Bool`. -/
  surj : Function.Surjective coord
  /-- Every basic operation acts on `dom` via `coord` as a coordinate projection. -/
  proj : ∀ {n : ℕ} (f : sig.toLanguage.Functions n), ∃ idx : Fin n, ∀ xs : Fin n → dom,
    coord ⟨(A.pow dim).op f (Subtype.val ∘ xs),
      isSubalg n f (Subtype.val ∘ xs) (fun i => (xs i).property)⟩ = coord (xs idx)

namespace AlgProjQuotient

/-- Any 2-element projection quotient has positive power dimension `0 < Q.dim`. -/
theorem dimPos {sig : AlgSig.{w}} {α : Type u} {A : IdemAlg sig α} (Q : AlgProjQuotient A) :
    0 < Q.dim := by
  obtain ⟨x, hx⟩ := Q.surj true
  obtain ⟨y, hy⟩ := Q.surj false
  have hne : x.val ≠ y.val := fun hxy =>
    Bool.noConfusion (hx.symm.trans ((congrArg Q.coord (Subtype.ext hxy)).trans hy))
  by_contra h0
  exact hne (funext fun i => False.elim (h0 (Nat.zero_lt_of_lt i.isLt)))

/-- Any 2-element projection quotient has a nonempty domain subpower. -/
theorem nonempty_dom {sig : AlgSig.{w}} {α : Type u} {A : IdemAlg sig α} (Q : AlgProjQuotient A) :
    Q.dom.Nonempty := by
  obtain ⟨x, _⟩ := Q.surj true
  exact ⟨x.val, x.property⟩

end AlgProjQuotient

/-! ### Boundary and non-vacuity witnesses -/

/-- Boundary witness: on a subsingleton carrier over an empty signature, a Taylor term exists
and no 2-element projection quotient exists. -/
private example :
    let emptySig : AlgSig.{0} := ⟨FirstOrder.Language.empty, inferInstance, inferInstance⟩
    let A : IdemAlg emptySig Unit := ⟨fun f => f.elim, fun f => f.elim⟩
    A.HasTaylorTerm ∧ IsEmpty (AlgProjQuotient A) := by
  refine ⟨IdemAlg.HasTaylorTerm.of_subsingleton _, ⟨fun Q => ?_⟩⟩
  obtain ⟨x, hx⟩ := Q.surj true
  obtain ⟨y, hy⟩ := Q.surj false
  have hxy : x = y := Subtype.ext (funext fun _ => rfl)
  exact Bool.noConfusion (hx.symm.trans ((congrArg Q.coord hxy).trans hy))

/-- Boundary witness: on a 2-element carrier over an empty signature, a concrete 1-dimensional
`AlgProjQuotient` exists. -/
private example :
    let emptySig : AlgSig.{0} := ⟨FirstOrder.Language.empty, inferInstance, inferInstance⟩
    let A : IdemAlg emptySig Bool := ⟨fun f => f.elim, fun f => f.elim⟩
    Nonempty (AlgProjQuotient A) :=
  ⟨{ dim := 1
     dom := Set.univ
     isSubalg := IdemAlg.isSubalg_univ _
     coord := fun x => x.val ⟨0, by decide⟩
     surj := fun b => ⟨⟨fun _ => b, Set.mem_univ _⟩, rfl⟩
     proj := fun f => f.elim }⟩

/-- Non-vacuity witness: the 2-element Boolean semilattice `(Bool, &&)` admits a binary Taylor
term (`x && y = y && x`), while the 2-element first-projection algebra admits an
`AlgProjQuotient`. -/
private example :
    let binSig : AlgSig.{0} :=
      ⟨⟨fun n => match n with | 2 => Unit | _ => PEmpty, fun _ => Empty⟩,
        fun _ => ⟨fun r => r.elim⟩, ⟨fun f => f.elim⟩⟩
    let semilat : IdemAlg binSig Bool :=
      ⟨fun {n} f x => match n, f with
          | 2, () => x ⟨0, Nat.zero_lt_two⟩ && x ⟨1, Nat.one_lt_two⟩,
        fun {n} f a => match n, f with | 2, () => Bool.and_self a⟩
    let proj : IdemAlg binSig Bool :=
      ⟨fun {n} f x => match n, f with | 2, () => x ⟨0, Nat.zero_lt_two⟩,
        fun {n} f _ => match n, f with | 2, () => rfl⟩
    semilat.HasTaylorTerm ∧ Nonempty (AlgProjQuotient proj) := by
  intro binSig semilat proj
  let f₂ : binSig.toLanguage.Functions 2 := ()
  refine ⟨⟨2, f₂.term, fun i => ?_⟩,
    ⟨{ dim := 1
       dom := Set.univ
       isSubalg := IdemAlg.isSubalg_univ _
       coord := fun x => x.val ⟨0, by decide⟩
       surj := fun b => ⟨⟨fun _ => b, Set.mem_univ _⟩, rfl⟩
       proj := fun {n} f => match n, f with | 2, () => ⟨⟨0, Nat.zero_lt_two⟩, fun _ => rfl⟩ }⟩⟩
  match i with
  | 0 =>
    exact ⟨![true, false], ![false, true], by decide, fun x y => by cases x <;> cases y <;> rfl⟩
  | 1 =>
    exact ⟨![false, true], ![true, false], by decide, fun x y => by cases x <;> cases y <;> rfl⟩

end Cslib.Logic.Polymorphism
