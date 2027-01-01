/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.Absorption
public import CslibFrontier.Logics.Polymorphism.Cyclic
public import CslibFrontier.Logics.Polymorphism.Cyclic.Basic
public import Mathlib.Data.ZMod.Defs

/-!
# Basic Definitions and Functoriality for Zhuk's Four-Type Structure Theorem

This submodule defines the core objects for Zhuk's special-WNU four-type classification of finite
idempotent algebras:

* Special weak near-unanimity (WNU) terms (`IdemAlg.IsSpecialWNUTerm`,
  `IdemAlg.HasSpecialWNUTerm`) and positive-arity single-operation WNU signatures
  (`IdemAlg.wnuSig`, `IdemAlg.wnuOp`, `IdemAlg.wnuTerm`, `IdemAlg.wnuAlg`);
* Central subuniverses and central-freeness (`IdemAlg.IsCentralSubalg`, `IdemAlg.IsCentralFree`);
* Polynomial operations and polynomial completeness (`IdemAlg.IsPolyOp`,
  `IdemAlg.IsPolynomiallyComplete`);
* Prime linear WNU algebras (`IdemAlg.IsPrimeLinearWNU`).

It also provides homomorphism pullback, finite-product closure of `IsCentralFree`, and `starPow`
iteration lemmas for WNU terms.

Background algebraic definitions follow [Barto and Kozik][BartoKozik2012],
[Barto, Krokhin, and Willard][BartoKrokhinWillard2017], and [Bodirsky][Bodirsky2026].

## Main definitions

* `Cslib.Logic.Polymorphism.IdemAlg.wnuSig`, `Cslib.Logic.Polymorphism.IdemAlg.wnuOp`,
  `Cslib.Logic.Polymorphism.IdemAlg.wnuTerm`, `Cslib.Logic.Polymorphism.IdemAlg.wnuAlg`:
  positive-arity single-operation WNU signature and algebra builder.
* `Cslib.Logic.Polymorphism.IdemAlg.IsSpecialWNUTerm`,
  `Cslib.Logic.Polymorphism.IdemAlg.HasSpecialWNUTerm`: special WNU terms.
* `Cslib.Logic.Polymorphism.IdemAlg.IsCentralSubalg`,
  `Cslib.Logic.Polymorphism.IdemAlg.IsCentralFree`: central subuniverses and absence of proper
  nonempty central subuniverses.
* `Cslib.Logic.Polymorphism.IdemAlg.IsPolyOp`,
  `Cslib.Logic.Polymorphism.IdemAlg.IsPolynomiallyComplete`: polynomial operations and polynomial
  completeness.
* `Cslib.Logic.Polymorphism.IdemAlg.IsPrimeLinearWNU`: prime linear WNU algebras over `ZMod p`.

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.exists_var_eval_wnuSig_one`: every formal term over the unary
  idempotent signature `wnuSig 1` evaluates as a variable projection.
* `Cslib.Logic.Polymorphism.IdemAlg.isAbsFree_of_wnuSig_one`: every idempotent algebra over
  `wnuSig 1` is absorption-free.
* `Cslib.Logic.Polymorphism.IdemAlg.isSimple_of_isPolynomiallyComplete`: every polynomially
  complete idempotent algebra is simple.
* `Cslib.Logic.Polymorphism.IdemAlg.IsSpecialWNUTerm.subtype`,
  `Cslib.Logic.Polymorphism.IdemAlg.IsSpecialWNUTerm.quotAlg`: closure of special WNU terms under
  subalgebras and congruence quotients.
* `Cslib.Logic.Polymorphism.IdemAlg.IsCentralSubalg.preimage`: pullback of central subuniverses
  along algebra homomorphisms.
* `Cslib.Logic.Polymorphism.IdemAlg.IsCentralFree.of_surjHom`: descent of `IsCentralFree` along
  surjective algebra homomorphisms.
* `Cslib.Logic.Polymorphism.IdemAlg.IsCentralFree.prod`,
  `Cslib.Logic.Polymorphism.IdemAlg.IsCentralFree.pi`,
  `Cslib.Logic.Polymorphism.IdemAlg.IsCentralFree.pow`: closure of `IsCentralFree` under finite
  products and powers.
* `Cslib.Logic.Polymorphism.IdemAlg.isCong_linkedRel`: the linkedness relation of a left-total
  binary subalgebra is a congruence.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
* [M. Bodirsky, *Graph Homomorphisms and Universal Algebra*][Bodirsky2026]
-/

namespace Cslib.Logic.Polymorphism.IdemAlg

open FirstOrder.Language

universe u v

public section

/-! ### Special WNU terms and single-operation WNU signatures -/

/-- A formal `k`-ary term `t` is a *special weak near-unanimity* (special WNU) term in `A` if it is
a WNU term (`A.IsWNUTerm t`, requiring `2 ≤ k`) and every single-dissenter endomap
`y ↦ t(x, …, y, …, x)` is idempotent. -/
@[expose] def IsSpecialWNUTerm {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) {k : ℕ}
    (t : sig.toLanguage.Term (Fin k)) : Prop :=
  A.IsWNUTerm t ∧ ∀ (x y : α) (i : Fin k),
    A.eval t (Function.update (fun _ => x) i (A.eval t (Function.update (fun _ => x) i y))) =
      A.eval t (Function.update (fun _ => x) i y)

/-- `A` admits a special weak near-unanimity term (of some arity `k ≥ 2`). -/
@[expose] def HasSpecialWNUTerm {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) : Prop :=
  ∃ (k : ℕ) (t : sig.toLanguage.Term (Fin k)), A.IsSpecialWNUTerm t

/-- Single-operation algebraic signature with one operation symbol of positive arity `m` and no
relation symbols. -/
@[expose] def wnuSig (m : ℕ) [NeZero m] : AlgSig.{0} where
  toLanguage := ⟨fun n => PLift (n = m), fun _ => Empty⟩
  isAlgebraic _ := inferInstance
  noNullary := ⟨fun h => NeZero.ne m h.down.symm⟩

/-- The unique basic operation symbol of `wnuSig m`, of arity `m`. -/
@[expose] def wnuOp (m : ℕ) [NeZero m] : (wnuSig m).toLanguage.Functions m :=
  PLift.up rfl

/-- Formal term representing the unique basic operation symbol `wnuOp m` of `wnuSig m`. -/
@[expose] def wnuTerm (m : ℕ) [NeZero m] : (wnuSig m).toLanguage.Term (Fin m) :=
  (wnuOp m).term

/-- Construct an `IdemAlg (wnuSig m) α` from an idempotent `m`-ary operation `w`. -/
@[expose] def wnuAlg {α : Type*} (m : ℕ) [NeZero m] (w : (Fin m → α) → α)
    (hidem : ∀ a : α, w (fun _ => a) = a) : IdemAlg (wnuSig m) α where
  op := fun {n} f x => match n, f, x with | _, ⟨rfl⟩, x => w x
  op_idem := fun {n} f a => match n, f with | _, ⟨rfl⟩ => hidem a

/-- Evaluating the unique basic operation of `wnuAlg m w hidem` applies `w`. -/
@[simp] theorem wnuAlg_op {α : Type*} (m : ℕ) [NeZero m] (w : (Fin m → α) → α)
    (hidem : ∀ a : α, w (fun _ => a) = a) (x : Fin m → α) :
    (wnuAlg m w hidem).op (wnuOp m) x = w x := rfl

/-- Evaluating `wnuTerm m` in `A : IdemAlg (wnuSig m) α` agrees with `A.op (wnuOp m)`. -/
@[simp] theorem eval_wnuTerm {α : Type*} {m : ℕ} [NeZero m] (A : IdemAlg (wnuSig m) α)
    (x : Fin m → α) :
    A.eval (wnuTerm m) x = A.op (wnuOp m) x := by
  simp only [wnuTerm, Functions.term, eval, Term.realize_func, funMap_toStructure, Term.realize_var]

/-- Every formal term over the unary idempotent signature `wnuSig 1` evaluates as a projection to
some single variable. -/
theorem exists_var_eval_wnuSig_one {α κ : Type*} (A : IdemAlg (wnuSig 1) α)
    (t : (wnuSig 1).toLanguage.Term κ) :
    ∃ i : κ, ∀ v : κ → α, A.eval t v = v i := by
  induction t with
  | var i => exact ⟨i, fun _ => rfl⟩
  | @func _ f ts ih =>
    rcases f with ⟨rfl⟩
    obtain ⟨i, hi⟩ := ih 0
    exact ⟨i, fun v => (congrArg (A.op ⟨rfl⟩) (funext fun j => Fin.eq_zero j ▸ hi v)).trans
      (A.op_idem _ _)⟩

/-- Every `IdemAlg` over the unary idempotent signature `wnuSig 1` is absorption-free. -/
theorem isAbsFree_of_wnuSig_one {α : Type*} (A : IdemAlg (wnuSig 1) α) :
    A.IsAbsFree := by
  rintro S ⟨r₀, hr₀⟩ hSneU ⟨k, t, _, _, _, hSabs⟩
  obtain ⟨y, hy⟩ := Set.nonempty_compl.mpr hSneU
  obtain ⟨i₀, hi₀⟩ := exists_var_eval_wnuSig_one A t
  have hmem := hSabs (Function.update (fun _ => r₀) i₀ y) i₀ (fun _ => trivial) fun i hij => by
    simpa only [Function.update_of_ne hij] using hr₀
  rw [hi₀, Function.update_self] at hmem
  exact hy hmem

/-! ### Central subuniverses, polynomial completeness, and prime linear WNU -/

/-- `C` is a *central subuniverse* of `A` if `C` is an absorbing subalgebra of `A` and for every
`a ∉ C`, the diagonal pair `(a, a)` does not lie in the subalgebra of `A.prod A` generated by
`({a} ×ˢ C) ∪ (C ×ˢ {a})`. -/
@[expose] def IsCentralSubalg {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) (C : Set α) : Prop :=
  A.IsAbsorbing C ∧ ∀ a : α, a ∉ C →
    (a, a) ∉ (A.prod A).Subgen (({a} ×ˢ C) ∪ (C ×ˢ {a}))

/-- `A` is central-free if it has no proper nonempty central subuniverse. -/
@[expose] def IsCentralFree {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) : Prop :=
  ∀ C : Set α, C.Nonempty → C ≠ Set.univ → ¬ A.IsCentralSubalg C

/-- A `k`-ary operation `f : (Fin k → α) → α` is a *polynomial operation* of `A` if it is realized
by a formal term with parameters in `α`. -/
@[expose] def IsPolyOp {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) {k : ℕ}
    (f : (Fin k → α) → α) : Prop :=
  ∃ t : sig.toLanguage.Term (Fin k ⊕ α), ∀ x : Fin k → α, A.eval t (Sum.elim x id) = f x

/-- Every reflexive subalgebra `Γ` of a finite power `A.pow r` is preserved by every polynomial
operation of `A`. -/
theorem polyOp_mem_of_refl_isSubalg {sig : AlgSig} {α : Type*} {A : IdemAlg sig α}
    {r : ℕ} {Γ : Set (Fin r → α)} (hΓ : (A.pow r).IsSubalg Γ)
    (hrefl : ∀ c : α, (fun _ : Fin r => c) ∈ Γ)
    {k : ℕ} {f : (Fin k → α) → α} (hf : A.IsPolyOp f)
    {xs : Fin k → Fin r → α} (hxs : ∀ i, xs i ∈ Γ) :
    (fun j => f (fun i => xs i j)) ∈ Γ := by
  obtain ⟨t, ht⟩ := hf
  have hmem : (A.pow r).eval t (Sum.elim xs fun c _ => c) ∈ Γ :=
    hΓ.eval_mem t (Sum.rec hxs hrefl)
  have heq : (fun j => f (fun i => xs i j)) = (A.pow r).eval t (Sum.elim xs fun c _ => c) :=
    funext fun j => by
      rw [pow, eval_pi, ← ht]
      exact congrArg (A.eval t) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))
  exact heq ▸ hmem

/-- `A` is *polynomially complete* if every finite-arity operation on `α` is a polynomial operation
of `A`. -/
@[expose] def IsPolynomiallyComplete {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) : Prop :=
  ∀ (k : ℕ) (f : (Fin k → α) → α), A.IsPolyOp f

/-- Polynomial completeness transports across any `sig`-algebra isomorphism `e : α ≃ β`. -/
theorem IsPolynomiallyComplete.of_equiv {sig : AlgSig} {α β : Type*}
    {A : IdemAlg sig α} {B : IdemAlg sig β} (hA : A.IsPolynomiallyComplete) (e : α ≃ β)
    (he : ∀ {n : ℕ} (f : sig.toLanguage.Functions n) (x : Fin n → α),
      e (A.op f x) = B.op f (e ∘ x)) :
    B.IsPolynomiallyComplete := fun k f => by
  obtain ⟨t, ht⟩ := hA k fun x => e.symm (f (e ∘ x))
  refine ⟨t.relabel (Sum.map id e), fun y => ?_⟩
  let _ := B.toStructure
  have harg : Sum.elim y id ∘ Sum.map id e = e ∘ Sum.elim (e.symm ∘ y) id :=
    funext (Sum.rec (fun i => (e.apply_symm_apply (y i)).symm) fun _ => rfl)
  rw [eval, Term.realize_relabel, harg, ← eval, ← map_eval e he, ht, e.apply_symm_apply]
  exact congrArg f (funext fun i => e.apply_symm_apply (y i))

/-- Every polynomially complete idempotent algebra is simple (any congruence identifying distinct
`a ≠ b` relates `a` to any `c` via a unary polynomial mapping `a ↦ a` and `b ↦ c`). -/
theorem isSimple_of_isPolynomiallyComplete {sig : AlgSig} {α : Type*}
    {A : IdemAlg sig α} (hPC : A.IsPolynomiallyComplete) :
    A.IsSimple := by
  classical
  intro θ hθ
  refine or_iff_not_imp_left.mpr fun hid => ?_
  obtain ⟨⟨a, b⟩, hab, hne⟩ : ∃ p : α × α, p ∈ θ ∧ p.1 ≠ p.2 := by
    by_contra hall
    push Not at hall
    exact hid <| Set.ext fun ⟨x, y⟩ => ⟨fun h => hall (x, y) h, fun h => h ▸ hθ.1.refl x⟩
  have hac (c : α) : (a, c) ∈ θ := by
    obtain ⟨t, ht⟩ := hPC 1 (fun x => if x 0 = a then a else c)
    have hmem := hθ.2.eval_mem t (x := Sum.elim (fun _ => (a, b)) fun z => (z, z))
      (Sum.rec (fun _ => hab) hθ.1.refl)
    have hside {d : α} (f : α × α → α) (hf1 : f (a, b) = d) (hf2 : ∀ z, f (z, z) = z) :
        A.eval t (f ∘ Sum.elim (fun _ : Fin 1 => (a, b)) fun z => (z, z)) =
          if d = a then a else c :=
      (congrArg (A.eval t) (funext (Sum.rec (fun _ => hf1) hf2))).trans (ht fun _ => d)
    rw [eval_prod, hside Prod.fst rfl fun _ => rfl, hside Prod.snd rfl fun _ => rfl,
      ite_eq_left rfl, ite_eq_right hne.symm] at hmem
    exact hmem
  exact Set.eq_univ_of_forall fun ⟨x, y⟩ => hθ.1.trans (hθ.1.symm (hac x)) (hac y)

/-- `A : IdemAlg (wnuSig m) α` is a *prime linear WNU* algebra if `2 ≤ m` and `α` is in bijection
with `ZMod p` for a prime `p` transporting `A.op (wnuOp m)` to coordinatewise sum `∑ i, e (x i)`
(idempotency and the special-WNU identity force coefficient `1` and `p ∣ m - 1`). -/
@[expose] def IsPrimeLinearWNU {α : Type*} {m : ℕ} [NeZero m] (A : IdemAlg (wnuSig m) α) : Prop :=
  2 ≤ m ∧ ∃ (p : ℕ) (_ : p.Prime) (e : α ≃ ZMod p),
    ∀ x : Fin m → α, e (A.op (wnuOp m) x) = ∑ i : Fin m, e (x i)

/-! ### Functoriality and closure lemmas -/

/-- A special WNU term restricts to every subalgebra `hS.subtypeAlg`. -/
theorem IsSpecialWNUTerm.subtype {sig : AlgSig} {α : Type*} {A : IdemAlg sig α}
    {k : ℕ} {t : sig.toLanguage.Term (Fin k)} (hw : A.IsSpecialWNUTerm t)
    {S : Set α} (hS : A.IsSubalg S) :
    hS.subtypeAlg.IsSpecialWNUTerm t := by
  have heval (x y : S) (i : Fin k) :
      (hS.subtypeAlg.eval t (Function.update (fun _ => x) i y)).val =
        A.eval t (Function.update (fun _ => x.val) i y.val) :=
    (hS.subtypeAlg_eval_val t _).trans
      (congrArg (A.eval t) (Function.comp_update Subtype.val (fun _ => x) i y))
  exact ⟨⟨hw.1.1, fun x y i j => Subtype.ext <| by rw [heval, heval, hw.1.2 x.val y.val i j]⟩,
    fun x y i => Subtype.ext <| by rw [heval, heval, hw.2 x.val y.val i]⟩

/-- A special WNU term descends to every congruence quotient `hσ.quotAlg`. -/
theorem IsSpecialWNUTerm.quotAlg {sig : AlgSig} {α : Type*} {A : IdemAlg sig α}
    {k : ℕ} {t : sig.toLanguage.Term (Fin k)} (hw : A.IsSpecialWNUTerm t)
    {σ : SetRel α α} (hσ : A.IsCong σ) :
    hσ.quotAlg.IsSpecialWNUTerm t := by
  have heval (x y : α) (i : Fin k) :
      hσ.quotAlg.eval t (Function.update (fun _ => Quotient.mk hσ.setoid x) i
        (Quotient.mk hσ.setoid y)) =
        Quotient.mk hσ.setoid (A.eval t (Function.update (fun _ => x) i y)) :=
    (congrArg (hσ.quotAlg.eval t)
      (Function.comp_update (Quotient.mk hσ.setoid) (fun _ => x) i y).symm).trans
      (hσ.quotAlg_eval_mk t _)
  exact ⟨⟨hw.1.1, fun qx qy i j => Quotient.inductionOn₂ qx qy fun x y => by
      rw [heval x y i, heval x y j, hw.1.2 x y i j]⟩,
    fun qx qy i => Quotient.inductionOn₂ qx qy fun x y => by
      rw [heval x y i, heval x _ i, hw.2 x y i]⟩

/-- Pulling back a central subuniverse along an algebra homomorphism `f : A → B`. -/
theorem IsCentralSubalg.preimage {sig : AlgSig} {α β : Type*}
    {A : IdemAlg sig α} {B : IdemAlg sig β} (f : α → β)
    (hf : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → α),
      f (A.op g x) = B.op g (f ∘ x))
    {T : Set β} (hT : B.IsCentralSubalg T) :
    A.IsCentralSubalg (f ⁻¹' T) := by
  refine ⟨let ⟨k, t, ht⟩ := hT.1; ⟨k, t, ht.preimage f hf⟩, fun a ha hmem => hT.2 (f a) ha ?_⟩
  let G : Set (β × β) := ({f a} ×ˢ T) ∪ (T ×ˢ {f a})
  have hS : (A.prod A).IsSubalg {p : α × α | (f p.1, f p.2) ∈ (B.prod B).Subgen G} :=
    fun _ g x hx => by
      simpa only [Set.mem_ofPred_eq, prod_op, hf, Function.comp_def] using
        (isSubalg_subgen (B.prod B) G).op_mem g (fun i => (f (x i).1, f (x i).2)) hx
  have hG : ({a} ×ˢ (f ⁻¹' T)) ∪ ((f ⁻¹' T) ×ˢ {a}) ⊆
      {p : α × α | (f p.1, f p.2) ∈ (B.prod B).Subgen G} := by
    rintro ⟨x, y⟩ (⟨rfl, hy⟩ | ⟨hx, rfl⟩)
    · exact mem_subgen (Or.inl ⟨rfl, hy⟩)
    · exact mem_subgen (Or.inr ⟨hx, rfl⟩)
  exact subgen_subset hS hG hmem

/-- Central-freeness descends along every surjective `IdemAlg` homomorphism. -/
theorem IsCentralFree.of_surjHom {sig : AlgSig} {α β : Type*}
    {A : IdemAlg sig α} {B : IdemAlg sig β} (f : α → β)
    (hf : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (x : Fin n → α),
      f (A.op g x) = B.op g (f ∘ x))
    (hsurj : Function.Surjective f) (hA : A.IsCentralFree) :
    B.IsCentralFree := fun _ hv hnu hc =>
  hA _ (hv.preimage hsurj)
    (fun hu => hnu (hsurj.preimage_injective (hu.trans Set.preimage_univ.symm)))
    (hc.preimage f hf)

/-- The linkedness relation `linkedRel R` of a left-total binary subalgebra `R` is a congruence. -/
theorem isCong_linkedRel {sig : AlgSig} {α β : Type*}
    {A : IdemAlg sig α} {B : IdemAlg sig β} {R : SetRel α β}
    (hR : (A.prod B).IsSubalg R) (hR1 : ∀ a : α, ∃ b : β, (a, b) ∈ R) :
    A.IsCong (linkedRel R) :=
  ⟨⟨linkedRel_refl R, linkedRel_symm, linkedRel_trans⟩, isSubalg_linkedRel hR hR1⟩

/-- The direct product of two central-free idempotent algebras is central-free. -/
theorem IsCentralFree.prod {sig : AlgSig} {α : Type u} {β : Type v}
    {A : IdemAlg sig α} {B : IdemAlg sig β} (hA : A.IsCentralFree) (hB : B.IsCentralFree) :
    (A.prod B).IsCentralFree :=
  prod_free_of_preimage hA hB
    (fun b₀ hS => hS.preimage (fun a => (a, b₀)) fun _ _ => Prod.ext rfl (B.op_idem _ b₀).symm)
    (fun a₀ hS => hS.preimage (fun b => (a₀, b)) fun _ _ => Prod.ext (A.op_idem _ a₀).symm rfl)

/-- Every finite indexed direct product of central-free idempotent algebras is central-free. -/
theorem IsCentralFree.pi {sig : AlgSig} {r : ℕ} {β : Fin r → Type u}
    {B : ∀ i, IdemAlg sig (β i)} (hB : ∀ i, (B i).IsCentralFree) :
    (IdemAlg.pi B).IsCentralFree :=
  pi_free_of_hom_preimage (fun C S => C.IsCentralSubalg S)
    (fun f hf hT => hT.preimage f hf) hB

/-- Every finite direct power `A.pow r` of a central-free idempotent algebra is central-free. -/
theorem IsCentralFree.pow {sig : AlgSig} {α : Type u} {A : IdemAlg sig α}
    (hA : A.IsCentralFree) (r : ℕ) : (A.pow r).IsCentralFree :=
  IsCentralFree.pi fun _ => hA

/-- Evaluating `starPow t n` on a single-dissenter tuple iterates the dissenter endomap
`y ↦ A.eval t (Function.update (fun _ => x) 0 y)` exactly `n` times, independently of the
dissenter coordinate `i`. -/
theorem eval_starPow_update_of_isWNUTerm {sig : AlgSig} {α : Type*} {A : IdemAlg sig α}
    {k : ℕ} {t : sig.toLanguage.Term (Fin k)} (hw : A.IsWNUTerm t) (n : ℕ)
    (x y : α) (i : Fin (starPowArity k n)) :
    A.eval (starPow t n) (Function.update (fun _ => x) i y) =
      (fun z =>
        A.eval t (Function.update (fun _ => x) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hw.1⟩ z))^[n]
        y := by
  induction n with
  | zero =>
    dsimp only [starPowArity] at i
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.eq_zero i
    subst hi
    simp only [starPow, eval, Term.realize_var, Function.update, Function.iterate_zero, id_eq]
    exact dite_eq_left rfl
  | succ n ih =>
    rw [eval_starPow_succ, Function.iterate_succ_apply']
    obtain ⟨⟨a₀, b₀⟩, rfl⟩ := finProdFinEquiv.surjective (i : Fin (k * starPowArity k n))
    refine (congrArg (A.eval t) ?_).trans
      (hw.2 x _ a₀ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hw.1⟩)
    funext a
    by_cases ha : a = a₀
    · subst ha
      rw [Function.update_self, ← ih b₀]
      congr 1
      funext b
      simp only [Function.update]
      by_cases hb : b = b₀
      · subst hb
        exact (show _ = y from dite_eq_left rfl).trans (show _ = y from dite_eq_left rfl).symm
      · exact (show _ = x from dite_eq_right fun h => hb (congrArg Prod.snd
            (finProdFinEquiv.injective (Fin.ext (congrArg Fin.val h))))).trans
          (show _ = x from dite_eq_right hb).symm
    · rw [Function.update_of_ne ha]
      refine (congrArg (A.eval (starPow t n)) (funext fun b => ?_)).trans (A.eval_const _ x)
      simp only [Function.update]
      exact dite_eq_right fun h => ha (congrArg Prod.fst
        (finProdFinEquiv.injective (Fin.ext (congrArg Fin.val h))))

end

end Cslib.Logic.Polymorphism.IdemAlg
