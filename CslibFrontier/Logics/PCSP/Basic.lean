/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.Boolean
public import Mathlib.Basic.FunLike.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Relational structures, promise CSP templates, and promise polymorphisms

This module develops the relational and polymorphism foundations of Promise Constraint Satisfaction
Problems (PCSPs) following [BartoBulinKrokhinOprsal2021] and [BrakensiekGuruswami2021].

A relational structure `RelStructure Rel arity D` interprets each relation symbol `R : Rel` as a
set of `arity R`-ary tuples over domain `D`. Similarity is enforced at the type level by sharing
the signature `(Rel, arity)`. A `PCSPTemplate Rel arity D₁ D₂` pairs a stricter source structure
`src` with a relaxed target structure `tgt` witnessed by a homomorphism `hom : RelHom src tgt`.
Promise polymorphisms `IsPromisePolymorphism T f` are coordinatewise maps `(J → D₁) → D₂` from
direct powers `T.src.pow J` to `T.tgt`, generalizing `CSP.HasPolymorphism` when `src = tgt`
(bridged by `Cslib.Logic.PCSP.isPromisePolymorphism_ofCSP_iff_hasPolymorphism`).

## Main definitions

* `Cslib.Logic.PCSP.RelStructure`, `Cslib.Logic.PCSP.RelHom`: relational structures over a shared
  signature `(Rel, arity)` and their homomorphisms.
* `Cslib.Logic.PCSP.RelStructure.pow`: `J`-indexed direct powers of relational structures.
* `Cslib.Logic.PCSP.RelStructure.ofSem`, `Cslib.Logic.PCSP.RelStructure.toSem`,
  `Cslib.Logic.PCSP.RelStructure.ofCSP`: exact bridges to `Cslib.Logic.PL.CSP`.
* `Cslib.Logic.PCSP.PCSPTemplate`, `Cslib.Logic.PCSP.PCSPTemplate.ofCSP`,
  `Cslib.Logic.PCSP.PCSPTemplate.ofSubset`,
  `Cslib.Logic.PCSP.PCSPTemplate.foldedIdempotentTemplate`:
  PCSP templates, ordinary CSP specializations, subset promise relations, and folded-idempotent
  Boolean templates.
* `Cslib.Logic.PCSP.IsPromisePolymorphism`, `Cslib.Logic.PCSP.HomRelaxation`: promise
  polymorphisms and homomorphic relaxations.
* `Cslib.Logic.PCSP.oneInThreeVsNAE`, `Cslib.Logic.PCSP.alternatingThreshold`,
  `Cslib.Logic.PCSP.approxColoring`, `Cslib.Logic.PCSP.approxHypergraphColoring`,
  `Cslib.Logic.PCSP.oddCycleVsClique`: canonical PCSP templates and Alternating-Threshold
  operations.

## Main results

* `Cslib.Logic.PCSP.RelStructure.nonempty_hom_ofCSP_ofSem_iff`: homomorphisms from `ofCSP arity F`
  to `ofSem arity sem` correspond exactly to satisfying assignments of a well-formed `CSP`.
* `Cslib.Logic.PCSP.isPromisePolymorphism_foldedIdempotentTemplate_iff`: adding `notRel`,
  `constFalse`, and `constTrue` restricts polymorphisms to folded idempotent operations.
* `Cslib.Logic.PCSP.isPromisePolymorphism_oneInThree_iff_proj`: the polymorphisms of positive
  1-in-3 SAT are precisely the projections.
* `Cslib.Logic.PCSP.isPromisePolymorphism_oneInThreeVsNAE_alternatingThreshold`: every odd-arity
  Alternating-Threshold operation `AT_{2k+1}` is a promise polymorphism of `(1-in-3, NAE)`.
* `Cslib.Logic.PCSP.not_nonempty_relHom_oddCycle_clique2`: no odd cycle `C_{2m+1}` admits a
  homomorphism to `K_2`.

## References

* [L. Barto, J. Bulin, A. Krokhin, J. Oprsal, *Algebraic Approach to Promise Constraint
  Satisfaction*][BartoBulinKrokhinOprsal2021], Definitions 2.2-2.5, 2.14-2.16, 4.6, and Examples
  2.8-2.11, 2.17-2.18, 7.18 (arXiv:1811.00970v3, pp. 8-12, 25, 50).
* [J. Brakensiek, V. Guruswami, *Promise Constraint Satisfaction: Algebraic Structure and a
  Symmetric Boolean Dichotomy*][BrakensiekGuruswami2021], Definitions 2.1, 2.4-2.6, Section 2.1,
  and Section 2.3 Proposition 2.10 (arXiv:1704.01937v2, PDF pp. 10-13 / printed pp. 8-11).
-/

public section

namespace Cslib.Logic.PCSP

open Cslib.Logic Cslib.Logic.PL

/-! ### Relational structures and homomorphisms -/

/-- A relational structure over signature `(Rel, arity)` and domain `D` assigns to each relation
symbol `R : Rel` an `arity R`-ary relation on `D` ([BartoBulinKrokhinOprsal2021], Definition 2.2,
p. 8). Arbitrary (possibly empty or infinite) domains and nullary relations (`arity R = 0`) are
allowed. -/
@[ext]
structure RelStructure (Rel : Type*) (arity : Rel → ℕ) (D : Type*) where
  /-- The set of `arity R`-tuples satisfying relation symbol `R`. -/
  rel : ∀ R : Rel, Set (Fin (arity R) → D)

/-- A homomorphism between similar relational structures preserves every relation coordinatewise
([BartoBulinKrokhinOprsal2021], Definition 2.3, p. 9). -/
@[ext]
structure RelHom {Rel : Type*} {arity : Rel → ℕ} {D₁ D₂ : Type*}
    (A : RelStructure Rel arity D₁) (B : RelStructure Rel arity D₂) where
  /-- The underlying map on domains. -/
  toFun : D₁ → D₂
  /-- Coordinatewise preservation of every relation symbol. -/
  map_rel' : ∀ R t, t ∈ A.rel R → (toFun ∘ t) ∈ B.rel R

namespace RelHom

variable {Rel : Type*} {arity : Rel → ℕ} {D₁ D₂ D₃ D₄ : Type*}
variable {A : RelStructure Rel arity D₁} {B : RelStructure Rel arity D₂}
variable {C : RelStructure Rel arity D₃} {E : RelStructure Rel arity D₄}

instance : FunLike (RelHom A B) D₁ D₂ where
  coe h := h.toFun
  coe_injective h₁ h₂ h := by
    cases h₁
    cases h₂
    congr

/-- Underlying function application of a relational homomorphism. -/
@[simp, scoped grind =]
theorem coe_mk (f : D₁ → D₂) (hf : ∀ R t, t ∈ A.rel R → (f ∘ t) ∈ B.rel R) :
    ((⟨f, hf⟩ : RelHom A B) : D₁ → D₂) = f :=
  rfl

/-- A relational homomorphism preserves every relation symbol coordinatewise. -/
theorem map_rel (h : RelHom A B) {R : Rel} {t : Fin (arity R) → D₁} (ht : t ∈ A.rel R) :
    (fun i => h (t i)) ∈ B.rel R :=
  h.map_rel' R t ht

/-- The identity homomorphism on a relational structure. -/
@[expose] def id (A : RelStructure Rel arity D₁) : RelHom A A where
  toFun := _root_.id
  map_rel' _ _ ht := ht

/-- Applying the identity homomorphism returns its input. -/
@[simp, scoped grind =]
theorem id_apply (x : D₁) : RelHom.id A x = x :=
  rfl

/-- Composition of relational homomorphisms. -/
@[expose] def comp (g : RelHom B C) (f : RelHom A B) : RelHom A C where
  toFun := g.toFun ∘ f.toFun
  map_rel' R t ht := g.map_rel' R (f.toFun ∘ t) (f.map_rel' R t ht)

/-- Applying a composition of relational homomorphisms. -/
@[simp, scoped grind =]
theorem comp_apply (g : RelHom B C) (f : RelHom A B) (x : D₁) :
    (g.comp f) x = g (f x) :=
  rfl

/-- Left identity for relational homomorphism composition. -/
@[simp, scoped grind =]
theorem id_comp (f : RelHom A B) : (RelHom.id B).comp f = f := by
  ext x
  rfl

/-- Right identity for relational homomorphism composition. -/
@[simp, scoped grind =]
theorem comp_id (f : RelHom A B) : f.comp (RelHom.id A) = f := by
  ext x
  rfl

/-- Associativity of relational homomorphism composition. -/
@[simp, scoped grind =]
theorem comp_assoc (h : RelHom C E) (g : RelHom B C) (f : RelHom A B) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext x
  rfl

end RelHom

/-! ### Direct powers and CSP bridges -/

namespace RelStructure

variable {Rel : Type*} {arity : Rel → ℕ} {D D₁ D₂ V : Type*}

/-- The `J`-indexed direct power `A ^ J` of a relational structure `A`
([BartoBulinKrokhinOprsal2021], Definition 2.14, p. 11): a tuple of `J`-indexed vectors lies in
the `R`-relation iff every coordinate slice at `j : J` lies in `A.rel R`. -/
def pow (A : RelStructure Rel arity D) (J : Type*) : RelStructure Rel arity (J → D) where
  rel R := {M | ∀ j : J, (fun i => M i j) ∈ A.rel R}

/-- Membership in a direct power relation holds coordinatewise in the power index `J`. -/
@[simp, scoped grind =]
theorem mem_pow_iff (A : RelStructure Rel arity D) (J : Type*) {R : Rel}
    {M : Fin (arity R) → J → D} :
    M ∈ (A.pow J).rel R ↔ ∀ j : J, (fun i => M i j) ∈ A.rel R :=
  Iff.rfl

/-- Coordinate projection `A ^ J → A` at index `j : J`. -/
@[expose] def powProj (A : RelStructure Rel arity D) {J : Type*} (j : J) :
    RelHom (A.pow J) A where
  toFun x := x j
  map_rel' _ _ hM := (A.mem_pow_iff J).mp hM j

/-- Evaluating a power projection at a tuple `x : J → D`. -/
@[simp, scoped grind =]
theorem powProj_apply (A : RelStructure Rel arity D) {J : Type*} (j : J) (x : J → D) :
    A.powProj j x = x j :=
  rfl

/-- Reindexing a direct power along `π : J₁ → J₂` yields a homomorphism `A ^ J₂ → A ^ J₁`. -/
@[expose] def powReindex (A : RelStructure Rel arity D) {J₁ J₂ : Type*} (π : J₁ → J₂) :
    RelHom (A.pow J₂) (A.pow J₁) where
  toFun x := x ∘ π
  map_rel' _ _ hM := (A.mem_pow_iff J₁).mpr fun j => (A.mem_pow_iff J₂).mp hM (π j)

/-- Evaluating a power reindexing homomorphism. -/
@[simp, scoped grind =]
theorem powReindex_apply (A : RelStructure Rel arity D) {J₁ J₂ : Type*}
    (π : J₁ → J₂) (x : J₂ → D) (j : J₁) :
    A.powReindex π x j = x (π j) :=
  rfl

/-- Functorial action of a relational homomorphism on direct powers. -/
@[expose] def powMap {A : RelStructure Rel arity D₁} {B : RelStructure Rel arity D₂}
    (h : RelHom A B) (J : Type*) : RelHom (A.pow J) (B.pow J) where
  toFun x := h ∘ x
  map_rel' _ _ hM := (B.mem_pow_iff J).mpr fun j => h.map_rel ((A.mem_pow_iff J).mp hM j)

/-- Evaluating a mapped direct-power homomorphism. -/
@[simp, scoped grind =]
theorem powMap_apply {A : RelStructure Rel arity D₁} {B : RelStructure Rel arity D₂}
    (h : RelHom A B) (J : Type*) (x : J → D₁) (j : J) :
    powMap h J x j = h (x j) :=
  rfl

/-- View a fixed-arity CSP list semantics `sem : Rel → List D → Bool` as a relational structure
using `Cslib.Logic.PL.CSP.relation`. -/
def ofSem (arity : Rel → ℕ) (sem : Rel → List D → Bool) : RelStructure Rel arity D where
  rel R := CSP.relation arity sem R

/-- Membership in `RelStructure.ofSem` agrees with `CSP.relation` and list evaluation. -/
@[simp, scoped grind =]
theorem mem_ofSem_iff (arity : Rel → ℕ) (sem : Rel → List D → Bool) {R : Rel}
    {t : Fin (arity R) → D} :
    t ∈ (ofSem arity sem).rel R ↔ sem R (List.ofFn t) = true :=
  Iff.rfl

/-- Convert a relational structure into a list-valued Boolean CSP semantics, returning `false` on
lists whose length differs from `arity R`. -/
noncomputable def toSem (A : RelStructure Rel arity D) (R : Rel) (l : List D) : Bool :=
  open Classical in
  if h : l.length = arity R then
    decide ((fun i : Fin (arity R) => l[i.val]'(h.symm ▸ i.isLt)) ∈ A.rel R)
  else
    false

/-- Evaluating `A.toSem` on a tuple of exact length `arity R` decides membership in `A.rel R`. -/
@[simp, scoped grind =]
theorem toSem_ofFn_eq_true_iff (A : RelStructure Rel arity D) {R : Rel}
    {t : Fin (arity R) → D} :
    A.toSem R (List.ofFn t) = true ↔ t ∈ A.rel R := by
  classical
  simp only [toSem, List.length_ofFn, dite_true, decide_eq_true_eq]
  have hfun : (fun i : Fin (arity R) => (List.ofFn t)[i.val]'(by simp)) = t := by
    funext i
    simp
  rw [hfun]

/-- Evaluating `A.toSem` on a list of mismatched length returns `false`. -/
theorem toSem_eq_false_of_length_ne (A : RelStructure Rel arity D) {R : Rel} {l : List D}
    (hlen : l.length ≠ arity R) : A.toSem R l = false := by
  classical
  simp [toSem, hlen]

/-- Converting a relational structure to list semantics and back recovers the structure. -/
@[simp, scoped grind =]
theorem ofSem_toSem (A : RelStructure Rel arity D) : ofSem arity A.toSem = A := by
  ext R t
  exact toSem_ofFn_eq_true_iff A

/-- View a `CSP Rel V` instance as a relational structure on domain `V`: a tuple belongs to the
`R`-relation iff `⟨R, List.ofFn t⟩` occurs as a constraint of `F`
([BartoBulinKrokhinOprsal2021], Definition 2.4, p. 9). Malformed constraints whose scope length
differs from `arity R` are omitted; full semantic equivalence requires `F.WellFormed arity`. -/
def ofCSP (arity : Rel → ℕ) (F : CSP Rel V) : RelStructure Rel arity V where
  rel R := {t | ⟨R, List.ofFn t⟩ ∈ F}

/-- Membership in `RelStructure.ofCSP` checks occurrence of `⟨R, List.ofFn t⟩` in `F`. -/
@[simp, scoped grind =]
theorem mem_ofCSP_iff (arity : Rel → ℕ) (F : CSP Rel V) {R : Rel} {t : Fin (arity R) → V} :
    t ∈ (ofCSP arity F).rel R ↔ ⟨R, List.ofFn t⟩ ∈ F :=
  Iff.rfl

/-- An assignment `σ : V → D` defines a homomorphism `ofCSP arity F → ofSem arity sem` iff it
satisfies the well-formed CSP instance `F` under `sem`. -/
theorem isRelHom_ofCSP_ofSem_iff {F : CSP Rel V} (hwf : F.WellFormed arity)
    (sem : Rel → List D → Bool) (σ : V → D) :
    (∀ R t, t ∈ (ofCSP arity F).rel R → (σ ∘ t) ∈ (ofSem arity sem).rel R) ↔
      F.eval sem σ = true := by
  simp only [mem_ofCSP_iff, mem_ofSem_iff, CSP.eval, List.all_eq_true, Constraint.eval]
  constructor
  · intro h c hc
    have hlen : c.scope.length = arity c.rel := hwf c hc
    let t : Fin (arity c.rel) → V := fun i => c.scope[i.val]'(hlen.symm ▸ i.isLt)
    have hof : List.ofFn t = c.scope :=
      List.ext_getElem (by simp [hlen]) fun j hj _ => by simp [t]
    have hmap : List.ofFn (σ ∘ t) = c.scope.map σ := by
      rw [← hof, List.map_ofFn]
    rw [← hmap]
    exact h c.rel t (hof.symm ▸ hc)
  · intro h R t ht
    have hmap : List.ofFn (σ ∘ t) = (List.ofFn t).map σ := by
      rw [List.map_ofFn]
    rw [hmap]
    exact h ⟨R, List.ofFn t⟩ ht

/-- A well-formed CSP instance `F` is satisfiable under `sem` iff `ofCSP arity F` admits a
homomorphism to `ofSem arity sem` ([BartoBulinKrokhinOprsal2021], Definition 2.4, p. 9). -/
theorem nonempty_hom_ofCSP_ofSem_iff {F : CSP Rel V} (hwf : F.WellFormed arity)
    (sem : Rel → List D → Bool) :
    Nonempty (RelHom (ofCSP arity F) (ofSem arity sem)) ↔ F.Satisfiable sem := by
  constructor
  · rintro ⟨h⟩
    exact ⟨h.toFun, (isRelHom_ofCSP_ofSem_iff hwf sem h.toFun).mp h.map_rel'⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨⟨σ, (isRelHom_ofCSP_ofSem_iff hwf sem σ).mpr hσ⟩⟩

/-- Specialization of `nonempty_hom_ofCSP_ofSem_iff` to any relational structure `A` via
`A.toSem`. -/
theorem nonempty_hom_ofCSP_iff {F : CSP Rel V} (hwf : F.WellFormed arity)
    (A : RelStructure Rel arity D) :
    Nonempty (RelHom (ofCSP arity F) A) ↔ F.Satisfiable A.toSem := by
  rw [← nonempty_hom_ofCSP_ofSem_iff hwf A.toSem, ofSem_toSem]

/-- Any CSP instance satisfiable under `A.toSem` is well-formed with respect to `arity`, since
`A.toSem` returns `false` on lists of mismatched length. -/
theorem wellFormed_of_satisfiable_toSem {F : CSP Rel V} (A : RelStructure Rel arity D)
    (h : F.Satisfiable A.toSem) : F.WellFormed arity := by
  obtain ⟨σ, hσ⟩ := h
  intro c hc
  by_contra hne
  have htrue : A.toSem c.rel (c.scope.map σ) = true := by
    simp only [CSP.eval, List.all_eq_true, Constraint.eval] at hσ
    exact hσ c hc
  have hfalse : A.toSem c.rel (c.scope.map σ) = false :=
    A.toSem_eq_false_of_length_ne (by simpa using hne)
  exact Bool.false_ne_true (hfalse.symm.trans htrue)

end RelStructure

/-! ### PCSP templates, subset templates, and folded-idempotent Boolean templates -/

/-- A PCSP template consists of two similar relational structures `src` and `tgt` together with a
homomorphism `hom : RelHom src tgt` ([BartoBulinKrokhinOprsal2021], Definition 2.5, p. 9). -/
structure PCSPTemplate (Rel : Type*) (arity : Rel → ℕ) (D₁ D₂ : Type*) where
  /-- The stricter (promise) source structure `A`. -/
  src : RelStructure Rel arity D₁
  /-- The relaxed target structure `B`. -/
  tgt : RelStructure Rel arity D₂
  /-- The witnessing homomorphism `A → B`. -/
  hom : RelHom src tgt

namespace PCSPTemplate

variable {Rel : Type*} {arity : Rel → ℕ} {D D₁ D₂ V : Type*}

/-- View an ordinary CSP template `A` as the PCSP template `(A, A)` witnessed by `RelHom.id A`
([BartoBulinKrokhinOprsal2021], Definition 2.5, p. 9). -/
@[expose] def ofCSP (A : RelStructure Rel arity D) : PCSPTemplate Rel arity D D where
  src := A
  tgt := A
  hom := RelHom.id A

/-- Source structure of `PCSPTemplate.ofCSP A`. -/
@[simp, scoped grind =]
theorem ofCSP_src (A : RelStructure Rel arity D) : (ofCSP A).src = A :=
  rfl

/-- Target structure of `PCSPTemplate.ofCSP A`. -/
@[simp, scoped grind =]
theorem ofCSP_tgt (A : RelStructure Rel arity D) : (ofCSP A).tgt = A :=
  rfl

/-- Homomorphism of `PCSPTemplate.ofCSP A` is `RelHom.id A`. -/
@[simp, scoped grind =]
theorem ofCSP_hom (A : RelStructure Rel arity D) : (ofCSP A).hom = RelHom.id A :=
  rfl

/-- Construct a PCSP template over a common domain `D` from a family of subset promise relations
`P R ⊆ Q R` ([BrakensiekGuruswami2021], Definition 2.1, arXiv v2 PDF p. 10 / printed p. 8). -/
@[expose] def ofSubset (P Q : ∀ R : Rel, Set (Fin (arity R) → D))
    (hPQ : ∀ R, P R ⊆ Q R) : PCSPTemplate Rel arity D D where
  src := ⟨P⟩
  tgt := ⟨Q⟩
  hom := ⟨_root_.id, fun R _ ht => hPQ R ht⟩

/-- Source relation of `PCSPTemplate.ofSubset`. -/
@[simp, scoped grind =]
theorem ofSubset_src_rel (P Q : ∀ R : Rel, Set (Fin (arity R) → D)) (hPQ : ∀ R, P R ⊆ Q R)
    (R : Rel) : (ofSubset P Q hPQ).src.rel R = P R :=
  rfl

/-- Target relation of `PCSPTemplate.ofSubset`. -/
@[simp, scoped grind =]
theorem ofSubset_tgt_rel (P Q : ∀ R : Rel, Set (Fin (arity R) → D)) (hPQ : ∀ R, P R ⊆ Q R)
    (R : Rel) : (ofSubset P Q hPQ).tgt.rel R = Q R :=
  rfl

/-- Homomorphism of `PCSPTemplate.ofSubset` is the identity map. -/
@[simp, scoped grind =]
theorem ofSubset_hom_apply (P Q : ∀ R : Rel, Set (Fin (arity R) → D)) (hPQ : ∀ R, P R ⊆ Q R)
    (x : D) : (ofSubset P Q hPQ).hom x = x :=
  rfl

/-- List-valued CSP semantics of the source structure `T.src`. -/
noncomputable abbrev srcSem (T : PCSPTemplate Rel arity D₁ D₂) : Rel → List D₁ → Bool :=
  T.src.toSem

/-- List-valued CSP semantics of the target structure `T.tgt`. -/
noncomputable abbrev tgtSem (T : PCSPTemplate Rel arity D₁ D₂) : Rel → List D₂ → Bool :=
  T.tgt.toSem

/-- Every homomorphism into `T.src` composes with `T.hom` to a homomorphism into `T.tgt`. -/
theorem nonempty_tgt_of_src (T : PCSPTemplate Rel arity D₁ D₂)
    {I : RelStructure Rel arity V} (h : Nonempty (RelHom I T.src)) :
    Nonempty (RelHom I T.tgt) :=
  h.map fun f => T.hom.comp f

/-- Satisfiability of a CSP instance under `T.srcSem` implies satisfiability under `T.tgtSem`,
ensuring YES and NO instances of `PCSP(T)` are disjoint. -/
theorem satisfiable_tgtSem_of_srcSem (T : PCSPTemplate Rel arity D₁ D₂)
    {F : CSP Rel V} (h : F.Satisfiable T.srcSem) :
    F.Satisfiable T.tgtSem :=
  have hwf : F.WellFormed arity := RelStructure.wellFormed_of_satisfiable_toSem T.src h
  (RelStructure.nonempty_hom_ofCSP_iff hwf T.tgt).mp
    (T.nonempty_tgt_of_src ((RelStructure.nonempty_hom_ofCSP_iff hwf T.src).mpr h))

end PCSPTemplate

/-- A Boolean operation `f` is *folded* if negating all inputs negates the output
([BrakensiekGuruswami2021], Definition 2.6, arXiv v2 PDF p. 11 / printed p. 9). -/
def IsFolded {J : Type*} (f : (J → Bool) → Bool) : Prop :=
  ∀ x : J → Bool, f (fun j => !x j) = !f x

/-- Characterization of `IsFolded`. -/
theorem isFolded_iff {J : Type*} {f : (J → Bool) → Bool} :
    IsFolded f ↔ ∀ x : J → Bool, f (fun j => !x j) = !f x :=
  Iff.rfl

/-- An operation `f : (J → D) → D` is *idempotent* if it maps every constant tuple `(a, ..., a)`
to `a` ([BrakensiekGuruswami2021], Section 2.3, arXiv v2 PDF p. 12 / printed p. 10). -/
def IsIdempotent {D J : Type*} (f : (J → D) → D) : Prop :=
  ∀ a : D, f (fun _ => a) = a

/-- Characterization of `IsIdempotent`. -/
theorem isIdempotent_iff {D J : Type*} {f : (J → D) → D} :
    IsIdempotent f ↔ ∀ a : D, f (fun _ => a) = a :=
  Iff.rfl

/-- Extended relation alphabet adding binary Boolean inequality (`notRel`) and the two unary
Boolean constant relations (`constFalse`, `constTrue`) to enforce foldedness and idempotence
([BrakensiekGuruswami2021], Section 2.1 and Proposition 2.10, arXiv v2 PDF pp. 11, 13 / printed
pp. 9, 11). -/
inductive FoldedIdemRel (Rel : Type*) where
  /-- An original relation symbol from `Rel`. -/
  | orig (R : Rel)
  /-- The binary Boolean disequality relation `{(false, true), (true, false)}`. -/
  | notRel
  /-- The unary constant relation `{(false)}`. -/
  | constFalse
  /-- The unary constant relation `{(true)}`. -/
  | constTrue
  deriving DecidableEq, Repr

/-- Arity map for `FoldedIdemRel Rel`. -/
abbrev foldedIdemArity {Rel : Type*} (arity : Rel → ℕ) : FoldedIdemRel Rel → ℕ
  | .orig R => arity R
  | .notRel => 2
  | .constFalse => 1
  | .constTrue => 1

/-- Extend a Boolean relation family by `notRel`, `constFalse`, and `constTrue`. -/
private def foldedIdemRelInterp {Rel : Type*} {arity : Rel → ℕ}
    (P : ∀ R : Rel, Set (Fin (arity R) → Bool)) :
    ∀ R : FoldedIdemRel Rel, Set (Fin (foldedIdemArity arity R) → Bool)
  | .orig R => P R
  | .notRel => {t | t 0 ≠ t 1}
  | .constFalse => {t | t 0 = false}
  | .constTrue => {t | t 0 = true}

/-- Folded-idempotent Boolean PCSP template obtained by adjoining `notRel`, `constFalse`, and
`constTrue` to a subset Boolean template `P ⊆ Q` ([BrakensiekGuruswami2021], Section 2.1 and
Proposition 2.10, arXiv v2 PDF pp. 11, 13 / printed pp. 9, 11). -/
def PCSPTemplate.foldedIdempotentTemplate {Rel : Type*} (arity : Rel → ℕ)
    (P Q : ∀ R : Rel, Set (Fin (arity R) → Bool)) (hPQ : ∀ R, P R ⊆ Q R) :
    PCSPTemplate (FoldedIdemRel Rel) (foldedIdemArity arity) Bool Bool :=
  PCSPTemplate.ofSubset (foldedIdemRelInterp P) (foldedIdemRelInterp Q) fun R => by
    cases R with
    | orig R => exact hPQ R
    | notRel => exact Set.Subset.rfl
    | constFalse => exact Set.Subset.rfl
    | constTrue => exact Set.Subset.rfl

/-- Source interpretation of an original symbol in `PCSPTemplate.foldedIdempotentTemplate`. -/
@[simp, scoped grind =]
theorem PCSPTemplate.foldedIdempotentTemplate_src_orig {Rel : Type*} (arity : Rel → ℕ)
    (P Q : ∀ R : Rel, Set (Fin (arity R) → Bool)) (hPQ : ∀ R, P R ⊆ Q R) (R : Rel) :
    (PCSPTemplate.foldedIdempotentTemplate arity P Q hPQ).src.rel (.orig R) = P R := by
  rfl

/-- Target interpretation of an original symbol in `PCSPTemplate.foldedIdempotentTemplate`. -/
@[simp, scoped grind =]
theorem PCSPTemplate.foldedIdempotentTemplate_tgt_orig {Rel : Type*} (arity : Rel → ℕ)
    (P Q : ∀ R : Rel, Set (Fin (arity R) → Bool)) (hPQ : ∀ R, P R ⊆ Q R) (R : Rel) :
    (PCSPTemplate.foldedIdempotentTemplate arity P Q hPQ).tgt.rel (.orig R) = Q R := by
  rfl

/-- Source interpretation of `.notRel` in `PCSPTemplate.foldedIdempotentTemplate`. -/
@[simp, scoped grind =]
theorem PCSPTemplate.foldedIdempotentTemplate_src_notRel {Rel : Type*} (arity : Rel → ℕ)
    (P Q : ∀ R : Rel, Set (Fin (arity R) → Bool)) (hPQ : ∀ R, P R ⊆ Q R) :
    (PCSPTemplate.foldedIdempotentTemplate arity P Q hPQ).src.rel .notRel =
      {t : Fin 2 → Bool | t 0 ≠ t 1} := by
  rfl

/-- Target interpretation of `.notRel` in `PCSPTemplate.foldedIdempotentTemplate`. -/
@[simp, scoped grind =]
theorem PCSPTemplate.foldedIdempotentTemplate_tgt_notRel {Rel : Type*} (arity : Rel → ℕ)
    (P Q : ∀ R : Rel, Set (Fin (arity R) → Bool)) (hPQ : ∀ R, P R ⊆ Q R) :
    (PCSPTemplate.foldedIdempotentTemplate arity P Q hPQ).tgt.rel .notRel =
      {t : Fin 2 → Bool | t 0 ≠ t 1} := by
  rfl

/-- Source interpretation of `.constFalse` in `PCSPTemplate.foldedIdempotentTemplate`. -/
@[simp, scoped grind =]
theorem PCSPTemplate.foldedIdempotentTemplate_src_constFalse {Rel : Type*} (arity : Rel → ℕ)
    (P Q : ∀ R : Rel, Set (Fin (arity R) → Bool)) (hPQ : ∀ R, P R ⊆ Q R) :
    (PCSPTemplate.foldedIdempotentTemplate arity P Q hPQ).src.rel .constFalse =
      {t : Fin 1 → Bool | t 0 = false} := by
  rfl

/-- Target interpretation of `.constFalse` in `PCSPTemplate.foldedIdempotentTemplate`. -/
@[simp, scoped grind =]
theorem PCSPTemplate.foldedIdempotentTemplate_tgt_constFalse {Rel : Type*} (arity : Rel → ℕ)
    (P Q : ∀ R : Rel, Set (Fin (arity R) → Bool)) (hPQ : ∀ R, P R ⊆ Q R) :
    (PCSPTemplate.foldedIdempotentTemplate arity P Q hPQ).tgt.rel .constFalse =
      {t : Fin 1 → Bool | t 0 = false} := by
  rfl

/-- Source interpretation of `.constTrue` in `PCSPTemplate.foldedIdempotentTemplate`. -/
@[simp, scoped grind =]
theorem PCSPTemplate.foldedIdempotentTemplate_src_constTrue {Rel : Type*} (arity : Rel → ℕ)
    (P Q : ∀ R : Rel, Set (Fin (arity R) → Bool)) (hPQ : ∀ R, P R ⊆ Q R) :
    (PCSPTemplate.foldedIdempotentTemplate arity P Q hPQ).src.rel .constTrue =
      {t : Fin 1 → Bool | t 0 = true} := by
  rfl

/-- Target interpretation of `.constTrue` in `PCSPTemplate.foldedIdempotentTemplate`. -/
@[simp, scoped grind =]
theorem PCSPTemplate.foldedIdempotentTemplate_tgt_constTrue {Rel : Type*} (arity : Rel → ℕ)
    (P Q : ∀ R : Rel, Set (Fin (arity R) → Bool)) (hPQ : ∀ R, P R ⊆ Q R) :
    (PCSPTemplate.foldedIdempotentTemplate arity P Q hPQ).tgt.rel .constTrue =
      {t : Fin 1 → Bool | t 0 = true} := by
  rfl

/-- Homomorphism of `PCSPTemplate.foldedIdempotentTemplate` is the identity on `Bool`. -/
@[simp, scoped grind =]
theorem PCSPTemplate.foldedIdempotentTemplate_hom_apply {Rel : Type*} (arity : Rel → ℕ)
    (P Q : ∀ R : Rel, Set (Fin (arity R) → Bool)) (hPQ : ∀ R, P R ⊆ Q R) (b : Bool) :
    (PCSPTemplate.foldedIdempotentTemplate arity P Q hPQ).hom b = b := by
  rfl

/-! ### Promise polymorphisms and homomorphic relaxations -/

/-- An operation `f : (J → D₁) → D₂` is a promise polymorphism of `T` when applying `f`
coordinatewise to any `J`-indexed family of tuples in `T.src.rel R` yields a tuple in `T.tgt.rel R`
([BartoBulinKrokhinOprsal2021], Definition 2.15, p. 12; [BrakensiekGuruswami2021], Definition 2.4,
arXiv v2 PDF p. 11 / printed p. 9). -/
def IsPromisePolymorphism {Rel : Type*} {arity : Rel → ℕ} {D₁ D₂ J : Type*}
    (T : PCSPTemplate Rel arity D₁ D₂) (f : (J → D₁) → D₂) : Prop :=
  ∀ R (M : J → Fin (arity R) → D₁), (∀ j, M j ∈ T.src.rel R) →
    (fun i => f (fun j => M j i)) ∈ T.tgt.rel R

/-- Unfolding lemma for `IsPromisePolymorphism`. -/
theorem isPromisePolymorphism_iff {Rel : Type*} {arity : Rel → ℕ} {D₁ D₂ J : Type*}
    {T : PCSPTemplate Rel arity D₁ D₂} {f : (J → D₁) → D₂} :
    IsPromisePolymorphism T f ↔
      ∀ R (M : J → Fin (arity R) → D₁), (∀ j, M j ∈ T.src.rel R) →
        (fun i => f (fun j => M j i)) ∈ T.tgt.rel R :=
  Iff.rfl

/-- View a promise polymorphism as a relational homomorphism from the direct power `T.src.pow J`
to `T.tgt` ([BartoBulinKrokhinOprsal2021], Definition 2.15, p. 12). -/
@[expose] def IsPromisePolymorphism.toRelHom {Rel : Type*} {arity : Rel → ℕ} {D₁ D₂ J : Type*}
    {T : PCSPTemplate Rel arity D₁ D₂} {f : (J → D₁) → D₂}
    (hf : IsPromisePolymorphism T f) : RelHom (T.src.pow J) T.tgt where
  toFun := f
  map_rel' R M hM := (isPromisePolymorphism_iff.mp hf) R (fun j i => M i j)
    ((T.src.mem_pow_iff J).mp hM)

/-- Applying `IsPromisePolymorphism.toRelHom` agrees with `f`. -/
@[simp, scoped grind =]
theorem IsPromisePolymorphism.toRelHom_apply {Rel : Type*} {arity : Rel → ℕ} {D₁ D₂ J : Type*}
    {T : PCSPTemplate Rel arity D₁ D₂} {f : (J → D₁) → D₂}
    (hf : IsPromisePolymorphism T f) (x : J → D₁) :
    hf.toRelHom x = f x :=
  rfl

/-- Every homomorphism `T.src.pow J → T.tgt` is a promise polymorphism of `T`. -/
theorem RelHom.isPromisePolymorphism {Rel : Type*} {arity : Rel → ℕ} {D₁ D₂ J : Type*}
    {T : PCSPTemplate Rel arity D₁ D₂} (h : RelHom (T.src.pow J) T.tgt) :
    IsPromisePolymorphism T h :=
  fun R M hM => h.map_rel' R (fun i j => M j i) hM

/-- Promise polymorphisms of `T` are precisely the underlying functions of homomorphisms
`T.src.pow J → T.tgt`. -/
theorem isPromisePolymorphism_iff_relHom {Rel : Type*} {arity : Rel → ℕ} {D₁ D₂ J : Type*}
    (T : PCSPTemplate Rel arity D₁ D₂) (f : (J → D₁) → D₂) :
    IsPromisePolymorphism T f ↔ ∃ h : RelHom (T.src.pow J) T.tgt, h.toFun = f :=
  ⟨fun hf => ⟨hf.toRelHom, rfl⟩, fun ⟨h, hh⟩ => hh ▸ h.isPromisePolymorphism⟩

/-- On an ordinary CSP template `A = B`, promise polymorphisms coincide with
`Cslib.Logic.PL.CSP.HasPolymorphism` ([BartoBulinKrokhinOprsal2021], Definition 2.15, p. 12). -/
theorem isPromisePolymorphism_ofCSP_iff_hasPolymorphism {Rel : Type*} {arity : Rel → ℕ}
    {D J : Type*} (sem : Rel → List D → Bool) (f : (J → D) → D) :
    IsPromisePolymorphism (PCSPTemplate.ofCSP (RelStructure.ofSem arity sem)) f ↔
      CSP.HasPolymorphism arity sem f :=
  Iff.rfl

/-- Composing a coordinate projection with `T.hom` always yields a promise polymorphism of `T`. -/
theorem isPromisePolymorphism_hom_proj {Rel : Type*} {arity : Rel → ℕ} {D₁ D₂ J : Type*}
    (T : PCSPTemplate Rel arity D₁ D₂) (j : J) :
    IsPromisePolymorphism T (fun x : J → D₁ => T.hom (x j)) :=
  (T.hom.comp (T.src.powProj j)).isPromisePolymorphism

/-- Every projection is a promise polymorphism of any subset PCSP template
([BrakensiekGuruswami2021], Section 2.1, arXiv v2 PDF p. 11 / printed p. 9). -/
theorem isPromisePolymorphism_ofSubset_proj {Rel : Type*} {arity : Rel → ℕ} {D J : Type*}
    (P Q : ∀ R : Rel, Set (Fin (arity R) → D)) (hPQ : ∀ R, P R ⊆ Q R) (j : J) :
    IsPromisePolymorphism (PCSPTemplate.ofSubset P Q hPQ) (fun x : J → D => x j) :=
  isPromisePolymorphism_hom_proj (PCSPTemplate.ofSubset P Q hPQ) j

/-- Promise polymorphisms are closed under taking minors along any index map `π : J₁ → J₂`
([BartoBulinKrokhinOprsal2021], Definition 2.19, p. 12). -/
theorem IsPromisePolymorphism.minor {Rel : Type*} {arity : Rel → ℕ} {D₁ D₂ J₁ J₂ : Type*}
    {T : PCSPTemplate Rel arity D₁ D₂} {f : (J₁ → D₁) → D₂}
    (hf : IsPromisePolymorphism T f) (π : J₁ → J₂) :
    IsPromisePolymorphism T (fun x : J₂ → D₁ => f (x ∘ π)) :=
  (hf.toRelHom.comp (T.src.powReindex π)).isPromisePolymorphism

/-- Exact polymorphism characterization of `PCSPTemplate.foldedIdempotentTemplate`: its promise
polymorphisms are precisely the folded, idempotent promise polymorphisms of the underlying subset
template ([BrakensiekGuruswami2021], Definition 2.6 and Proposition 2.10, arXiv v2 PDF pp. 11, 13
/ printed pp. 9, 11). -/
theorem isPromisePolymorphism_foldedIdempotentTemplate_iff {Rel : Type*} {arity : Rel → ℕ}
    {J : Type*} (P Q : ∀ R : Rel, Set (Fin (arity R) → Bool)) (hPQ : ∀ R, P R ⊆ Q R)
    (f : (J → Bool) → Bool) :
    IsPromisePolymorphism (PCSPTemplate.foldedIdempotentTemplate arity P Q hPQ) f ↔
      IsPromisePolymorphism (PCSPTemplate.ofSubset P Q hPQ) f ∧
        IsFolded f ∧ IsIdempotent f := by
  constructor
  · intro hf
    refine ⟨fun R M hM => hf (.orig R) M hM, ?_, ?_⟩
    · intro x
      have hnot := hf .notRel (fun j i => if i = 0 then x j else !x j) (fun j => by
        change (if (0 : Fin 2) = 0 then x j else !x j) ≠ (if (1 : Fin 2) = 0 then x j else !x j)
        simp)
      have hne : f x ≠ f (fun j => !x j) := by
        simpa [PCSPTemplate.foldedIdempotentTemplate_tgt_notRel] using hnot
      cases hx : f x <;> cases hnx : f (fun j => !x j) <;> simp_all
    · intro b
      cases b with
      | false =>
        exact hf .constFalse (fun _ _ => false) (fun _ => rfl)
      | true =>
        exact hf .constTrue (fun _ _ => true) (fun _ => rfl)
  · rintro ⟨hf, hfold, hidem⟩ R M hM
    cases R with
    | orig R => exact hf R M hM
    | notRel =>
      have hflip : (fun j => M j 1) = (fun j => !M j 0) := by
        funext j
        have hne : M j 0 ≠ M j 1 := hM j
        cases h0 : M j 0 <;> cases h1 : M j 1 <;> simp_all
      change f (fun j => M j 0) ≠ f (fun j => M j 1)
      rw [hflip, hfold]
      exact (Bool.not_ne_self _).symm
    | constFalse =>
      have h0 : (fun j => M j 0) = (fun _ => false) := funext fun j => hM j
      change f (fun j => M j 0) = false
      rw [h0]
      exact hidem false
    | constTrue =>
      have h1 : (fun j => M j 0) = (fun _ => true) := funext fun j => hM j
      change f (fun j => M j 0) = true
      rw [h1]
      exact hidem true

/-- A homomorphic relaxation from `T₁` to `T₂` consists of homomorphisms `T₂.src → T₁.src` and
`T₁.tgt → T₂.tgt` ([BartoBulinKrokhinOprsal2021], Definition 4.6, p. 25). -/
structure HomRelaxation {Rel : Type*} {arity : Rel → ℕ} {A₁ B₁ A₂ B₂ : Type*}
    (T₁ : PCSPTemplate Rel arity A₁ B₁) (T₂ : PCSPTemplate Rel arity A₂ B₂) where
  /-- Homomorphism strengthening the source structure from `T₂.src` into `T₁.src`. -/
  homSrc : RelHom T₂.src T₁.src
  /-- Homomorphism relaxing the target structure from `T₁.tgt` into `T₂.tgt`. -/
  homTgt : RelHom T₁.tgt T₂.tgt

/-- Promise polymorphisms transport forward along any homomorphic relaxation
([BartoBulinKrokhinOprsal2021], Lemma 4.8(1), p. 25). -/
theorem IsPromisePolymorphism.of_homRelaxation {Rel : Type*} {arity : Rel → ℕ}
    {A₁ B₁ A₂ B₂ J : Type*} {T₁ : PCSPTemplate Rel arity A₁ B₁}
    {T₂ : PCSPTemplate Rel arity A₂ B₂} (r : HomRelaxation T₁ T₂)
    {f : (J → A₁) → B₁} (hf : IsPromisePolymorphism T₁ f) :
    IsPromisePolymorphism T₂ (fun x : J → A₂ => r.homTgt (f (r.homSrc ∘ x))) :=
  ((r.homTgt.comp hf.toRelHom).comp (RelStructure.powMap r.homSrc J)).isPromisePolymorphism

/-! ### Canonical concrete PCSP templates -/

/-- The Boolean 1-in-3 relation `{(1, 0, 0), (0, 1, 0), (0, 0, 1)}`
([BartoBulinKrokhinOprsal2021], Example 2.8, p. 10). -/
def oneInThreeRel : Set (Fin 3 → Bool) :=
  {t | (t 0).toNat + (t 1).toNat + (t 2).toNat = 1}

/-- Membership characterization of `oneInThreeRel`. -/
@[simp, scoped grind =]
theorem mem_oneInThreeRel_iff {t : Fin 3 → Bool} :
    t ∈ oneInThreeRel ↔ (t 0).toNat + (t 1).toNat + (t 2).toNat = 1 :=
  Iff.rfl

/-- The ternary not-all-equal relation `D³ \ {(a, a, a) | a ∈ D}` on any domain `D`
([BartoBulinKrokhinOprsal2021], Examples 2.8 and 2.11, pp. 10-11). -/
def naeRel (D : Type*) : Set (Fin 3 → D) :=
  {t | ¬(t 0 = t 1 ∧ t 1 = t 2)}

/-- Membership characterization of `naeRel`. -/
@[simp, scoped grind =]
theorem mem_naeRel_iff {D : Type*} {t : Fin 3 → D} :
    t ∈ naeRel D ↔ ¬(t 0 = t 1 ∧ t 1 = t 2) :=
  Iff.rfl

/-- Every 1-in-3 Boolean triple is not-all-equal. -/
theorem oneInThreeRel_subset_naeRel : oneInThreeRel ⊆ naeRel Bool := by
  intro t ht ⟨h01, h12⟩
  rw [mem_oneInThreeRel_iff, h01, h12] at ht
  cases h2 : t 2 <;> simp [h2] at ht

/-- The Boolean 1-in-3 relational structure `T = ({0, 1}; 1-in-3)`
([BartoBulinKrokhinOprsal2021], Example 2.8, p. 10). -/
@[expose] def oneInThreeStruct : RelStructure Unit (fun _ => 3) Bool where
  rel _ := oneInThreeRel

/-- The Boolean not-all-equal relational structure `H_2 = ({0, 1}; NAE_2)`
([BartoBulinKrokhinOprsal2021], Example 2.8, p. 10). -/
@[expose] def naeStruct : RelStructure Unit (fun _ => 3) Bool where
  rel _ := naeRel Bool

/-- The canonical tractable promise CSP template `(T, H_2)` for 1-in-3 vs. Not-All-Equal SAT
([BartoBulinKrokhinOprsal2021], Example 2.8, p. 10). -/
@[expose] def oneInThreeVsNAE : PCSPTemplate Unit (fun _ => 3) Bool Bool :=
  PCSPTemplate.ofSubset (fun _ => oneInThreeRel) (fun _ => naeRel Bool) fun _ =>
    oneInThreeRel_subset_naeRel

private theorem oneInThree_pol_false {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsPromisePolymorphism (PCSPTemplate.ofCSP oneInThreeStruct) f) :
    f (fun _ => false) = false ∧ f (fun _ => true) = true := by
  have h := hf () (fun _ i => decide (i = 2)) (fun _ => by
    simp [PCSPTemplate.ofCSP_src, oneInThreeStruct, mem_oneInThreeRel_iff])
  rw [PCSPTemplate.ofCSP_tgt, oneInThreeStruct, mem_oneInThreeRel_iff] at h
  have h0 : (fun _ : Fin n => decide ((0 : Fin 3) = 2)) = fun _ => false := rfl
  have h1 : (fun _ : Fin n => decide ((1 : Fin 3) = 2)) = fun _ => false := rfl
  have h2 : (fun _ : Fin n => decide ((2 : Fin 3) = 2)) = fun _ => true := rfl
  rw [h0, h1, h2] at h
  cases hf0 : f (fun _ => false) <;> cases hf1 : f (fun _ => true) <;> simp_all

private theorem oneInThree_pol_disjoint {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsPromisePolymorphism (PCSPTemplate.ofCSP oneInThreeStruct) f)
    {x y : Fin n → Bool} (hxy : ∀ j, !(x j && y j) = true) :
    (f x).toNat + (f y).toNat + (f (fun j => !(x j || y j))).toNat = 1 := by
  refine hf () (fun j i => match i with | 0 => x j | 1 => y j | 2 => !(x j || y j)) fun j => ?_
  have hj := hxy j
  cases hx : x j <;> cases hy : y j <;> simp_all [oneInThreeStruct, oneInThreeRel]

private theorem oneInThree_pol_folded {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsPromisePolymorphism (PCSPTemplate.ofCSP oneInThreeStruct) f) :
    IsFolded f := by
  intro x
  have h0 := (oneInThree_pol_false hf).1
  have h := oneInThree_pol_disjoint hf (x := x) (y := fun j => !x j) (fun j => by cases x j <;> rfl)
  have hor : (fun j => !(x j || !x j)) = fun _ => false := funext fun j => by cases x j <;> rfl
  rw [hor, h0] at h
  cases hfx : f x <;> cases hfnx : f (fun j => !x j) <;> simp_all

private theorem oneInThree_pol_disjoint_or {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsPromisePolymorphism (PCSPTemplate.ofCSP oneInThreeStruct) f)
    {x y : Fin n → Bool} (hxy : ∀ j, !(x j && y j) = true) :
    f (fun j => x j || y j) = (f x || f y) ∧ ¬(f x = true ∧ f y = true) := by
  have h := oneInThree_pol_disjoint hf hxy
  rw [oneInThree_pol_folded hf (fun j => x j || y j)] at h
  cases hfx : f x <;> cases hfy : f y <;> cases hfxy : f (fun j => x j || y j) <;> simp_all

private theorem oneInThree_pol_eval_finset {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsPromisePolymorphism (PCSPTemplate.ofCSP oneInThreeStruct) f) (s : Finset (Fin n)) :
    f (fun j => decide (j ∈ s)) = true ↔ ∃ i ∈ s, f (fun j => decide (j = i)) = true := by
  induction s using Finset.induction_on with
  | empty =>
    simpa [show (fun _ : Fin n => false) = fun j => decide (j ∈ (∅ : Finset (Fin n))) by rfl]
      using (oneInThree_pol_false hf).1
  | @insert a s ha ih =>
    have hdisj : ∀ j : Fin n, !(decide (j = a) && decide (j ∈ s)) = true := fun j => by
      by_cases hja : j = a
      · subst hja
        simp [ha]
      · simp [hja]
    have hsplit : (fun j => decide (j ∈ insert a s)) =
        (fun j => decide (j = a) || decide (j ∈ s)) := by
      funext j
      simp [Finset.mem_insert]
    rw [hsplit, (oneInThree_pol_disjoint_or hf hdisj).1, Bool.or_eq_true, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

/-- Every polymorphism of the Boolean 1-in-3 structure `T` is a coordinate projection
([BartoBulinKrokhinOprsal2021], Example 2.17, p. 12). Holds for all `n : ℕ`, including `n = 0`
where both sides are false. -/
theorem isPromisePolymorphism_oneInThree_iff_proj {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsPromisePolymorphism (PCSPTemplate.ofCSP oneInThreeStruct) f ↔
      ∃ i : Fin n, ∀ x : Fin n → Bool, f x = x i := by
  constructor
  · intro hf
    have huniv : f (fun j => decide (j ∈ (Finset.univ : Finset (Fin n)))) = true := by
      simpa using (oneInThree_pol_false hf).2
    obtain ⟨i, _, hi⟩ := (oneInThree_pol_eval_finset hf Finset.univ).mp huniv
    refine ⟨i, fun x => Bool.eq_iff_iff.mpr ?_⟩
    have hx : x = fun j => decide (j ∈ Finset.univ.filter fun k => x k = true) := by
      funext j
      simp
    rw [hx, oneInThree_pol_eval_finset hf]
    constructor
    · rintro ⟨k, hk, hfk⟩
      by_cases hki : k = i
      · subst hki
        simpa using hk
      · exfalso
        have hdisj : ∀ j : Fin n, !(decide (j = k) && decide (j = i)) = true := fun j => by
          by_cases hjk : j = k
          · subst hjk
            simp [hki]
          · simp [hjk]
        exact (oneInThree_pol_disjoint_or hf hdisj).2 ⟨hfk, hi⟩
    · intro hxi
      exact ⟨i, by simpa using hxi, hi⟩
  · rintro ⟨i, hi⟩
    have hfun : f = fun x : Fin n → Bool => x i := funext hi
    rw [hfun]
    exact isPromisePolymorphism_hom_proj (PCSPTemplate.ofCSP oneInThreeStruct) i

/-- The `(2k + 1)`-ary Alternating-Threshold Boolean operation `AT_{2k+1}`
([BrakensiekGuruswami2021], Section 2.1, arXiv v2 PDF p. 12 / printed p. 10;
[BartoBulinKrokhinOprsal2021], Example 7.18, p. 50):
returns `true` iff `x_0 - x_1 + x_2 - ... + x_{2k} > 0`. -/
@[expose] def alternatingThreshold (k : ℕ) (x : Fin (2 * k + 1) → Bool) : Bool :=
  decide (0 < ∑ i : Fin (2 * k + 1), if i.val % 2 = 0 then (x i).toInt else -(x i).toInt)

/-- Characterization of when `alternatingThreshold k x` equals `true`. -/
@[simp, scoped grind =]
theorem alternatingThreshold_eq_true_iff (k : ℕ) (x : Fin (2 * k + 1) → Bool) :
    alternatingThreshold k x = true ↔
      0 < ∑ i : Fin (2 * k + 1), if i.val % 2 = 0 then (x i).toInt else -(x i).toInt := by
  simp [alternatingThreshold]

private theorem sum_alternating_sign (k : ℕ) :
    (∑ i : Fin (2 * k + 1), if i.val % 2 = 0 then (1 : ℤ) else -1) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
    have h2 : (2 * k + 1 + 1) % 2 = 0 := by omega
    simp only [h1, h2, ↓reduceIte]
    omega

/-- Every odd-arity Alternating-Threshold operation `AT_{2k+1}` is folded. -/
theorem isFolded_alternatingThreshold (k : ℕ) : IsFolded (alternatingThreshold k) := by
  intro x
  rw [Bool.eq_iff_iff, alternatingThreshold_eq_true_iff, Bool.not_eq_true',
    ← Bool.not_eq_true, alternatingThreshold_eq_true_iff]
  have hsum :
      (∑ i : Fin (2 * k + 1), if i.val % 2 = 0 then (!x i).toInt else -(!x i).toInt) +
      (∑ i : Fin (2 * k + 1), if i.val % 2 = 0 then (x i).toInt else -(x i).toInt) = 1 := by
    rw [← Finset.sum_add_distrib, ← sum_alternating_sign k]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> cases x i <;> decide
  omega

/-- Every odd-arity Alternating-Threshold operation `AT_{2k+1}` is idempotent. -/
theorem isIdempotent_alternatingThreshold (k : ℕ) : IsIdempotent (alternatingThreshold k) := by
  intro b
  cases b with
  | false =>
    rw [← Bool.not_eq_true, alternatingThreshold_eq_true_iff]
    simp
  | true =>
    rw [alternatingThreshold_eq_true_iff]
    have h : (∑ i : Fin (2 * k + 1),
        if i.val % 2 = 0 then true.toInt else -true.toInt) = 1 := by
      simpa using sum_alternating_sign k
    omega

/-- Every odd-arity Alternating-Threshold operation `AT_{2k+1}` (defined in
[BartoBulinKrokhinOprsal2021], Example 7.18, p. 50; [BrakensiekGuruswami2021], Section 2.1,
arXiv v2 PDF p. 12 / printed p. 10) is a promise polymorphism of `oneInThreeVsNAE`. -/
theorem isPromisePolymorphism_oneInThreeVsNAE_alternatingThreshold (k : ℕ) :
    IsPromisePolymorphism oneInThreeVsNAE (alternatingThreshold k) := by
  intro _ M hM
  rw [oneInThreeVsNAE, PCSPTemplate.ofSubset_tgt_rel, mem_naeRel_iff]
  let S : Fin 3 → ℤ := fun r =>
    ∑ j : Fin (2 * k + 1), if j.val % 2 = 0 then (M j r).toInt else -(M j r).toInt
  have hS : S 0 + S 1 + S 2 = 1 := by
    simp only [S, ← Finset.sum_add_distrib]
    rw [← sum_alternating_sign k]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (M j 0).toNat + (M j 1).toNat + (M j 2).toNat = 1 := hM j
    split_ifs <;> cases h0 : M j 0 <;> cases h1 : M j 1 <;> cases h2 : M j 2 <;> simp_all
  rintro ⟨h01, h12⟩
  cases hb : alternatingThreshold k (fun j => M j 0) with
  | false =>
    have hb1 : alternatingThreshold k (fun j => M j 1) = false := h01.symm.trans hb
    have hb2 : alternatingThreshold k (fun j => M j 2) = false := h12.symm.trans hb1
    have hc0 : ¬0 < S 0 := by simpa [S, alternatingThreshold] using hb
    have hc1 : ¬0 < S 1 := by simpa [S, alternatingThreshold] using hb1
    have hc2 : ¬0 < S 2 := by simpa [S, alternatingThreshold] using hb2
    omega
  | true =>
    have hb1 : alternatingThreshold k (fun j => M j 1) = true := h01.symm.trans hb
    have hb2 : alternatingThreshold k (fun j => M j 2) = true := h12.symm.trans hb1
    have hc0 : 0 < S 0 := by simpa [S, alternatingThreshold] using hb
    have hc1 : 0 < S 1 := by simpa [S, alternatingThreshold] using hb1
    have hc2 : 0 < S 2 := by simpa [S, alternatingThreshold] using hb2
    omega

/-- For `k ≥ 1`, `AT_{2k+1}` is not a projection and therefore not a polymorphism of `T`. -/
theorem not_isPromisePolymorphism_oneInThree_alternatingThreshold {k : ℕ} (hk : 1 ≤ k) :
    ¬IsPromisePolymorphism (PCSPTemplate.ofCSP oneInThreeStruct) (alternatingThreshold k) := by
  rw [isPromisePolymorphism_oneInThree_iff_proj]
  rintro ⟨i, hi⟩
  have hlt2 : 2 < 2 * k + 1 := by omega
  let i0 : Fin (2 * k + 1) := 0
  let i2 : Fin (2 * k + 1) := ⟨2, hlt2⟩
  let e0 : Fin (2 * k + 1) → Bool := fun j => decide (j = i0)
  let e2 : Fin (2 * k + 1) → Bool := fun j => decide (j = i2)
  have he0 : alternatingThreshold k e0 = true := by
    rw [alternatingThreshold_eq_true_iff,
      Finset.sum_eq_single i0 (fun j _ hj => by simp [e0, hj])
        (fun h => (h (Finset.mem_univ _)).elim)]
    simp [e0, i0]
  have he2 : alternatingThreshold k e2 = true := by
    rw [alternatingThreshold_eq_true_iff,
      Finset.sum_eq_single i2 (fun j _ hj => by simp [e2, hj])
        (fun h => (h (Finset.mem_univ _)).elim)]
    simp [e2, i2]
  have hi0 : i = i0 := of_decide_eq_true ((hi e0).symm.trans he0)
  have hi2 : i = i2 := of_decide_eq_true ((hi e2).symm.trans he2)
  have hval := congrArg Fin.val (hi0.symm.trans hi2)
  simp [i0, i2] at hval

/-- The `k`-clique relational structure `K_k = (Fin k; ≠)`
([BartoBulinKrokhinOprsal2021], Example 2.9, p. 10). -/
@[expose] def cliqueStruct (k : ℕ) : RelStructure Unit (fun _ => 2) (Fin k) where
  rel _ := {t | t 0 ≠ t 1}

/-- Membership in the edge relation of `cliqueStruct k`. -/
@[simp, scoped grind =]
theorem mem_cliqueStruct_iff (k : ℕ) {t : Fin 2 → Fin k} :
    t ∈ (cliqueStruct k).rel () ↔ t 0 ≠ t 1 :=
  Iff.rfl

/-- The approximate graph coloring PCSP template `(K_k, K_c)` for `k ≤ c`
([BartoBulinKrokhinOprsal2021], Example 2.9, p. 10). -/
@[expose] def approxColoring (k c : ℕ) (hkc : k ≤ c) :
    PCSPTemplate Unit (fun _ => 2) (Fin k) (Fin c) where
  src := cliqueStruct k
  tgt := cliqueStruct c
  hom := ⟨Fin.castLE hkc, fun _ _ ht h => ht (Fin.castLE_injective hkc h)⟩

/-- Polymorphisms of `(K_k, K_c)` are precisely proper `c`-colorings of the direct power `K_k ^ J`
([BartoBulinKrokhinOprsal2021], Example 2.18, p. 12). -/
theorem isPromisePolymorphism_approxColoring_iff {k c : ℕ} (hkc : k ≤ c) {J : Type*}
    (f : (J → Fin k) → Fin c) :
    IsPromisePolymorphism (approxColoring k c hkc) f ↔
      ∀ x y : J → Fin k, (∀ j, x j ≠ y j) → f x ≠ f y := by
  constructor
  · intro hf x y hxy
    exact hf () (fun j i => if i = 0 then x j else y j) (fun j => hxy j)
  · intro hf _ M hM
    exact hf (fun j => M j 0) (fun j => M j 1) hM

/-- The `k`-color 3-uniform hypergraph coloring structure `H_k = (Fin k; NAE_k)`
([BartoBulinKrokhinOprsal2021], Example 2.11, p. 11). -/
@[expose] def hypergraphNAEStruct (k : ℕ) : RelStructure Unit (fun _ => 3) (Fin k) where
  rel _ := naeRel (Fin k)

/-- Membership in the hyperedge relation of `hypergraphNAEStruct k`. -/
@[simp, scoped grind =]
theorem mem_hypergraphNAEStruct_iff (k : ℕ) {t : Fin 3 → Fin k} :
    t ∈ (hypergraphNAEStruct k).rel () ↔ ¬(t 0 = t 1 ∧ t 1 = t 2) :=
  Iff.rfl

/-- The approximate 3-uniform hypergraph coloring PCSP template `(H_k, H_c)` for `k ≤ c`
([BartoBulinKrokhinOprsal2021], Example 2.11, p. 11). -/
@[expose] def approxHypergraphColoring (k c : ℕ) (hkc : k ≤ c) :
    PCSPTemplate Unit (fun _ => 3) (Fin k) (Fin c) where
  src := hypergraphNAEStruct k
  tgt := hypergraphNAEStruct c
  hom := ⟨Fin.castLE hkc, fun _ _ ht => (mem_hypergraphNAEStruct_iff c).mpr fun ⟨h01, h12⟩ =>
    (mem_hypergraphNAEStruct_iff k).mp ht
      ⟨Fin.castLE_injective hkc h01, Fin.castLE_injective hkc h12⟩⟩

/-- Polymorphisms of `(H_k, H_c)` send any three coordinatewise non-monochromatic tuples in
`Fin k` to a non-monochromatic triple in `Fin c`. -/
theorem isPromisePolymorphism_approxHypergraphColoring_iff {k c : ℕ} (hkc : k ≤ c) {J : Type*}
    (f : (J → Fin k) → Fin c) :
    IsPromisePolymorphism (approxHypergraphColoring k c hkc) f ↔
      ∀ x y z : J → Fin k, (∀ j, ¬(x j = y j ∧ y j = z j)) →
        ¬(f x = f y ∧ f y = f z) := by
  constructor
  · intro hf x y z hxyz
    exact hf () (fun j i => match i with | 0 => x j | 1 => y j | 2 => z j) (fun j => hxyz j)
  · intro hf _ M hM
    exact hf (fun j => M j 0) (fun j => M j 1) (fun j => M j 2) hM

/-- The undirected `n`-cycle graph `C_n` on `Fin n` with edges between adjacent residues modulo `n`
([BartoBulinKrokhinOprsal2021], Example 2.10, pp. 10-11). -/
@[expose] def cycleStruct (n : ℕ) : RelStructure Unit (fun _ => 2) (Fin n) where
  rel _ := {t | (t 0).val + 1 = (t 1).val ∨ (t 1).val + 1 = (t 0).val ∨
    ((t 0).val + 1 = n ∧ (t 1).val = 0) ∨ ((t 1).val + 1 = n ∧ (t 0).val = 0)}

/-- Membership in the edge relation of `cycleStruct n`. -/
@[simp, scoped grind =]
theorem mem_cycleStruct_iff (n : ℕ) {t : Fin 2 → Fin n} :
    t ∈ (cycleStruct n).rel () ↔
      (t 0).val + 1 = (t 1).val ∨ (t 1).val + 1 = (t 0).val ∨
      ((t 0).val + 1 = n ∧ (t 1).val = 0) ∨ ((t 1).val + 1 = n ∧ (t 0).val = 0) :=
  Iff.rfl

/-- The odd-cycle vs. 3-clique approximate graph homomorphism template `(C_{2m+1}, K_3)` for
`m ≥ 1`, including `(C_5, K_3)` at `m = 2`
([BartoBulinKrokhinOprsal2021], Example 2.10, pp. 10-11). -/
@[expose] def oddCycleVsClique (m : ℕ) (hm : 1 ≤ m) :
    PCSPTemplate Unit (fun _ => 2) (Fin (2 * m + 1)) (Fin 3) where
  src := cycleStruct (2 * m + 1)
  tgt := cliqueStruct 3
  hom :=
    ⟨fun i => if i.val = 2 * m then ⟨2, by omega⟩ else ⟨i.val % 2, by omega⟩, by
      intro _ t ht h
      have h0lt := (t 0).isLt
      have h1lt := (t 1).isLt
      have hv : (if (t 0).val = 2 * m then (2 : ℕ) else (t 0).val % 2) =
          (if (t 1).val = 2 * m then (2 : ℕ) else (t 1).val % 2) := by
        have hv' := congrArg Fin.val h
        simp only [Function.comp_apply] at hv'
        split_ifs at hv' ⊢ <;> exact hv'
      rcases ht with h1 | h2 | ⟨h3, h4⟩ | ⟨h5, h6⟩ <;> split_ifs at hv <;> omega⟩

/-- The canonical `(C_5, K_3)` approximate graph homomorphism template
([BartoBulinKrokhinOprsal2021], Example 2.10, pp. 10-11). -/
abbrev c5VsK3 : PCSPTemplate Unit (fun _ => 2) (Fin 5) (Fin 3) :=
  oddCycleVsClique 2 (by omega)

/-- No odd cycle `C_{2m+1}` admits a 2-coloring (homomorphism to `K_2`), witnessing that
`oddCycleVsClique` is non-bipartite. -/
theorem not_nonempty_relHom_oddCycle_clique2 (m : ℕ) :
    ¬Nonempty (RelHom (cycleStruct (2 * m + 1)) (cliqueStruct 2)) := by
  rintro ⟨h⟩
  have hstep : ∀ k (hk : k < 2 * m + 1),
      (h ⟨k, hk⟩).val = ((h ⟨0, by omega⟩).val + k) % 2 := by
    intro k
    induction k with
    | zero =>
      intro _
      have := (h ⟨0, by omega⟩).isLt
      omega
    | succ k ih =>
      intro hk
      have hk' : k < 2 * m + 1 := by omega
      have hedge : (fun i : Fin 2 => if i = 0 then (⟨k, hk'⟩ : Fin (2 * m + 1))
          else ⟨k + 1, hk⟩) ∈ (cycleStruct (2 * m + 1)).rel () := Or.inl rfl
      have hne : h ⟨k, hk'⟩ ≠ h ⟨k + 1, hk⟩ := h.map_rel hedge
      have hprev := ih hk'
      have hlt1 := (h ⟨k, hk'⟩).isLt
      have hlt2 := (h ⟨k + 1, hk⟩).isLt
      have hne_val : (h ⟨k, hk'⟩).val ≠ (h ⟨k + 1, hk⟩).val := fun hv => hne (Fin.ext hv)
      omega
  have hwrap : (fun i : Fin 2 => if i = 0 then (⟨2 * m, by omega⟩ : Fin (2 * m + 1))
      else ⟨0, by omega⟩) ∈ (cycleStruct (2 * m + 1)).rel () := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hne : h ⟨2 * m, by omega⟩ ≠ h ⟨0, by omega⟩ := h.map_rel hwrap
  have hlast := hstep (2 * m) (by omega)
  have hlt0 := (h ⟨0, by omega⟩).isLt
  exact hne (Fin.ext (by omega))

/-! ### Non-vacuity and boundary witnesses -/

-- Boundary check: `RelStructure.ofCSP` omits constraints with wrong scope length, showing why
-- `F.WellFormed arity` is required in `nonempty_hom_ofCSP_ofSem_iff`.
private example :
    let F : CSP Unit ℕ := [⟨(), [0]⟩]
    let sem : Unit → List Bool → Bool := fun _ _ => false
    Nonempty (RelHom (RelStructure.ofCSP (fun _ => 3) F) (RelStructure.ofSem (fun _ => 3) sem)) ∧
      ¬F.Satisfiable sem := by
  refine ⟨⟨⟨fun _ => false, fun _ t ht => ?_⟩⟩, ?_⟩
  · exfalso
    have hlen := congrArg List.length (List.mem_singleton.mp ht |> congrArg Constraint.scope)
    simp at hlen
  · rintro ⟨σ, hσ⟩
    simp [CSP.eval, Constraint.eval] at hσ

-- Witness: `AT_3` lies in `Pol(1-in-3, NAE)` but not in `Pol(1-in-3)`.
private example :
    IsPromisePolymorphism oneInThreeVsNAE (alternatingThreshold 1) ∧
      ¬IsPromisePolymorphism (PCSPTemplate.ofCSP oneInThreeStruct) (alternatingThreshold 1) :=
  ⟨isPromisePolymorphism_oneInThreeVsNAE_alternatingThreshold 1,
    not_isPromisePolymorphism_oneInThree_alternatingThreshold le_rfl⟩

-- Witness: `C_5` maps to `K_3` via `c5VsK3.hom` and admits no homomorphism to `K_2`.
private example :
    Nonempty (RelHom (cycleStruct 5) (cliqueStruct 3)) ∧
      ¬Nonempty (RelHom (cycleStruct 5) (cliqueStruct 2)) :=
  ⟨⟨c5VsK3.hom⟩, not_nonempty_relHom_oddCycle_clique2 2⟩

end Cslib.Logic.PCSP
