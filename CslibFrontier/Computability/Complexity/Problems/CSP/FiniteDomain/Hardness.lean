/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Basic
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Hardness.Core
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Hardness.PPInterp
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Reduction
public import CslibFrontier.Logics.Polymorphism.IdemAlg
import CslibFrontier.Computability.Complexity.Problems.CSP.SelfDualThreeSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite

/-!
# Algebraic NP-Hardness for Finite-Domain CSPs via Primitive-Positive Interpretations

This module establishes the four core algebraic hardness theorems for finite-domain exact-arity
CSPs (`Cslib.Complexity.ExactCSPSAT`) in native `Cslib.Complexity.PolyTimeReducible` and
`Cslib.Complexity.NPComplete`:

## Source mapping

1. **Core retractions (`exists_core_retraction`):**
   Formalizes [BartoKrokhinWillard2017], Section 3.2, p. 9 (Theorem 16 and the core paragraph
   immediately following it) and [Bodirsky2026], Section 2.4, Proposition 2.7 (digraph core via
   minimum-image endomorphism; extended to relational structures in Section 17.1, arXiv v3 HTML):
   every constraint language over a finite domain `D` admits an idempotent endomorphism `r : D → D`
   whose range is a core and whose restricted CSP has the exact same satisfiable instances as the
   original language.
2. **Primitive-positive interpretation reductions (`polyTimeReducible_of_ppInterp`):**
   Formalizes [BartoKrokhinWillard2017], Section 3.1, p. 8 (Definition 14 and Theorem 15;
   log-space setup for nonempty relations in Section 3, p. 7) and [Bodirsky2026], Section 17.2,
   Definition 17.6 and Theorem 19.1 (arXiv v3 HTML) in native multi-tape Turing machine
   `PolyTimeReducible` under `encCSP encSrc encNat` → `encCSP encRel encNat`, factoring through
   `dim`-block coordinate expansion (`polyTimeReducible_to_ppInterpLift`) followed by
   `polyTimeReducible_of_ppDefEq` from `FiniteDomain.Reduction`. Uses positive interpretation
   dimension (`0 < dim`), equality-allowing `PPDefEq` without a primitive falsity constant `⊥`,
   and typed exact-arity `ExactCSPSAT` inputs (requiring a total assignment including on empty
   formulas; `[Nonempty Rel]` supplies the reject target). Empty relation preimages are supported
   wherever the required `PPDefEq` witnesses exist.
3. **Subpower-quotient pp-interpretability (`exists_ppInterp_of_hom_sub_pow`):**
   Formalizes the **if direction** (subpowers and quotients → pp-interpretations) of
   [Bodirsky2026], Section 38.2, Theorem 38.10 (arXiv v3 HTML; via Section 17.2, Definition 17.6
   and Section 21.2, Theorem 22.5), using [Chen2006CSP], Theorem 3.13 (arXiv v1, pp. 9–10) as
   the Inv–Pol ingredient (cf. [BartoKrokhinWillard2017], Section 4.2, Theorem 32, p. 14): a
   surjection `h : S → E` from a nonempty invariant subpower `S ⊆ D^dim` (`0 < dim`) whose kernel
   and nonempty source-relation preimages are preserved by all positive-arity polymorphisms induces
   a `PPInterp` via `exists_ppDefEq_of_polymorphisms`. Assumes nonempty interpreted relations
   (`hne`) and surjectivity of `h : S → E`, matching `PPDefEq` without a primitive falsity
   constant `⊥`; does not prove the converse direction of Theorem 38.10.
4. **NP-completeness from a projection quotient on a core (`npComplete_of_proj_quotient_on_core`):**
   Combines [BartoKrokhinWillard2017], Section 3.2 (Theorem 17, p. 9) and Section 3.4
   (Corollary 20, p. 10), and [Bodirsky2026], Section 17.1 (Corollary 17.5), Section 17.2
   (Theorem 19.1), and Section 38.2 (Theorem 38.10, if direction), arXiv v3 HTML, reducing from
   `SelfDualThreeSAT.npComplete` (specializing the reference-bit `SelfDualThreeSAT` construction
   in the proof of [Chen2006CSP], Lemma 5.2, arXiv v1, p. 18): if a finite constraint language has
   a core endomorphic image whose constant-expansion idempotent polymorphism algebra
   `constPolyIdemAlg` admits a `Cslib.Logic.Polymorphism.AlgProjQuotient` (a surjective subpower
   quotient onto `Bool` on which every positive-arity polymorphism acts as a coordinate
   projection), then `ExactCSPSAT D arity sem` is native `NPComplete`. Scope distinction: this
   proves the projection-quotient hardness implication only; it does not prove
   [BartoKrokhinWillard2017], Section 4.4, Corollary 42 (no-Taylor criterion), [Bodirsky2026],
   Section 42.3, Theorem 42.14 / Corollaries 42.15–42.16 (power elimination and characterizations),
   or [Bodirsky2026], Corollary 19.2 (`K₃`-source formulation).

## Main definitions

* `Cslib.Complexity.FinCSP.constPolySig`: positive-arity polymorphism algebraic signature of the
  constant expansion `(arityWithConsts arity, semWithConsts sem)`.
* `Cslib.Complexity.FinCSP.constPolyIdemAlg`: `Cslib.Logic.Polymorphism.IdemAlg` of positive-arity
  polymorphisms of `(arityWithConsts arity, semWithConsts sem)` (idempotent via the unary
  singleton relations `Sum.inr a`), allowing projection quotients to reuse
  `Cslib.Logic.Polymorphism.AlgProjQuotient`.

## Main results

* `Cslib.Complexity.FinCSP.exists_core_retraction`: existence of an idempotent core retraction
  preserving `ExactCSPSAT`.
* `Cslib.Complexity.FinCSP.polyTimeReducible_of_ppInterp`: primitive-positive interpretations yield
  native polynomial-time reductions.
* `Cslib.Complexity.FinCSP.exists_ppInterp_of_hom_sub_pow`: invariant subpower quotients yield
  primitive-positive interpretations.
* `Cslib.Complexity.FinCSP.npComplete_of_proj_quotient_on_core`: projection quotients on the
  constant expansion of a finite core imply native `NPComplete`.
-/

namespace Cslib.Complexity.FinCSP

open Cslib.Logic Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open Cslib.Logic.Polymorphism (AlgSig IdemAlg AlgProjQuotient)

public section

/-- **Existence of a core retraction** ([BartoKrokhinWillard2017], Section 3.2, p. 9, Theorem 16
and the core paragraph immediately following it; [Bodirsky2026], Section 2.4, Proposition 2.7,
extended to relational structures in Section 17.1, arXiv v3 HTML): every constraint language over a
finite domain `D` admits an idempotent unary polymorphism `r : D → D` whose image is a core and has
the exact same `ExactCSPSAT` decision problem. -/
theorem exists_core_retraction {D : Type*} [Finite D] {Rel : Type}
    (arity : Rel → ℕ) (sem : Rel → List D → Bool) :
    ∃ r : D → D,
      CSP.HasPolymorphism arity sem (fun x : Fin 1 → D ↦ r (x 0)) ∧
      (∀ x : D, r (r x) = r x) ∧
      IsCore arity (restrictSem sem (Set.range r)) ∧
      ExactCSPSAT (Set.range r) arity (restrictSem sem (Set.range r)) =
        ExactCSPSAT D arity sem := by
  obtain ⟨r, hr, hidem, hcore⟩ := exists_idempotent_core_endomorphism arity sem
  exact ⟨r, hr, hidem, hcore, exactCSPSAT_restrictSem_eq_of_endomorphism arity sem hr⟩

/-- **Primitive-positive interpretation reduction** ([BartoKrokhinWillard2017], Section 3.1,
Definition 14 and Theorem 15, p. 8; log-space setup in Section 3, p. 7; [Bodirsky2026],
Section 17.2, Definition 17.6 and Theorem 19.1, arXiv v3 HTML): if a finite source language
`(srcArity, srcSem)` over `E` admits an equality-allowing primitive-positive interpretation
`PPInterp` (with positive dimension `0 < dim` and `PPDefEq` without primitive falsity `⊥`) in
`(arity, sem)` over `D` with nonempty target alphabet `[Nonempty Rel]` (supplying the exact-arity
reject target), then `ExactCSPSAT E srcArity srcSem` is native polynomial-time many-one reducible
to `ExactCSPSAT D arity sem` on typed exact-arity inputs (requiring a total assignment including
on empty formulas; empty relation preimages are supported wherever `PPDefEq` witnesses exist). -/
theorem polyTimeReducible_of_ppInterp {D E : Type*} {Src Rel : Type}
    [Finite Src] [Nonempty Rel]
    (encSrc : Src ↪ List Bool) (encRel : Rel ↪ List Bool)
    {srcArity : Src → ℕ} {srcSem : Src → List E → Bool}
    {arity : Rel → ℕ} {sem : Rel → List D → Bool}
    (I : PPInterp srcArity srcSem arity sem) :
    PolyTimeReducible (encCSP encSrc encNat) (encCSP encRel encNat)
      (ExactCSPSAT E srcArity srcSem) (ExactCSPSAT D arity sem) :=
  (polyTimeReducible_to_ppInterpLift encSrc I.dimPos I.dom I.coord I.surj srcArity srcSem).trans <|
    polyTimeReducible_of_ppDefEq (encSilentOption encSrc) encRel
      (ppInterpLiftArity I.dim srcArity) (ppInterpLiftSem I.dom I.coord srcArity srcSem)
      arity sem fun
      | none => (relation_ppInterpLiftSem_none I.dom I.coord srcArity srcSem).symm ▸ I.domDef
      | some r =>
        (relation_ppInterpLiftSem_some I.dom I.coord srcArity srcSem r).symm ▸ I.relDef r

/-- **Subpower-quotient primitive-positive interpretability** (if direction of [Bodirsky2026],
Section 38.2, Theorem 38.10, arXiv v3 HTML, via Section 17.2, Definition 17.6 and Section 21.2,
Theorem 22.5, with [Chen2006CSP], Theorem 3.13, arXiv v1, pp. 9–10 as the Inv–Pol ingredient;
cf. [BartoKrokhinWillard2017], Section 4.2, Theorem 32, p. 14): a surjection `h : S → E` from a
nonempty invariant subpower `S ⊆ D^dim` (`0 < dim`) whose kernel and nonempty source-relation
preimages (`hne`) are preserved by all positive-arity polymorphisms of `(arity, sem)` yields a
`PPInterp`. -/
theorem exists_ppInterp_of_hom_sub_pow {D E : Type*} [Finite D] {Src Rel : Type*}
    (srcArity : Src → ℕ) (srcSem : Src → List E → Bool)
    (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    {dim : ℕ} (hdim : 0 < dim) (S : Set (Fin dim → D)) (hSne : S.Nonempty)
    (hS : ∀ (k : ℕ), 0 < k → ∀ f : (Fin k → D) → D,
      CSP.HasPolymorphism arity sem f → IsPolymorphism f S)
    (h : S → E) (hsurj : Function.Surjective h)
    (hker : ∀ (k : ℕ) (hk : 0 < k) (f : (Fin k → D) → D)
      (hf : CSP.HasPolymorphism arity sem f) (xs ys : Fin k → S),
      (∀ j : Fin k, h (xs j) = h (ys j)) →
      h (applySubpow f (hS k hk f hf) xs) = h (applySubpow f (hS k hk f hf) ys))
    (hne : ∀ r : Src, (CSP.relation srcArity srcSem r).Nonempty)
    (hrel : ∀ r : Src, ∀ (k : ℕ) (hk : 0 < k) (f : (Fin k → D) → D)
      (hf : CSP.HasPolymorphism arity sem f) (xs : Fin k → Fin (srcArity r) → S),
      (∀ j : Fin k, (fun i : Fin (srcArity r) ↦ h (xs j i)) ∈ CSP.relation srcArity srcSem r) →
      (fun i : Fin (srcArity r) ↦
        h (applySubpow f (hS k hk f hf) (fun j ↦ xs j i))) ∈
          CSP.relation srcArity srcSem r) :
    Nonempty (PPInterp srcArity srcSem arity sem) := by
  obtain ⟨domDef⟩ := exists_ppDefEq_of_polymorphisms arity sem S hSne hS
  obtain ⟨s₀, hs₀⟩ := hSne
  obtain ⟨eqDef⟩ := exists_ppDefEq_of_polymorphisms arity sem
    (relPreimage S h {p : Fin 2 → E | p 0 = p 1})
    (nonempty_relPreimage hsurj ⟨fun _ ↦ h ⟨s₀, hs₀⟩, rfl⟩)
    (fun k hk f hf ↦ isPolymorphism_relPreimage (hS k hk f hf) fun xs hxs ↦
      hker k hk f hf (fun j ↦ xs j 0) (fun j ↦ xs j 1) hxs)
  let relDef (r : Src) := Classical.choice <| exists_ppDefEq_of_polymorphisms arity sem
    (relPreimage S h (CSP.relation srcArity srcSem r))
    (nonempty_relPreimage hsurj (hne r))
    (fun k hk f hf ↦ isPolymorphism_relPreimage (hS k hk f hf) (hrel r k hk f hf))
  exact ⟨⟨dim, hdim, S, h, hsurj, domDef, eqDef, relDef⟩⟩

/-- Positive-arity polymorphism signature of the constant expansion
`(arityWithConsts arity, semWithConsts sem)` over `D`. -/
@[expose] def constPolySig {D Rel : Type*} [DecidableEq D]
    (arity : Rel → ℕ) (sem : Rel → List D → Bool) : AlgSig where
  toLanguage :=
    ⟨fun m ↦ {f : (Fin m → D) → D //
        0 < m ∧ CSP.HasPolymorphism (arityWithConsts arity) (semWithConsts sem) f},
      fun _ ↦ Empty⟩
  isAlgebraic _ := inferInstance
  noNullary := ⟨fun f ↦ Nat.lt_irrefl 0 f.property.1⟩

/-- Idempotent algebra of all positive-arity polymorphisms of the constant expansion
`(arityWithConsts arity, semWithConsts sem)` on `D`. Idempotency follows from preservation of the
unary singleton relations `Sum.inr a`. -/
@[expose] def constPolyIdemAlg {D Rel : Type*} [DecidableEq D]
    (arity : Rel → ℕ) (sem : Rel → List D → Bool) : IdemAlg (constPolySig arity sem) D where
  op f x := f.val x
  op_idem f a := by
    have h := CSP.mem_relation_iff.mp <|
      f.property.2 (Sum.inr a) (fun _ _ ↦ a) fun _ ↦ by
        rw [CSP.mem_relation_iff]
        simp [arityWithConsts, semWithConsts]
    simpa only [arityWithConsts, semWithConsts, List.ofFn_succ, List.ofFn_zero, Fin.isValue,
      decide_eq_true_eq] using h

/-- A core with a projection-quotient certificate `Q` on its constant expansion has positive
dimension `0 < Q.dim`, nonempty `Q.dom`, and a nonempty relation alphabet `Rel`. -/
private theorem proj_quotient_pos_dim_and_nonempty_rel {D Rel : Type*} [DecidableEq D]
    (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (hcore : IsCore arity sem)
    (Q : AlgProjQuotient (constPolyIdemAlg arity sem)) :
    0 < Q.dim ∧ Q.dom.Nonempty ∧ Nonempty Rel := by
  refine ⟨Q.dimPos, Q.nonempty_dom, ?_⟩
  obtain ⟨x, hx⟩ := Q.surj true
  obtain ⟨y, hy⟩ := Q.surj false
  have hne : x.val ≠ y.val := fun hxy ↦
    Bool.noConfusion (hx.symm.trans ((congrArg Q.coord (Subtype.ext hxy)).trans hy))
  by_contra hrel
  have hinj : Function.Injective (fun _ : D ↦ x.val ⟨0, Q.dimPos⟩) :=
    (hcore (fun _ ↦ x.val ⟨0, Q.dimPos⟩) (fun R ↦ (hrel ⟨R⟩).elim)).1
  exact hne (funext fun _ ↦ hinj rfl)

/-- Transport a projection-quotient certificate on the constant expansion of `(arity, sem)` across
a domain equivalence `e : D₁ ≃ D₂` (in particular, from `Set.range r : Type u` to `Fin n : Type`).
-/
private def proj_quotient_transport {D₁ D₂ Rel : Type*}
    [DecidableEq D₁] [DecidableEq D₂] (e : D₁ ≃ D₂)
    (arity : Rel → ℕ) (sem : Rel → List D₁ → Bool)
    (Q : AlgProjQuotient (constPolyIdemAlg arity sem)) :
    AlgProjQuotient (constPolyIdemAlg arity (transportSem e sem)) :=
  let dom' : Set (Fin Q.dim → D₂) := {x | e.symm ∘ x ∈ Q.dom}
  let pull {m : ℕ} (f : (constPolySig arity (transportSem e sem)).toLanguage.Functions m) :
      (constPolySig arity sem).toLanguage.Functions m :=
    ⟨fun x ↦ e.symm (f.val (fun j ↦ e (x j))),
      f.property.1, hasPolymorphism_withConsts_of_transportSem e arity sem f.property.2⟩
  have hcomm {m : ℕ} (f : (constPolySig arity (transportSem e sem)).toLanguage.Functions m)
      (mat : Fin m → Fin Q.dim → D₂) :
      ((constPolyIdemAlg arity sem).pow Q.dim).op (pull f) (fun j ↦ e.symm ∘ mat j) =
        e.symm ∘ ((constPolyIdemAlg arity (transportSem e sem)).pow Q.dim).op f mat :=
    funext fun i ↦ congrArg (fun g ↦ e.symm (f.val g)) (funext fun j ↦ e.apply_symm_apply (mat j i))
  { dim := Q.dim
    dom := dom'
    isSubalg := fun _ f mat hmat ↦
      show e.symm ∘ _ ∈ Q.dom from hcomm f mat ▸ Q.isSubalg _ (pull f) (fun j ↦ e.symm ∘ mat j) hmat
    coord := fun x ↦ Q.coord ⟨e.symm ∘ x.val, x.property⟩
    surj := fun b ↦ by
      obtain ⟨x, hx⟩ := Q.surj b
      have hx' : e ∘ x.val ∈ dom' := by
        simpa only [dom', Set.mem_ofPred_eq, Function.comp_def, Equiv.symm_apply_apply] using
          x.property
      refine ⟨⟨e ∘ x.val, hx'⟩, ?_⟩
      simpa only [Function.comp_def, Equiv.symm_apply_apply] using hx
    proj := fun f ↦
      let ⟨idx, hidx⟩ := Q.proj (pull f)
      ⟨idx, fun xs ↦ (congrArg Q.coord (Subtype.ext (hcomm f (Subtype.val ∘ xs)).symm)).trans
        (hidx (fun j ↦ ⟨e.symm ∘ (xs j).val, (xs j).property⟩))⟩ }

/-- A projection-quotient certificate onto `Bool` on the constant expansion of a finite language
yields a primitive-positive interpretation of `SelfDualThreeSAT`. -/
private theorem ppInterp_selfDualThreeSAT_of_proj_quotient {D Rel : Type*}
    [Finite D] [DecidableEq D]
    (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (Q : AlgProjQuotient (constPolyIdemAlg arity sem)) :
    Nonempty (PPInterp SelfDualThreeSAT.arity SelfDualThreeSAT.sem
      (arityWithConsts arity) (semWithConsts sem)) := by
  refine exists_ppInterp_of_hom_sub_pow SelfDualThreeSAT.arity SelfDualThreeSAT.sem
    (arityWithConsts arity) (semWithConsts sem) Q.dimPos Q.dom Q.nonempty_dom
    (fun m hm f hf ↦ Q.isSubalg m ⟨f, hm, hf⟩)
    Q.coord Q.surj
    (fun m hm f hf xs ys hxy ↦ ?_)
    SelfDualThreeSAT.relation_nonempty
    (fun r m hm f hf xs hxs ↦ ?_)
  · obtain ⟨idx, hidx⟩ := Q.proj ⟨f, hm, hf⟩
    exact (hidx xs).trans ((hxy idx).trans (hidx ys).symm)
  · obtain ⟨idx, hidx⟩ := Q.proj ⟨f, hm, hf⟩
    have heq : (fun i : Fin (SelfDualThreeSAT.arity r) ↦
        Q.coord (applySubpow f (Q.isSubalg m ⟨f, hm, hf⟩) (fun j ↦ xs j i))) =
        fun i ↦ Q.coord (xs idx i) := funext fun i ↦ hidx (fun j ↦ xs j i)
    exact heq ▸ hxs idx

/-- **Algebraic NP-completeness from a projection quotient on a core**
([BartoKrokhinWillard2017], Section 3.2, Theorem 17, p. 9 and Section 3.4, Corollary 20, p. 10;
[Bodirsky2026], Section 17.1, Corollary 17.5, Section 17.2, Theorem 19.1, and Section 38.2,
Theorem 38.10, if direction, arXiv v3 HTML; reducing from `SelfDualThreeSAT.npComplete`,
specializing the reference-bit `SelfDualThreeSAT` construction in the proof of [Chen2006CSP],
Lemma 5.2, arXiv v1, p. 18):
if a fixed finite constraint language over a finite domain `D` has a core endomorphic image whose
constant expansion admits an `AlgProjQuotient` (over `constPolyIdemAlg`), then `ExactCSPSAT D arity
sem` is native `NPComplete`.
Does not prove the no-Taylor criterion ([BartoKrokhinWillard2017], Section 4.4, Corollary 42),
power elimination or equivalent characterizations ([Bodirsky2026], Section 42.3, Theorem 42.14 /
Corollaries 42.15–42.16), or the `K₃`-source formulation ([Bodirsky2026], Corollary 19.2). -/
theorem npComplete_of_proj_quotient_on_core {D : Type*} [Finite D]
    {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (hproj : ∃ r : D → D,
      CSP.HasPolymorphism arity sem (fun x : Fin 1 → D ↦ r (x 0)) ∧
      IsCore arity (restrictSem sem (Set.range r)) ∧
      Nonempty (AlgProjQuotient
        (@constPolyIdemAlg (Set.range r) Rel (Classical.decEq _) arity
          (restrictSem sem (Set.range r))))) :
    NPComplete (encCSP encRel encNat) (ExactCSPSAT D arity sem) := by
  obtain ⟨r, hr, hcore, ⟨Q⟩⟩ := hproj
  let : DecidableEq (Set.range r) := Classical.decEq _
  obtain ⟨_, _, hRel⟩ :=
    proj_quotient_pos_dim_and_nonempty_rel arity (restrictSem sem (Set.range r)) hcore Q
  have : Nonempty Rel := hRel
  let : Fintype (Set.range r) := Fintype.ofFinite (Set.range r)
  let e : Set.range r ≃ Fin (Fintype.card (Set.range r)) := Fintype.equivFin (Set.range r)
  let semFin := transportSem e (restrictSem sem (Set.range r))
  let Q' := proj_quotient_transport e arity (restrictSem sem (Set.range r)) Q
  obtain ⟨I⟩ := ppInterp_selfDualThreeSAT_of_proj_quotient arity semFin Q'
  have hcoreFin : IsCore arity semFin :=
    (isCore_transportSem_iff e arity (restrictSem sem (Set.range r))).mpr hcore
  have hred1 :=
    polyTimeReducible_of_ppInterp SelfDualThreeSAT.encSign
      (encSum encRel (encFinEnum (Fin (Fintype.card (Set.range r))))) I
  have hred2 :=
    polyTimeReducible_core_with_constants encRel
      (encFinEnum (Fin (Fintype.card (Set.range r)))) arity semFin hcoreFin
  have heq : ExactCSPSAT (Fin (Fintype.card (Set.range r))) arity semFin =
      ExactCSPSAT D arity sem :=
    (exactCSPSAT_transportSem e arity (restrictSem sem (Set.range r))).trans
      (exactCSPSAT_restrictSem_eq_of_endomorphism arity sem hr)
  exact ⟨exactCSPSAT_mem_NP encRel arity sem,
    SelfDualThreeSAT.npComplete.2.trans (heq ▸ hred1.trans hred2)⟩

end

end Cslib.Complexity.FinCSP
