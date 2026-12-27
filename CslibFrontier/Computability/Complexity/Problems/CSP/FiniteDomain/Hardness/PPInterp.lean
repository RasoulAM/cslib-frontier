/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Basic
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.InvPol
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Foundations.Data.BitString.Block
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Logics.Propositional.CSP.PrimitivePositive.Replacement
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.PolyTime

/-!
# Primitive-positive interpretations and block-expansion CSP lifting

This module defines equality-allowing primitive-positive interpretations (`PPInterp`),
coordinatewise subpower application (`applySubpow`), and relation preimages (`relPreimage`),
matching [BartoKrokhinWillard2017], Section 3.1, p. 8 (Definition 14 and Theorem 15) and
[Bodirsky2026], Section 17.2, Definition 17.6 and Theorem 19.1 (arXiv v3 HTML).

The reduction from an interpreted CSP over `E` to the host CSP over `D` factors into two stages:
first, a purely syntactic `dim`-block coordinate expansion (`polyTimeReducible_to_ppInterpLift`)
reduces `ExactCSPSAT E srcArity srcSem` to the lifted `Option Src` preimage language over `D`
(prepending a domain guard on `[0, …, dim - 1]` so empty instances and empty domains behave
faithfully); second, `FiniteDomain.Hardness.polyTimeReducible_of_ppInterp` composes this lift with
`polyTimeReducible_of_ppDefEq` from `FiniteDomain.Reduction`.

## Main definitions

* `Cslib.Complexity.FinCSP.applySubpow`: coordinatewise polymorphism application on a subpower.
* `Cslib.Complexity.FinCSP.relPreimage`: preimage of an `n`-ary relation on `E` in `D^(n * dim)`.
* `Cslib.Complexity.FinCSP.PPInterp`: equality-allowing primitive-positive interpretation.
* `Cslib.Complexity.FinCSP.ppInterpLiftArity`, `Cslib.Complexity.FinCSP.ppInterpLiftSem`:
  arity and semantics of the `dim`-block preimage expansion over `D`.

## Main results

* `Cslib.Complexity.FinCSP.nonempty_relPreimage`: nonemptiness of `relPreimage` from surjectivity.
* `Cslib.Complexity.FinCSP.isPolymorphism_relPreimage`: polymorphism preservation of `relPreimage`.
* `Cslib.Complexity.FinCSP.relation_ppInterpLiftSem_none`,
  `Cslib.Complexity.FinCSP.relation_ppInterpLiftSem_some`: relation characterizations for the
  preimage expansion.
* `Cslib.Complexity.FinCSP.polyTimeReducible_to_ppInterpLift`: native polynomial-time
  block-expansion reduction from `ExactCSPSAT E` to the lifted `Option Src` problem over `D`.
-/

namespace Cslib.Complexity.FinCSP

open Cslib.Logic Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

public section

/-- Coordinatewise application of a polymorphism `f` of a subpower `S ⊆ (I → D)` to a tuple of
elements of `S`, returning an element of `S`. -/
@[expose] def applySubpow {D I J : Type*} {S : Set (I → D)}
    (f : (J → D) → D) (hf : IsPolymorphism f S) (xs : J → S) : S :=
  ⟨fun i ↦ f (fun j ↦ (xs j).val i), hf (fun j ↦ (xs j).val) (fun j ↦ (xs j).property)⟩

/-- Preimage of an `n`-ary relation `R ⊆ (Fin n → E)` under a coordinate map `coord : dom → E`
on a `dim`-dimensional domain `dom ⊆ (Fin dim → D)`, represented as an `(n * dim)`-ary relation
on `D` via `Cslib.BitString.block`. -/
@[expose] def relPreimage {D E : Type*} {dim : ℕ} (dom : Set (Fin dim → D)) (coord : dom → E)
    {n : ℕ} (R : Set (Fin n → E)) : Set (Fin (n * dim) → D) :=
  {a | ∃ hdom : ∀ i : Fin n, Cslib.BitString.block a i ∈ dom,
    (fun i : Fin n ↦ coord ⟨Cslib.BitString.block a i, hdom i⟩) ∈ R}

/-- An equality-allowing primitive-positive interpretation of a source constraint language
`(srcArity, srcSem)` over `E` in a target constraint language `(arity, sem)` over `D`
([BartoKrokhinWillard2017], Section 3.1, Definition 14, p. 8; [Bodirsky2026], Section 17.2,
Definition 17.6, arXiv v3 HTML). -/
structure PPInterp {D E Src Rel : Type*}
    (srcArity : Src → ℕ) (srcSem : Src → List E → Bool)
    (arity : Rel → ℕ) (sem : Rel → List D → Bool) where
  /-- Positive interpretation dimension `d ≥ 1`. -/
  dim : ℕ
  /-- The interpretation dimension is positive. -/
  dimPos : 0 < dim
  /-- Interpreting domain `S ⊆ D^dim`. -/
  dom : Set (Fin dim → D)
  /-- Surjective coordinate map `S ↠ E`. -/
  coord : dom → E
  /-- Surjectivity of the coordinate map onto `E`. -/
  surj : Function.Surjective coord
  /-- Equality-allowing primitive-positive definition of the domain `dom`. -/
  domDef : PPDefEq arity sem dom
  /-- Equality-allowing primitive-positive definition of the kernel `coord⁻¹(=_E)`. -/
  eqDef : PPDefEq arity sem (relPreimage dom coord {p : Fin 2 → E | p 0 = p 1})
  /-- Equality-allowing primitive-positive definitions of all interpreted relation preimages. -/
  relDef : ∀ r : Src, PPDefEq arity sem (relPreimage dom coord (CSP.relation srcArity srcSem r))

/-- Arities of the `dim`-block preimage expansion over `D`: `none` is the `dim`-ary domain guard
and `some r` is the `(srcArity r * dim)`-ary relation preimage. -/
@[expose] def ppInterpLiftArity {Src : Type*} (dim : ℕ) (srcArity : Src → ℕ) :
    Option Src → ℕ
  | none => dim
  | some r => srcArity r * dim

open scoped Classical in
/-- Semantics of the `dim`-block preimage expansion over `D`: `none` checks membership in `dom`,
and `some r` checks membership in `relPreimage dom coord (CSP.relation srcArity srcSem r)`. -/
noncomputable def ppInterpLiftSem {D E Src : Type*} {dim : ℕ}
    (dom : Set (Fin dim → D)) (coord : dom → E)
    (srcArity : Src → ℕ) (srcSem : Src → List E → Bool) : Option Src → List D → Bool
  | none, l =>
    if h : l.length = dim then
      decide ((fun j : Fin dim ↦ l[j.val]'(h.symm ▸ j.isLt)) ∈ dom)
    else false
  | some r, l =>
    if h : l.length = srcArity r * dim then
      decide ((fun p : Fin (srcArity r * dim) ↦ l[p.val]'(h.symm ▸ p.isLt)) ∈
        relPreimage dom coord (CSP.relation srcArity srcSem r))
    else false

/-- Expand one source variable index `v` into its `dim`-coordinate block
`[(v + 1) * dim, …, (v + 1) * dim + dim - 1]`. -/
private def ppInterpLiftVar (dim v : ℕ) : List ℕ :=
  (List.range dim).map fun j ↦ (v + 1) * dim + j

/-- Syntactic `dim`-block expansion compiler from `CSP Src ℕ` to `CSP (Option Src) ℕ`:
prepends a dummy domain guard on `[0, …, dim - 1]` (enforcing `dom.Nonempty` even on `[]`)
and expands every constraint scope into disjoint `dim`-coordinate variable blocks. -/
private def ppInterpLiftCSP {Src : Type} (dim : ℕ) (F : CSP Src ℕ) : CSP (Option Src) ℕ :=
  ⟨none, List.range dim⟩ :: F.map fun c ↦
    ⟨some c.rel, c.scope.flatMap (ppInterpLiftVar dim)⟩

/-- Syntactic `dim`-block expansion is computable in native polynomial time. -/
private theorem computableInPolyTime_ppInterpLiftCSP {Src : Type} (encSrc : Src ↪ List Bool)
    (dim : ℕ) :
    ComputableInPolyTime (ppInterpLiftCSP (Src := Src) dim)
      (encCSP encSrc encNat) (encCSP (encSilentOption encSrc) encNat) := by
  polytime [ppInterpLiftCSP, ppInterpLiftVar]

/-- Syntactic `dim`-block expansion preserves exact-arity well-formedness. -/
private theorem ppInterpLiftCSP_wellFormed {Src : Type} (dim : ℕ) (srcArity : Src → ℕ)
    {F : CSP Src ℕ} (hwf : F.WellFormed srcArity) :
    (ppInterpLiftCSP dim F).WellFormed (ppInterpLiftArity dim srcArity) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc'
  · simp only [ppInterpLiftArity, List.length_range]
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc'
    simp only [ppInterpLiftArity, List.length_flatMap, ppInterpLiftVar, List.length_map,
      List.length_range, List.map_const', List.sum_replicate, smul_eq_mul, hwf d hd]

/-- Syntactic `dim`-block expansion preserves satisfiability on every well-formed source instance
(including empty instances, nullary relations, and empty domains). -/
private theorem ppInterpLiftCSP_satisfiable_iff {D E : Type*} {Src : Type}
    {dim : ℕ} (hdim : 0 < dim) (dom : Set (Fin dim → D)) (coord : dom → E)
    (hsurj : Function.Surjective coord)
    (srcArity : Src → ℕ) (srcSem : Src → List E → Bool)
    {F : CSP Src ℕ} (hwf : F.WellFormed srcArity) :
    F.Satisfiable srcSem ↔
      (ppInterpLiftCSP dim F).Satisfiable (ppInterpLiftSem dom coord srcArity srcSem) := by
  classical
  let blk (τ : ℕ → D) (v : ℕ) : Fin dim → D := fun j ↦ τ ((v + 1) * dim + j.val)
  have hmap {n : ℕ} (l : List ℕ) (hl : l.length = n)
      (σ : ℕ → E) (f : Fin n → E)
      (hf : ∀ i : Fin n, f i = σ (l[i.val]'(hl.symm ▸ i.isLt))) :
      List.ofFn f = l.map σ := by
    cases hl
    exact (congrArg List.ofFn (funext hf)).trans <|
      (List.map_ofFn (f := fun i : Fin l.length ↦ l[i.val]) (g := σ)).symm.trans
        (congrArg (List.map σ) List.ofFn_getElem)
  have heval (τ : ℕ → D) (c : Constraint Src ℕ) (hc : c.scope.length = srcArity c.rel) :
      ppInterpLiftSem dom coord srcArity srcSem (some c.rel)
          ((c.scope.flatMap (ppInterpLiftVar dim)).map τ) = true ↔
        ∃ hdom : ∀ i : Fin (srcArity c.rel), blk τ (c.scope[i.val]'(hc.symm ▸ i.isLt)) ∈ dom,
          srcSem c.rel (List.ofFn fun i ↦
            coord ⟨blk τ (c.scope[i.val]'(hc.symm ▸ i.isLt)), hdom i⟩) = true := by
    have hclen : ((c.scope.flatMap (ppInterpLiftVar dim)).map τ).length = srcArity c.rel * dim := by
      simp only [List.length_map, List.length_flatMap, ppInterpLiftVar, List.length_range,
        List.map_const', List.sum_replicate, smul_eq_mul, hc]
    have hbf (i : Fin (srcArity c.rel)) :
        Cslib.BitString.block (fun p : Fin (srcArity c.rel * dim) ↦
          ((c.scope.flatMap (ppInterpLiftVar dim)).map τ)[p.val]'(hclen.symm ▸ p.isLt)) i =
        blk τ (c.scope[i.val]'(hc.symm ▸ i.isLt)) := funext fun j ↦ by
      have hq := List.getElem?_flatMap_mul_add c.scope (ppInterpLiftVar dim) dim
        (fun v _ ↦ by simp only [ppInterpLiftVar, List.length_map, List.length_range])
        (i.isLt.trans_eq hc.symm) j.isLt
      simp only [Cslib.BitString.block_apply, List.getElem_map, blk]
      refine congrArg τ (Option.some.inj ?_)
      rw [← List.getElem?_eq_getElem, finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm, hq]
      simp only [ppInterpLiftVar, List.getElem?_map, List.getElem?_range j.isLt, Option.map_some]
    simp only [ppInterpLiftSem, hclen, ↓reduceDIte, decide_eq_true_eq,
      relPreimage, Set.mem_ofPred_eq, hbf, CSP.relation]
  simp only [CSP.Satisfiable, CSP.eval, ppInterpLiftCSP, List.all_cons, List.all_map,
    Bool.and_eq_true, List.all_eq_true, Function.comp_def, Constraint.eval,
    ppInterpLiftSem.eq_1, List.length_map, List.length_range, ↓reduceDIte, List.getElem_map,
    List.getElem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨σ, hσ⟩
    let pick (v : ℕ) : dom := Classical.choose (hsurj (σ v))
    let τ : ℕ → D := fun p ↦ (pick (p / dim - 1)).val ⟨p % dim, Nat.mod_lt p hdim⟩
    have hτ (v : ℕ) : blk τ v = (pick v).val := funext fun j ↦ by
      simp only [blk, τ, Nat.mul_add_div_of_lt _ j.isLt, Nat.add_sub_cancel,
        Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    refine ⟨τ, by simpa only [τ, Nat.div_eq_of_lt (Fin.isLt _), Nat.zero_sub,
        Nat.mod_eq_of_lt (Fin.isLt _), Fin.eta] using (pick 0).property,
      fun c hc ↦ (heval τ c (hwf c hc)).mpr ⟨fun i ↦ (hτ _).symm ▸ (pick _).property, ?_⟩⟩
    rw [hmap c.scope (hwf c hc) σ _ fun i ↦
      (congrArg coord (Subtype.ext (hτ _))).trans (Classical.choose_spec (hsurj _))]
    exact hσ c hc
  · rintro ⟨τ, h0, hτ⟩
    let σ : ℕ → E := fun v ↦ if h : blk τ v ∈ dom then coord ⟨blk τ v, h⟩ else coord ⟨_, h0⟩
    refine ⟨σ, fun c hc ↦ ?_⟩
    obtain ⟨hdom, hsat⟩ := (heval τ c (hwf c hc)).mp (hτ c hc)
    rwa [hmap c.scope (hwf c hc) σ _ fun i ↦ by simp only [σ, hdom i, ↓reduceDIte]] at hsat

/-- The preimage of a nonempty relation under a surjective coordinate map is nonempty. -/
theorem nonempty_relPreimage {D E : Type*} {dim n : ℕ}
    {dom : Set (Fin dim → D)} {coord : dom → E} (hsurj : Function.Surjective coord)
    {R : Set (Fin n → E)} (hR : R.Nonempty) :
    (relPreimage dom coord R).Nonempty := by
  obtain ⟨e, he⟩ := hR
  choose x hx using fun i : Fin n ↦ hsurj (e i)
  let a : Fin (n * dim) → D := Cslib.BitString.blocksEquiv.symm fun i ↦ (x i).val
  have hblk (i : Fin n) : Cslib.BitString.block a i = (x i).val :=
    congrFun (Cslib.BitString.block_blocksEquiv_symm fun i ↦ (x i).val) i
  have hdom : ∀ i : Fin n, Cslib.BitString.block a i ∈ dom :=
    fun i ↦ (hblk i).symm ▸ (x i).property
  have heq : (fun i : Fin n ↦ coord ⟨Cslib.BitString.block a i, hdom i⟩) = e :=
    funext fun i ↦ (congrArg coord (Subtype.ext (hblk i))).trans (hx i)
  exact ⟨a, hdom, heq.symm ▸ he⟩

/-- If `f` preserves `dom` and induces an operation preserving `R` through `coord`, then `f`
preserves `relPreimage dom coord R`. -/
theorem isPolymorphism_relPreimage {D E J : Type*} {dim n : ℕ}
    {dom : Set (Fin dim → D)} {coord : dom → E}
    {f : (J → D) → D} (hfS : IsPolymorphism f dom)
    {R : Set (Fin n → E)}
    (hR : ∀ xs : J → Fin n → dom,
      (∀ j : J, (fun i : Fin n ↦ coord (xs j i)) ∈ R) →
      (fun i : Fin n ↦ coord (applySubpow f hfS (fun j ↦ xs j i))) ∈ R) :
    IsPolymorphism f (relPreimage dom coord R) := by
  intro mat hmat
  have hdom : ∀ j i, Cslib.BitString.block (mat j) i ∈ dom :=
    fun j i ↦ (hmat j).elim fun h _ ↦ h i
  exact ⟨fun i ↦ hfS (fun j ↦ Cslib.BitString.block (mat j) i) (fun j ↦ hdom j i),
    hR (fun j i ↦ ⟨Cslib.BitString.block (mat j) i, hdom j i⟩)
      fun j ↦ (hmat j).elim fun _ hm ↦ hm⟩

/-- The `none` relation of the `dim`-block preimage expansion is `dom`. -/
@[simp]
theorem relation_ppInterpLiftSem_none {D E Src : Type*} {dim : ℕ}
    (dom : Set (Fin dim → D)) (coord : dom → E)
    (srcArity : Src → ℕ) (srcSem : Src → List E → Bool) :
    CSP.relation (ppInterpLiftArity dim srcArity)
      (ppInterpLiftSem dom coord srcArity srcSem) none = dom := by
  ext a
  rw [CSP.mem_relation_iff]
  dsimp only [ppInterpLiftArity] at a ⊢
  simp only [ppInterpLiftSem, List.length_ofFn, ↓reduceDIte, List.getElem_ofFn, Fin.eta,
    decide_eq_true_eq]
  rfl

/-- The `some r` relation of the `dim`-block preimage expansion is the preimage of `r`. -/
@[simp]
theorem relation_ppInterpLiftSem_some {D E Src : Type*} {dim : ℕ}
    (dom : Set (Fin dim → D)) (coord : dom → E)
    (srcArity : Src → ℕ) (srcSem : Src → List E → Bool) (r : Src) :
    CSP.relation (ppInterpLiftArity dim srcArity)
      (ppInterpLiftSem dom coord srcArity srcSem) (some r) =
      relPreimage dom coord (CSP.relation srcArity srcSem r) := by
  ext a
  rw [CSP.mem_relation_iff]
  dsimp only [ppInterpLiftArity] at a ⊢
  simp only [ppInterpLiftSem, List.length_ofFn, ↓reduceDIte, List.getElem_ofFn, Fin.eta,
    decide_eq_true_eq]
  rfl

/-- **Block-expansion lifting reduction:** any surjective coordinate map `coord : dom → E` on a
positive-dimensional subset `dom ⊆ D^dim` induces a native polynomial-time reduction from
`ExactCSPSAT E srcArity srcSem` to the lifted `Option Src` preimage CSP over `D`. -/
theorem polyTimeReducible_to_ppInterpLift {D E : Type*} {Src : Type} [Finite Src]
    (encSrc : Src ↪ List Bool)
    {dim : ℕ} (hdim : 0 < dim) (dom : Set (Fin dim → D)) (coord : dom → E)
    (hsurj : Function.Surjective coord)
    (srcArity : Src → ℕ) (srcSem : Src → List E → Bool) :
    PolyTimeReducible (encCSP encSrc encNat) (encCSP (encSilentOption encSrc) encNat)
      (ExactCSPSAT E srcArity srcSem)
      (ExactCSPSAT D (ppInterpLiftArity dim srcArity)
        (ppInterpLiftSem dom coord srcArity srcSem)) :=
  ExactCSPSAT.polyTimeReducible_of_guard encSrc srcArity srcSem
    (CSP.malformedReject (ppInterpLiftArity dim srcArity) none)
    (computableInPolyTime_ppInterpLiftCSP encSrc dim)
    (fun F hwf ↦ by
      rw [ExactCSPSAT.mem_iff, and_iff_right (ppInterpLiftCSP_wellFormed dim srcArity hwf)]
      exact ppInterpLiftCSP_satisfiable_iff hdim dom coord hsurj srcArity srcSem hwf)
    (fun h ↦ CSP.not_wellFormed_malformedReject (ppInterpLiftArity dim srcArity) none h.1)

end

end Cslib.Complexity.FinCSP
