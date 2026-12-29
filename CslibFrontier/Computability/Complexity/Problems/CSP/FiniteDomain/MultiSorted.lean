/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Logics.Polymorphism
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Multi-sorted finite-domain CSP instances, constraint filtering, path relations, and linkedness

This module defines the multi-sorted finite-domain constraint satisfaction representation
(`MultiConstraint`, `MultiSortedCSP`), its framed unary-indexed `enc_structure` encodings
(`encMultiConstraint`, `encMultiSortedCSP`), executable domain/scope constraint tuple filtering
(`filterConstraint`), constraint paths (`PathStep`, `ValidStep`, `IsPath`, `stepRel`, `pathRel`),
1-consistency (`Is1Consistent`), cycle-consistency (`IsCycleConsistent`), and the closed-path
linkedness relation (`linkedRel`), together with polynomial-time computability of constraint
filtering, equivalence of `linkedRel`, and two-endpoint path synchronization under
cycle-consistency.

For a fixed domain size `d : ℕ`, each variable `x < I.numVars` carries an explicit subdomain
`I.domSet d x ⊆ Fin d` and each constraint `c ∈ I.constraints` specifies a scope `c.scope`
(repeated variables are allowed) and an explicit tuple table `c.relSet d ⊆ Fin c.scope.length →
Fin d`. Using unary variable and domain-value indices (`encUnary`) ensures `I.numVars` and every
index are bounded by the encoded input length.

## Main definitions

* `Cslib.Complexity.FinCSP.MultiConstraint`, `Cslib.Complexity.FinCSP.encMultiConstraint`:
  explicit-table multi-sorted constraint and its framed unary-indexed encoding.
* `Cslib.Complexity.FinCSP.MultiSortedCSP`, `Cslib.Complexity.FinCSP.encMultiSortedCSP`:
  multi-sorted finite-domain CSP instance and its framed unary-indexed encoding.
* `Cslib.Complexity.FinCSP.MultiConstraint.WellFormed`,
  `Cslib.Complexity.FinCSP.MultiConstraint.relSet`,
  `Cslib.Complexity.FinCSP.MultiSortedCSP.WellFormed`,
  `Cslib.Complexity.FinCSP.MultiSortedCSP.domSet`,
  `Cslib.Complexity.FinCSP.MultiSortedCSP.solutionSet`,
  `Cslib.Complexity.FinCSP.MultiSortedCSP.HasPolymorphism`,
  `Cslib.Complexity.FinCSP.MultiSortedCSP.isLocallyNonempty`,
  `Cslib.Complexity.FinCSP.filterConstraint`: syntax, semantics, and executable domain/scope tuple
  filtering of multi-sorted CSPs over `Fin d`.
* `Cslib.Complexity.FinCSP.PathStep`, `Cslib.Complexity.FinCSP.PathStep.rev`,
  `Cslib.Complexity.FinCSP.reversePath`, `Cslib.Complexity.FinCSP.MultiSortedCSP.ValidStep`,
  `Cslib.Complexity.FinCSP.MultiSortedCSP.IsPath`, `Cslib.Complexity.FinCSP.stepRel`,
  `Cslib.Complexity.FinCSP.pathRel`: atomic constraint steps, constraint paths, and their induced
  binary relations on `Fin d`.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.Is1Consistent`,
  `Cslib.Complexity.FinCSP.MultiSortedCSP.IsCycleConsistent`,
  `Cslib.Complexity.FinCSP.MultiSortedCSP.linkedRel`,
  `Cslib.Complexity.FinCSP.IsBijectionPath`: 1-consistency (arc-consistency with scope
  agreement), cycle-consistency, closed-path linkedness, and bijective constraint paths.

## Main results

* `Cslib.Complexity.FinCSP.MultiSortedCSP.isLocallyNonempty_iff`,
  `Cslib.Complexity.FinCSP.MultiSortedCSP.computableInPolyTime_isLocallyNonempty`: semantic
  characterization and uniform multi-tape polynomial-time certificate for `isLocallyNonempty`.
* `Cslib.Complexity.FinCSP.filterConstraint_spec`,
  `Cslib.Complexity.FinCSP.isPolymorphism_filterConstraint`,
  `Cslib.Complexity.FinCSP.computableInPolyTime_filterConstraint`: semantic correctness,
  polymorphism preservation, and native multi-tape polynomial-time computability of
  `filterConstraint`.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.isPath_append_iff`,
  `Cslib.Complexity.FinCSP.MultiSortedCSP.IsPath.reverse`,
  `Cslib.Complexity.FinCSP.MultiSortedCSP.isPath_endpoints_lt`: composition, reversal, and endpoint
  bounds for valid constraint paths.
* `Cslib.Complexity.FinCSP.mem_pathRel_append_iff`,
  `Cslib.Complexity.FinCSP.mem_pathRel_reverse_iff`,
  `Cslib.Complexity.FinCSP.mem_domSet_of_mem_pathRel`: path-relation composition, transpose, and
  1-consistent domain transport.
* `Cslib.Complexity.FinCSP.isBijectionPath_refl`, `Cslib.Complexity.FinCSP.isBijectionPath_symm`,
  `Cslib.Complexity.FinCSP.isBijectionPath_trans`,
  `Cslib.Complexity.FinCSP.isBijectionPath_unique`,
  `Cslib.Complexity.FinCSP.exists_bijectionTransport_assignment`: groupoid closure, cycle-consistent
  uniqueness, and optionally pinned bijection-path transport assignments.
* `Cslib.Complexity.FinCSP.mem_pathRel_of_solution`: every solution tracks every valid constraint
  path.
* `Cslib.Complexity.FinCSP.isPolymorphism_pathRel`: every constraint polymorphism preserves the
  binary relation induced by any valid constraint path.
* `Cslib.Complexity.FinCSP.linkedRel_equivalence`: closed-path linkedness `I.linkedRel d x` is an
  equivalence relation on `I.domSet d x`.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.exists_sync_path_of_isCycleConsistent`,
  `Cslib.Complexity.FinCSP.MultiSortedCSP.exists_pathRel_apply_of_isCycleConsistent`: two-endpoint
  finite-set path synchronization and synchronized path-relation polymorphism closure on
  cycle-consistent instances.

## References

* [L. Barto, A. Krokhin, R. Willard, *Polymorphisms, and How to Use Them*]
  [BartoKrokhinWillard2017] (background survey on algebraic CSPs).
* [M. Bodirsky, *Graph Homomorphisms and Universal Algebra*][Bodirsky2026] (background reference on
  polymorphisms and CSP tractability).
* [H. Chen, *A Rendezvous of Logic, Complexity, and Algebra*][Chen2006CSP] (background reference on
  polymorphisms and finite-domain CSPs).
-/

public section

namespace Cslib.Complexity.FinCSP

open Cslib.Logic Turing.MultiTapeTM

/-- A single multi-sorted constraint specified by a list of variable indices `scope` (repeated
variables allowed) and an explicit table of satisfying tuples `tuples`. -/
structure MultiConstraint where
  /-- Ordered variable indices occurring in the constraint (duplicates permitted). -/
  scope : List ℕ
  /-- Explicit list of allowed value tuples matching `scope`. -/
  tuples : List (List ℕ)
deriving DecidableEq, Repr

/-- Framed unary-indexed encoding of `MultiConstraint`: unary-indexed `scope` and unary-entry
nested list `tuples`. -/
enc_structure encMultiConstraint : MultiConstraint where
  scope : (encList encUnary),
  tuples : (encList (encList encUnary))

/-- A multi-sorted finite-domain CSP instance on variables `{0, …, numVars - 1}` with explicit
per-variable domain lists `domains` and explicit-table constraints `constraints`. -/
structure MultiSortedCSP where
  /-- Number of variables (indexed `0, …, numVars - 1`). -/
  numVars : ℕ
  /-- Explicit per-variable subdomain lists, indexed by variable number. -/
  domains : List (List ℕ)
  /-- Explicit-table constraints over `{0, …, numVars - 1}`. -/
  constraints : List MultiConstraint
deriving DecidableEq, Repr

/-- Framed unary-indexed encoding of `MultiSortedCSP`: unary `numVars` (bounding variable count by
input length), framed unary-entry `domains`, and framed `constraints`. -/
enc_structure encMultiSortedCSP : MultiSortedCSP where
  numVars : encUnary,
  domains : (encList (encList encUnary)),
  constraints : (encList encMultiConstraint)

/-- A directed atomic step along one constraint from scope position `srcPos` to `dstPos`. -/
structure PathStep where
  /-- Underlying constraint carrying the step. -/
  constraint : MultiConstraint
  /-- Source position inside `constraint.scope`. -/
  srcPos : ℕ
  /-- Target position inside `constraint.scope`. -/
  dstPos : ℕ
deriving DecidableEq, Repr

/-- Reverse the direction of an atomic constraint step by swapping source and target positions. -/
@[expose] def PathStep.rev (s : PathStep) : PathStep :=
  ⟨s.constraint, s.dstPos, s.srcPos⟩

/-- Reverse a constraint path by reversing step order and reversing each atomic step. -/
@[expose] def reversePath (p : List PathStep) : List PathStep :=
  (p.map PathStep.rev).reverse

/-- Structural well-formedness of a `MultiConstraint` for domain size `d` and variable count `n`:
every scope variable is `< n`, and every tuple has length `c.scope.length` with entries `< d`. -/
@[expose] def MultiConstraint.WellFormed (d n : ℕ) (c : MultiConstraint) : Prop :=
  (∀ x ∈ c.scope, x < n) ∧
  (∀ t ∈ c.tuples, t.length = c.scope.length ∧ ∀ v ∈ t, v < d)

/-- Semantic relation in `Fin c.scope.length → Fin d` denoted by `c.tuples`. -/
@[expose] def MultiConstraint.relSet (d : ℕ) (c : MultiConstraint) :
    Set (Fin c.scope.length → Fin d) :=
  {t | List.ofFn (fun i => (t i).val) ∈ c.tuples}

/-- Structural well-formedness of a `MultiSortedCSP` for domain size `d`: `domains` has length
`numVars`, every domain entry is `< d`, and every constraint is well-formed. -/
@[expose] def MultiSortedCSP.WellFormed (d : ℕ) (I : MultiSortedCSP) : Prop :=
  I.domains.length = I.numVars ∧
  (∀ dom ∈ I.domains, ∀ v ∈ dom, v < d) ∧
  (∀ c ∈ I.constraints, c.WellFormed d I.numVars)

/-- Semantic subdomain `D_x ⊆ Fin d` of variable `x` in `I` (empty for `x ≥ I.domains.length`). -/
@[expose] def MultiSortedCSP.domSet (d : ℕ) (I : MultiSortedCSP) (x : ℕ) : Set (Fin d) :=
  {a | a.val ∈ I.domains.getD x []}

/-- Exact solution set of `I` in `Fin I.numVars → Fin d`: assignments choosing each variable from
its subdomain and satisfying every constraint. -/
@[expose] def MultiSortedCSP.solutionSet (d : ℕ) (I : MultiSortedCSP) :
    Set (Fin I.numVars → Fin d) :=
  {σ | (∀ x : Fin I.numVars, σ x ∈ I.domSet d x.val) ∧
    ∀ c ∈ I.constraints, ∃ (hscope : ∀ i : Fin c.scope.length, c.scope[i.val] < I.numVars),
      (fun i : Fin c.scope.length => σ ⟨c.scope[i.val], hscope i⟩) ∈ c.relSet d}

/-- An operation `f : (J → Fin d) → Fin d` of arbitrary arity `J` is a polymorphism of `I` when it
preserves every variable subdomain `I.domSet d x` (`x < I.numVars`) and every constraint relation
`c.relSet d`. -/
@[expose] def MultiSortedCSP.HasPolymorphism (d : ℕ) (I : MultiSortedCSP)
    {J : Type*} (f : (J → Fin d) → Fin d) : Prop :=
  (∀ x < I.numVars, ∀ a : J → Fin d, (∀ j, a j ∈ I.domSet d x) → f a ∈ I.domSet d x) ∧
  (∀ c ∈ I.constraints, IsPolymorphism f (c.relSet d))

/-- Executable local nonemptiness check: every variable domain list and every constraint tuple list
is nonempty. -/
@[expose] def MultiSortedCSP.isLocallyNonempty (I : MultiSortedCSP) : Bool :=
  I.domains.all (fun dom => !dom.isEmpty) &&
  I.constraints.all (fun c => !c.tuples.isEmpty)

/-- Validity of an atomic constraint step `s` from variable `u` to variable `v` in `I`. -/
@[expose] def MultiSortedCSP.ValidStep (I : MultiSortedCSP) (s : PathStep) (u v : ℕ) : Prop :=
  s.constraint ∈ I.constraints ∧
  (∃ hi : s.srcPos < s.constraint.scope.length, s.constraint.scope[s.srcPos]'hi = u) ∧
  (∃ hj : s.dstPos < s.constraint.scope.length, s.constraint.scope[s.dstPos]'hj = v)

/-- Validity of a constraint path `p` from variable `x` to variable `y` in `I`. -/
@[expose] def MultiSortedCSP.IsPath (I : MultiSortedCSP) : ℕ → ℕ → List PathStep → Prop
  | x, y, [] => x = y
  | x, y, s :: ps => ∃ z, I.ValidStep s x z ∧ I.IsPath z y ps

/-- Binary relation on `Fin d` induced by projecting `s.constraint.relSet d` onto coordinates
`(s.srcPos, s.dstPos)` (empty if either position is out of bounds). -/
@[expose] def stepRel (d : ℕ) (s : PathStep) : Set (Fin d × Fin d) :=
  {p | ∃ (hi : s.srcPos < s.constraint.scope.length)
         (hj : s.dstPos < s.constraint.scope.length)
         (t : Fin s.constraint.scope.length → Fin d),
    t ∈ s.constraint.relSet d ∧ t ⟨s.srcPos, hi⟩ = p.1 ∧ t ⟨s.dstPos, hj⟩ = p.2}

/-- Binary relation on `Fin d` induced by composing `stepRel d` along a constraint path (identity
relation on `Fin d` for the empty path). -/
@[expose] def pathRel (d : ℕ) : List PathStep → Set (Fin d × Fin d)
  | [] => {p | p.1 = p.2}
  | s :: ps => {p | ∃ c, (p.1, c) ∈ stepRel d s ∧ (c, p.2) ∈ pathRel d ps}

/-- 1-consistency (arc-consistency with repeated-scope agreement) of `I` for domain size `d`:
every constraint tuple lies in the variable domains and agrees on repeated scope variables, and
every domain element extends to a tuple in every constraint mentioning its variable. -/
@[expose] def MultiSortedCSP.Is1Consistent (d : ℕ) (I : MultiSortedCSP) : Prop :=
  (∀ c ∈ I.constraints, ∀ t ∈ c.relSet d,
    (∀ i : Fin c.scope.length, t i ∈ I.domSet d c.scope[i.val]) ∧
    (∀ i j : Fin c.scope.length, c.scope[i.val] = c.scope[j.val] → t i = t j)) ∧
  (∀ c ∈ I.constraints, ∀ i : Fin c.scope.length, ∀ a ∈ I.domSet d c.scope[i.val],
    ∃ t ∈ c.relSet d, t i = a)

/-- Cycle-consistency of `I` for domain size `d`: `I` is 1-consistent, and for every variable
`x < I.numVars`, value `a ∈ I.domSet d x`, and closed constraint path `p` from `x` to `x`,
`(a, a) ∈ pathRel d p`. -/
@[expose] def MultiSortedCSP.IsCycleConsistent (d : ℕ) (I : MultiSortedCSP) : Prop :=
  I.Is1Consistent d ∧
  ∀ x < I.numVars, ∀ a ∈ I.domSet d x, ∀ p : List PathStep,
    I.IsPath x x p → (a, a) ∈ pathRel d p

/-- Closed-path linkedness relation on `I.domSet d x`: `(a, b) ∈ I.linkedRel d x` iff `a, b ∈ D_x`
and some closed constraint path `p` from `x` to `x` satisfies `(a, b) ∈ pathRel d p`. -/
@[expose] def MultiSortedCSP.linkedRel (d : ℕ) (I : MultiSortedCSP) (x : ℕ) :
    Set (Fin d × Fin d) :=
  {p | p.1 ∈ I.domSet d x ∧ p.2 ∈ I.domSet d x ∧
    ∃ path, I.IsPath x x path ∧ p ∈ pathRel d path}

/-- Filter a constraint's tuple table to tuples whose entries lie in the current domains `doms`
(and `< d`) and agree on repeated scope variables. -/
@[expose] def filterConstraint (d : ℕ) (doms : List (List ℕ)) (c : MultiConstraint) :
    MultiConstraint :=
  let scopeLen := c.scope.length
  { scope := c.scope
    tuples := c.tuples.filter fun t =>
      (List.range scopeLen).all (fun i =>
        let a := t.getD i d
        decide (a < d) && (doms.getD (c.scope.getD i 0) []).any (· == a)) &&
      (List.range scopeLen).all (fun i =>
        (List.range scopeLen).all (fun j =>
          !decide (c.scope.getD i 0 = c.scope.getD j 0) || decide (t.getD i d = t.getD j d))) }

/-- Every tuple `t ∈ c.tuples` of a well-formed constraint `c` arises as `List.ofFn (·.val)` of
a function in `c.relSet d`. -/
theorem MultiConstraint.exists_relSet_of_mem_tuples {d n : ℕ} {c : MultiConstraint}
    (hc : c.WellFormed d n) {t : List ℕ} (ht : t ∈ c.tuples) :
    ∃ tf ∈ c.relSet d, List.ofFn (fun i => (tf i).val) = t := by
  obtain ⟨hlen, hbd⟩ := hc.2 t ht
  have hofFn : List.ofFn (fun i : Fin c.scope.length => t[i.val]'(hlen.symm ▸ i.isLt)) = t :=
    List.ext_getElem (by simp only [List.length_ofFn, hlen]) fun _ _ _ => List.getElem_ofFn ..
  exact ⟨fun i => ⟨t[i.val]'(hlen.symm ▸ i.isLt), hbd _ (List.getElem_mem _)⟩,
    show List.ofFn (fun i : Fin c.scope.length => t[i.val]'(hlen.symm ▸ i.isLt)) ∈ c.tuples from
      hofFn.symm ▸ ht,
    hofFn⟩

/-- Reindexing a constraint's scope without changing its length or tuple list preserves `relSet d`
along `Fin.cast`. -/
theorem mem_relSet_mk_iff {d : ℕ} {s₁ s₂ : List ℕ} {tuples : List (List ℕ)}
    (h : s₁.length = s₂.length) (t : Fin s₁.length → Fin d) :
    t ∈ (⟨s₁, tuples⟩ : MultiConstraint).relSet d ↔
      (fun i : Fin s₂.length => t (i.cast h.symm)) ∈
        (⟨s₂, tuples⟩ : MultiConstraint).relSet d :=
  iff_of_eq (congrArg (· ∈ tuples) (List.ext_getElem (by simp only [List.length_ofFn, h])
    fun _ _ _ => by simp only [List.getElem_ofFn, Fin.cast_mk]))

/-- For `x < I.domains.length`, `a ∈ I.domSet d x` iff `a.val ∈ I.domains[x]`. -/
theorem MultiSortedCSP.mem_domSet_iff_of_lt {d : ℕ} {I : MultiSortedCSP} {x : ℕ}
    (hx : x < I.domains.length) {a : Fin d} :
    a ∈ I.domSet d x ↔ a.val ∈ I.domains[x] := by
  simp only [domSet, Set.mem_ofPred_eq, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hx, Option.getD_some]

/-- Under `I.WellFormed d`, the executable check `I.isLocallyNonempty` holds iff every variable
subdomain `I.domSet d x` and every constraint relation `c.relSet d` is nonempty. -/
theorem MultiSortedCSP.isLocallyNonempty_iff {d : ℕ} {I : MultiSortedCSP} (hwf : I.WellFormed d) :
    I.isLocallyNonempty = true ↔
      (∀ x : Fin I.numVars, (I.domSet d x.val).Nonempty) ∧
      (∀ c ∈ I.constraints, (c.relSet d).Nonempty) := by
  rcases hwf with ⟨hlen, hdom, hcon⟩
  simp only [MultiSortedCSP.isLocallyNonempty, Bool.and_eq_true, List.all_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff]
  refine and_congr ⟨fun h x => ?_, fun h dom hmem => ?_⟩ ⟨fun h c hc => ?_, fun h c hc => ?_⟩
  · have hx : x.val < I.domains.length := hlen.symm ▸ x.isLt
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (h _ (List.getElem_mem hx))
    exact ⟨⟨v, hdom _ (List.getElem_mem hx) v hv⟩, (MultiSortedCSP.mem_domSet_iff_of_lt hx).2 hv⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hmem
    obtain ⟨a, ha⟩ := h ⟨i, hlen ▸ hi⟩
    exact List.ne_nil_of_mem ((MultiSortedCSP.mem_domSet_iff_of_lt hi).1 ha)
  · obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ (h c hc)
    obtain ⟨tf, htf, _⟩ := MultiConstraint.exists_relSet_of_mem_tuples (hcon c hc) ht
    exact ⟨tf, htf⟩
  · obtain ⟨tf, htf⟩ := h c hc
    exact List.ne_nil_of_mem htf

/-- `MultiSortedCSP.isLocallyNonempty` is computable in uniform multi-tape polynomial time. -/
theorem MultiSortedCSP.computableInPolyTime_isLocallyNonempty :
    ComputableInPolyTime MultiSortedCSP.isLocallyNonempty encMultiSortedCSP encBool := by
  polytime [MultiSortedCSP.isLocallyNonempty]

attribute [fun_prop] MultiSortedCSP.computableInPolyTime_isLocallyNonempty

private theorem isPolymorphism_stepRel {d : ℕ} {s : PathStep}
    (hi : s.srcPos < s.constraint.scope.length)
    (hj : s.dstPos < s.constraint.scope.length)
    {J : Type*} {f : (J → Fin d) → Fin d} (hpoly : IsPolymorphism f (s.constraint.relSet d)) :
    IsPolymorphism f {q : Fin 2 → Fin d | (q 0, q 1) ∈ stepRel d s} := by
  intro a ha
  choose _ _ t ht h0 h1 using ha
  exact ⟨hi, hj, fun k => f (fun j => t j k), hpoly t ht,
    congrArg f (funext h0), congrArg f (funext h1)⟩

/-- Concatenation splits valid constraint paths at a unique intermediate variable. -/
theorem MultiSortedCSP.isPath_append_iff {I : MultiSortedCSP} {x z : ℕ}
    {p₁ p₂ : List PathStep} :
    I.IsPath x z (p₁ ++ p₂) ↔ ∃ y, I.IsPath x y p₁ ∧ I.IsPath y z p₂ := by
  induction p₁ generalizing x with
  | nil =>
    simp only [List.nil_append, MultiSortedCSP.IsPath, exists_eq_left']
  | cons s ps ih =>
    simp only [List.cons_append, MultiSortedCSP.IsPath, ih]
    exact ⟨fun ⟨w, hw, y, h1, h2⟩ => ⟨y, ⟨w, hw, h1⟩, h2⟩,
      fun ⟨y, ⟨w, hw, h1⟩, h2⟩ => ⟨w, hw, y, h1, h2⟩⟩

/-- Reversing a valid constraint path from `x` to `y` yields a valid path from `y` to `x`. -/
theorem MultiSortedCSP.IsPath.reverse {I : MultiSortedCSP} {x y : ℕ} {p : List PathStep}
    (hp : I.IsPath x y p) : I.IsPath y x (reversePath p) := by
  induction p generalizing x with
  | nil =>
    cases hp
    rfl
  | cons s ps ih =>
    rcases hp with ⟨z, ⟨hc, hsrc, hdst⟩, hps⟩
    rw [reversePath, List.map_cons, List.reverse_cons, MultiSortedCSP.isPath_append_iff]
    exact ⟨z, ih hps, x, ⟨hc, hdst, hsrc⟩, rfl⟩

/-- Both endpoints of any nonempty valid constraint path lie below `I.numVars` when every
constraint scope variable lies below `I.numVars`. -/
theorem MultiSortedCSP.isPath_endpoints_lt {I : MultiSortedCSP}
    (hscope : ∀ c ∈ I.constraints, ∀ v ∈ c.scope, v < I.numVars) {x y : ℕ} {p : List PathStep}
    (hp : I.IsPath x y p) (hne : p ≠ []) : x < I.numVars ∧ y < I.numVars := by
  induction p generalizing x with
  | nil => exact (hne rfl).elim
  | cons s ps ih =>
    rcases hp with ⟨z, ⟨hc, ⟨hi, rfl⟩, ⟨hj, rfl⟩⟩, hp'⟩
    refine ⟨hscope s.constraint hc _ (List.getElem_mem hi), ?_⟩
    cases ps with
    | nil => exact hp' ▸ hscope s.constraint hc _ (List.getElem_mem hj)
    | cons s' ps' => exact (ih hp' (List.cons_ne_nil s' ps')).2

/-- Relational composition law for `pathRel` under path concatenation. -/
theorem mem_pathRel_append_iff {d : ℕ} {p₁ p₂ : List PathStep} {a c : Fin d} :
    (a, c) ∈ pathRel d (p₁ ++ p₂) ↔ ∃ b, (a, b) ∈ pathRel d p₁ ∧ (b, c) ∈ pathRel d p₂ := by
  induction p₁ generalizing a with
  | nil =>
    simp only [List.nil_append, pathRel, Set.mem_ofPred_eq, exists_eq_left']
  | cons s ps ih =>
    simp only [List.cons_append, pathRel, Set.mem_ofPred_eq, ih]
    exact ⟨fun ⟨x, hx, b, hb, hc⟩ => ⟨b, ⟨x, hx, hb⟩, hc⟩,
      fun ⟨b, ⟨x, hx, hb⟩, hc⟩ => ⟨x, hx, b, hb, hc⟩⟩

/-- Reversing a constraint path transposes its induced binary relation. -/
theorem mem_pathRel_reverse_iff {d : ℕ} {p : List PathStep} {a b : Fin d} :
    (a, b) ∈ pathRel d (reversePath p) ↔ (b, a) ∈ pathRel d p := by
  induction p generalizing a b with
  | nil => exact eq_comm
  | cons s ps ih =>
    have hrev : reversePath (s :: ps) = reversePath ps ++ [s.rev] := by
      simp only [reversePath, List.map_cons, List.reverse_cons]
    rw [hrev, mem_pathRel_append_iff]
    simp only [pathRel, Set.mem_ofPred_eq, exists_eq_right, ih]
    refine exists_congr fun c => and_comm.trans (and_congr_left fun _ => ?_)
    exact ⟨fun ⟨hj, hi, t, ht, h1, h2⟩ => ⟨hi, hj, t, ht, h2, h1⟩,
      fun ⟨hi, hj, t, ht, h1, h2⟩ => ⟨hj, hi, t, ht, h2, h1⟩⟩

/-- Every satisfying assignment of `I` carries endpoints of every valid path into `pathRel`. -/
theorem mem_pathRel_of_solution {d : ℕ} {I : MultiSortedCSP} {σ : Fin I.numVars → Fin d}
    (hσ : σ ∈ I.solutionSet d) {x y : ℕ} (hx : x < I.numVars) (hy : y < I.numVars)
    {p : List PathStep} (hp : I.IsPath x y p) :
    (σ ⟨x, hx⟩, σ ⟨y, hy⟩) ∈ pathRel d p := by
  induction p generalizing x with
  | nil =>
    cases hp
    rfl
  | cons s ps ih =>
    rcases hp with ⟨z, ⟨hc, ⟨hi, hsrc⟩, ⟨hj, hdst⟩⟩, hps⟩
    obtain ⟨hscope, hrel⟩ := hσ.2 s.constraint hc
    have hz : z < I.numVars := hdst ▸ hscope ⟨s.dstPos, hj⟩
    exact ⟨σ ⟨z, hz⟩,
      ⟨hi, hj, fun i => σ ⟨s.constraint.scope[i.val], hscope i⟩, hrel,
        congrArg σ (Fin.ext hsrc), congrArg σ (Fin.ext hdst)⟩,
      ih hz hps⟩

/-- Any operation preserving all constraint relations of `I` preserves the binary relation induced
by every valid constraint path in `I`. -/
theorem isPolymorphism_pathRel {d : ℕ} {I : MultiSortedCSP} {J : Type*}
    {f : (J → Fin d) → Fin d}
    (hpoly : ∀ c ∈ I.constraints, IsPolymorphism f (c.relSet d))
    {x y : ℕ} {p : List PathStep} (hp : I.IsPath x y p) :
    IsPolymorphism f {q : Fin 2 → Fin d | (q 0, q 1) ∈ pathRel d p} := by
  induction p generalizing x with
  | nil =>
    intro a ha
    exact congrArg f (funext ha)
  | cons s ps ih =>
    rcases hp with ⟨z, ⟨hc, ⟨hi, _⟩, ⟨hj, _⟩⟩, hps⟩
    intro a ha
    choose c hc₁ hc₂ using ha
    exact ⟨f c,
      isPolymorphism_stepRel hi hj (hpoly s.constraint hc)
        (fun j => fun | 0 => a j 0 | 1 => c j) hc₁,
      ih hps (fun j => fun | 0 => c j | 1 => a j 1) hc₂⟩

/-- Under 1-consistency, valid constraint paths carry domain elements at the start variable to
domain elements at the end variable. -/
theorem mem_domSet_of_mem_pathRel {d : ℕ} {I : MultiSortedCSP}
    (h1 : I.Is1Consistent d) {u v : ℕ} {p : List PathStep}
    (hp : I.IsPath u v p) {a b : Fin d}
    (ha : a ∈ I.domSet d u) (hab : (a, b) ∈ pathRel d p) :
    b ∈ I.domSet d v := by
  induction p generalizing u a with
  | nil =>
    cases hp
    change a = b at hab
    exact hab ▸ ha
  | cons s ps ih =>
    rcases hp with ⟨z, ⟨hc, _, ⟨hj, hdst⟩⟩, hps⟩
    rcases hab with ⟨c, ⟨_, _, t, ht, _, ht_dst⟩, hcb⟩
    have hmem := (h1.1 s.constraint hc t ht).1 ⟨s.dstPos, hj⟩
    rw [hdst, ht_dst] at hmem
    exact ih hps hmem hcb

/-- Under 1-consistency, every domain element at the start variable of a valid constraint path
extends to some value at the end variable along `pathRel d p`. -/
theorem exists_mem_pathRel_of_is1Consistent {d : ℕ} {I : MultiSortedCSP}
    (h1c : I.Is1Consistent d) {x y : ℕ} {p : List PathStep}
    (hp : I.IsPath x y p) {a : Fin d} (ha : a ∈ I.domSet d x) :
    ∃ b, (a, b) ∈ pathRel d p := by
  induction p generalizing x a with
  | nil =>
    cases hp
    exact ⟨a, rfl⟩
  | cons s ps ih =>
    obtain ⟨z, ⟨hc, ⟨hi, hsrc⟩, ⟨hj, hdst⟩⟩, hps⟩ := hp
    obtain ⟨t, ht, hti⟩ := h1c.2 s.constraint hc ⟨s.srcPos, hi⟩ a (hsrc.symm ▸ ha)
    obtain ⟨b, hb⟩ := ih hps (hdst ▸ (h1c.1 s.constraint hc t ht).1 ⟨s.dstPos, hj⟩)
    exact ⟨b, t ⟨s.dstPos, hj⟩, ⟨hi, hj, t, ht, hti, rfl⟩, hb⟩

/-- A valid constraint path `p` from `u` to `v` whose induced binary relation `pathRel d p` on
`I.domSet d u × I.domSet d v` is the exact graph of a bijection `e : I.domSet d u ≃ I.domSet d v`.
-/
@[expose] def IsBijectionPath (d : ℕ) (I : MultiSortedCSP) (u v : ℕ) (p : List PathStep)
    (e : I.domSet d u ≃ I.domSet d v) : Prop :=
  I.IsPath u v p ∧
  ∀ (a : I.domSet d u) (b : I.domSet d v), (a.val, b.val) ∈ pathRel d p ↔ b = e a

/-- The empty path is a bijection path inducing `Equiv.refl`. -/
theorem isBijectionPath_refl (d : ℕ) (I : MultiSortedCSP) (u : ℕ) :
    IsBijectionPath d I u u [] (Equiv.refl (I.domSet d u)) :=
  ⟨rfl, fun _ _ => eq_comm.trans Subtype.ext_iff.symm⟩

/-- Reversing a bijection path inverts its induced bijection. -/
theorem isBijectionPath_symm {d : ℕ} {I : MultiSortedCSP} {u v : ℕ} {p : List PathStep}
    {e : I.domSet d u ≃ I.domSet d v} (h : IsBijectionPath d I u v p e) :
    IsBijectionPath d I v u (reversePath p) e.symm := by
  refine ⟨h.1.reverse, fun b a => ?_⟩
  rw [mem_pathRel_reverse_iff, h.2 a b, eq_comm, Equiv.eq_symm_apply]

/-- Under 1-consistency, concatenating two bijection paths composes their bijections. -/
theorem isBijectionPath_trans {d : ℕ} {I : MultiSortedCSP} (h1 : I.Is1Consistent d)
    {u v w : ℕ} {p₁ p₂ : List PathStep}
    {e₁ : I.domSet d u ≃ I.domSet d v} {e₂ : I.domSet d v ≃ I.domSet d w}
    (h₁ : IsBijectionPath d I u v p₁ e₁) (h₂ : IsBijectionPath d I v w p₂ e₂) :
    IsBijectionPath d I u w (p₁ ++ p₂) (e₁.trans e₂) := by
  refine ⟨MultiSortedCSP.isPath_append_iff.mpr ⟨v, h₁.1, h₂.1⟩, fun a c => ?_⟩
  rw [mem_pathRel_append_iff]
  constructor
  · rintro ⟨b, hab, hbc⟩
    have hb : b ∈ I.domSet d v := mem_domSet_of_mem_pathRel h1 h₁.1 a.property hab
    rw [(h₂.2 ⟨b, hb⟩ c).mp hbc, (h₁.2 a ⟨b, hb⟩).mp hab, Equiv.trans_apply]
  · rintro rfl
    exact ⟨(e₁ a).val, (h₁.2 a (e₁ a)).mpr rfl,
      (h₂.2 (e₁ a) ((e₁.trans e₂) a)).mpr (Equiv.trans_apply e₁ e₂ a)⟩

/-- Under cycle-consistency, any two bijection paths between the same endpoints `u < I.numVars`
and `v` induce the exact same bijection. -/
theorem isBijectionPath_unique {d : ℕ} {I : MultiSortedCSP} (hcc : I.IsCycleConsistent d)
    {u v : ℕ} (hu : u < I.numVars) {p₁ p₂ : List PathStep}
    {e₁ e₂ : I.domSet d u ≃ I.domSet d v}
    (h₁ : IsBijectionPath d I u v p₁ e₁) (h₂ : IsBijectionPath d I u v p₂ e₂) :
    e₁ = e₂ := by
  have hloop := isBijectionPath_trans hcc.1 h₁ (isBijectionPath_symm h₂)
  refine Equiv.ext fun a => ?_
  have hdiag := hcc.2 u hu a.val a.property (p₁ ++ reversePath p₂) hloop.1
  exact ((Equiv.eq_symm_apply e₂).mp ((hloop.2 a a).mp hdiag)).symm

/-- Any cycle-consistent, domain-nonempty `MultiSortedCSP` admits a domain assignment respecting
every bijective constraint path while optionally pinning any single variable-value pair `(x₀, a₀)`.
-/
theorem exists_bijectionTransport_assignment {d : ℕ} {I : MultiSortedCSP}
    (hcc : I.IsCycleConsistent d)
    (hne : ∀ x : Fin I.numVars, (I.domSet d x.val).Nonempty)
    (pin : Option (Σ x : Fin I.numVars, I.domSet d x.val)) :
    ∃ τ : ∀ x : Fin I.numVars, I.domSet d x.val,
      (∀ x₀ a₀, pin = some ⟨x₀, a₀⟩ → τ x₀ = a₀) ∧
      ∀ (u v : Fin I.numVars) (p : List PathStep) (e : I.domSet d u.val ≃ I.domSet d v.val),
        IsBijectionPath d I u.val v.val p e → τ v = e (τ u) := by
  classical
  let S : Setoid (Fin I.numVars) :=
    { r := fun u v => ∃ (p : List PathStep) (e : I.domSet d u.val ≃ I.domSet d v.val),
        IsBijectionPath d I u.val v.val p e
      iseqv :=
        { refl := fun u => ⟨[], Equiv.refl _, isBijectionPath_refl d I u.val⟩
          symm := fun ⟨p, e, h⟩ => ⟨reversePath p, e.symm, isBijectionPath_symm h⟩
          trans := fun ⟨p₁, e₁, h₁⟩ ⟨p₂, e₂, h₂⟩ =>
            ⟨p₁ ++ p₂, e₁.trans e₂, isBijectionPath_trans hcc.1 h₁ h₂⟩ } }
  let transport {x y : Fin I.numVars} (h : S.r x y) : I.domSet d x.val ≃ I.domSet d y.val :=
    (Classical.choose_spec h).choose
  have htrans : ∀ {x y : Fin I.numVars} {p : List PathStep}
      {e : I.domSet d x.val ≃ I.domSet d y.val},
      IsBijectionPath d I x.val y.val p e → ∀ h : S.r x y, transport h = e :=
    fun {x _ _ _} hbp h => isBijectionPath_unique hcc x.isLt
      (Classical.choose_spec (Classical.choose_spec h)) hbp
  let b (q : Quotient S) : Σ x : Fin I.numVars, I.domSet d x.val :=
    match pin with
    | some p =>
      if Quotient.mk S p.1 = q then p
      else ⟨q.out, (hne q.out).choose, (hne q.out).choose_spec⟩
    | none => ⟨q.out, (hne q.out).choose, (hne q.out).choose_spec⟩
  have hrep : ∀ x : Fin I.numVars, S.r (b (Quotient.mk S x)).1 x := fun x =>
    Quotient.exact <| by
      cases pin <;> dsimp only [b]
      · exact Quotient.out_eq _
      · split_ifs with h <;> [exact h; exact Quotient.out_eq _]
  let τ : ∀ x : Fin I.numVars, I.domSet d x.val := fun x =>
    transport (hrep x) (b (Quotient.mk S x)).2
  have hτ_eq : ∀ {x r : Fin I.numVars} {a : I.domSet d r.val}
      {p : List PathStep} {e : I.domSet d r.val ≃ I.domSet d x.val},
      b (Quotient.mk S x) = ⟨r, a⟩ → IsBijectionPath d I r.val x.val p e → τ x = e a := by
    intro x r a p e hb hbp
    have hval : ∀ (s : Σ z : Fin I.numVars, I.domSet d z.val) (h : S.r s.1 x),
        s = ⟨r, a⟩ → transport h s.2 = e a := by
      rintro _ h rfl; exact congrArg (· a) (htrans hbp h)
    exact hval _ _ hb
  refine ⟨τ, fun x₀ a₀ hpin => hτ_eq (by simp only [b, hpin, ↓reduceIte])
      (isBijectionPath_refl d I x₀.val), fun u v p e hbp => ?_⟩
  obtain ⟨r, a, hbu⟩ : ∃ r a, b (Quotient.mk S u) = ⟨r, a⟩ := ⟨_, _, rfl⟩
  have hfst : (b (Quotient.mk S u)).1 = r := congrArg Sigma.fst hbu
  obtain ⟨p₁, e₁, hp₁⟩ : S.r r u := hfst ▸ hrep u
  rw [hτ_eq hbu hp₁,
    hτ_eq ((Quotient.sound ⟨p, e, hbp⟩ : Quotient.mk S u = Quotient.mk S v) ▸ hbu)
      (isBijectionPath_trans hcc.1 hp₁ hbp),
    Equiv.trans_apply]

end Cslib.Complexity.FinCSP

end

namespace Cslib.Complexity.FinCSP

/-! ### Internal proof-decomposition lemmas for two-endpoint path synchronization -/

/-- Merging two valid constraint paths `p₁, p₂` from `x` to `y` in a cycle-consistent instance
with `x < I.numVars` yields a single valid path `x → y` (explicitly
`(p₂ ++ reversePath p₁) ++ p₁`) whose induced binary relation captures every pair from `p₁` or
`p₂` whose source lies in `I.domSet d x`. -/
theorem sync_two_paths_of_isCycleConsistent {d : ℕ} {I : MultiSortedCSP}
    (hcc : I.IsCycleConsistent d) {x y : ℕ} (hx : x < I.numVars)
    {p₁ p₂ : List PathStep} (hp₁ : I.IsPath x y p₁) (hp₂ : I.IsPath x y p₂) :
    ∃ p : List PathStep, I.IsPath x y p ∧
      (∀ q : Fin d × Fin d, q.1 ∈ I.domSet d x → q ∈ pathRel d p₁ → q ∈ pathRel d p) ∧
      (∀ q : Fin d × Fin d, q.1 ∈ I.domSet d x → q ∈ pathRel d p₂ → q ∈ pathRel d p) := by
  have hloop : I.IsPath x x (p₂ ++ reversePath p₁) :=
    MultiSortedCSP.isPath_append_iff.mpr ⟨y, hp₂, hp₁.reverse⟩
  refine ⟨(p₂ ++ reversePath p₁) ++ p₁,
    MultiSortedCSP.isPath_append_iff.mpr ⟨x, hloop, hp₁⟩, ?_, ?_⟩
  · rintro ⟨a, b⟩ ha hab
    exact mem_pathRel_append_iff.mpr ⟨a, hcc.2 x hx a ha (p₂ ++ reversePath p₁) hloop, hab⟩
  · rintro ⟨a, b⟩ ha hab
    have hb : b ∈ I.domSet d y := mem_domSet_of_mem_pathRel hcc.1 hp₂ ha hab
    obtain ⟨c, hbc⟩ := exists_mem_pathRel_of_is1Consistent hcc.1 hp₁.reverse hb
    rw [List.append_assoc, mem_pathRel_append_iff]
    exact ⟨b, hab, mem_pathRel_append_iff.mpr ⟨c, hbc, mem_pathRel_reverse_iff.mp hbc⟩⟩

end Cslib.Complexity.FinCSP

public section

namespace Cslib.Complexity.FinCSP

open Cslib.Logic

private theorem mem_relSet_filterConstraint_iff {d : ℕ} (doms : List (List ℕ))
    (c : MultiConstraint) (t : Fin c.scope.length → Fin d) :
    t ∈ (filterConstraint d doms c).relSet d ↔
      t ∈ c.relSet d ∧
      (∀ i : Fin c.scope.length, (t i).val ∈ doms.getD c.scope[i.val] []) ∧
      (∀ i j : Fin c.scope.length, c.scope[i.val] = c.scope[j.val] → t i = t j) := by
  simp only [MultiConstraint.relSet, filterConstraint, Set.mem_ofPred_eq, List.mem_filter,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, List.any_eq_true,
    List.mem_range, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, exists_eq_right]
  have hget : ∀ (i : ℕ) (hi : i < c.scope.length),
      (List.ofFn (fun j => (t j).val)).getD i d = (t ⟨i, hi⟩).val := fun i hi => by
    rw [List.getD_ofFn_eq_dite]
    exact dite_eq_left hi
  have hscope (i : ℕ) (hi : i < c.scope.length) : c.scope.getD i 0 = c.scope[i] :=
    List.getD_eq_getElem _ _ hi
  refine and_congr_right fun _ => and_congr ?_ ?_
  · constructor
    · intro h i
      have hi := h i.val i.isLt
      rw [hget i.val i.isLt, hscope i.val i.isLt] at hi
      exact hi.2
    · intro h i hi
      rw [hget i hi, hscope i hi]
      exact ⟨(t ⟨i, hi⟩).isLt, h ⟨i, hi⟩⟩
  · constructor
    · intro h i j hij
      have h' := h i.val i.isLt j.val j.isLt
      rw [hscope i.val i.isLt, hscope j.val j.isLt, hget i.val i.isLt, hget j.val j.isLt] at h'
      exact Fin.ext (h'.resolve_left (not_not.mpr hij))
    · intro h i hi j hj
      rw [hscope i hi, hscope j hj, hget i hi, hget j hj]
      by_cases hij : c.scope[i] = c.scope[j]
      · exact Or.inr (congrArg Fin.val (h ⟨i, hi⟩ ⟨j, hj⟩ hij))
      · exact Or.inl hij

/-- Semantic specification of `filterConstraint d doms c`: filtering a well-formed constraint
preserves well-formedness and retains exactly those tuples in `c.relSet d` whose coordinates lie in
`doms` and agree on repeated scope variables. -/
theorem filterConstraint_spec {d n : ℕ} (doms : List (List ℕ))
    {c : MultiConstraint} (hc : c.WellFormed d n) :
    (filterConstraint d doms c).WellFormed d n ∧
      ∀ t : Fin c.scope.length → Fin d,
        t ∈ (filterConstraint d doms c).relSet d ↔
          t ∈ c.relSet d ∧
          (∀ i : Fin c.scope.length, (t i).val ∈ doms.getD c.scope[i.val] []) ∧
          (∀ i j : Fin c.scope.length, c.scope[i.val] = c.scope[j.val] → t i = t j) :=
  ⟨⟨hc.1, fun t ht => hc.2 t (List.mem_filter.mp ht).1⟩, mem_relSet_filterConstraint_iff doms c⟩

/-- Filtering a constraint `c` against domain lists `doms` preserves any polymorphism `f` of
`c.relSet d` that closes `doms.getD x []` for every `x ∈ c.scope`. -/
theorem isPolymorphism_filterConstraint {d : ℕ} {doms : List (List ℕ)}
    {c : MultiConstraint}
    {K : Type*} {f : (K → Fin d) → Fin d}
    (hpoly : IsPolymorphism f (c.relSet d))
    (hdom : ∀ x ∈ c.scope, ∀ a : K → Fin d,
      (∀ k, (a k).val ∈ doms.getD x []) → (f a).val ∈ doms.getD x []) :
    IsPolymorphism f ((filterConstraint d doms c).relSet d) := by
  intro t ht
  have ht' := fun k => (mem_relSet_filterConstraint_iff doms c (t k)).mp (ht k)
  exact (mem_relSet_filterConstraint_iff doms c _).mpr ⟨hpoly t fun k => (ht' k).1,
    fun i => hdom c.scope[i.val] (List.getElem_mem i.isLt) (fun k => t k i)
      fun k => (ht' k).2.1 i,
    fun i j hij => congrArg f (funext fun k => (ht' k).2.2 i j hij)⟩

/-- Native multi-tape polynomial-time computability of `filterConstraint d` for fixed domain size
`d : ℕ`. -/
theorem computableInPolyTime_filterConstraint (d : ℕ) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List (List ℕ) × MultiConstraint => filterConstraint d p.1 p.2)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary))
        encMultiConstraint)
      encMultiConstraint := by
  polytime [filterConstraint]

attribute [fun_prop] computableInPolyTime_filterConstraint

/-- Closed-path linkedness `I.linkedRel d x` is an equivalence relation on `I.domSet d x`. -/
theorem linkedRel_equivalence (d : ℕ) (I : MultiSortedCSP) (x : ℕ) :
    Equivalence
      (fun a b : {a : Fin d // a ∈ I.domSet d x} ↦ (a.val, b.val) ∈ I.linkedRel d x) := by
  exact ⟨fun a => ⟨a.property, a.property, [], rfl, rfl⟩,
    fun ⟨ha, hb, p, hp, hab⟩ =>
      ⟨hb, ha, reversePath p, hp.reverse, mem_pathRel_reverse_iff.mpr hab⟩,
    fun ⟨ha, _, p₁, hp₁, hab⟩ ⟨_, hc, p₂, hp₂, hbc⟩ =>
      ⟨ha, hc, p₁ ++ p₂, MultiSortedCSP.isPath_append_iff.mpr ⟨x, hp₁, hp₂⟩,
        mem_pathRel_append_iff.mpr ⟨_, hab, hbc⟩⟩⟩

/-- Two-endpoint finite-set path synchronization on cycle-consistent instances: given a valid
source endpoint `x < I.numVars`, a base valid path `p₀` from `x` to `y`, and any finite set `S`
of pairs `(a, b)` with `a ∈ I.domSet d x` each realized by some valid path from `x` to `y`,
there exists a single valid path `p` from `x` to `y` simultaneously realizing every pair in
`S`. -/
theorem MultiSortedCSP.exists_sync_path_of_isCycleConsistent {d : ℕ} {I : MultiSortedCSP}
    (hcc : I.IsCycleConsistent d) {x y : ℕ} (hx : x < I.numVars)
    {p₀ : List PathStep} (hp₀ : I.IsPath x y p₀)
    (S : Finset (Fin d × Fin d))
    (hS : ∀ q ∈ S, q.1 ∈ I.domSet d x ∧
      ∃ p, I.IsPath x y p ∧ q ∈ pathRel d p) :
    ∃ p : List PathStep, I.IsPath x y p ∧ ∀ q ∈ S, q ∈ pathRel d p := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨p₀, hp₀, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | insert a S _ ih =>
    obtain ⟨p₁, hp₁, hp₁S⟩ := ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
    obtain ⟨ha₁, p₂, hp₂, hap₂⟩ := hS a (Finset.mem_insert_self a S)
    obtain ⟨p, hp, hsub₁, hsub₂⟩ := sync_two_paths_of_isCycleConsistent hcc hx hp₁ hp₂
    refine ⟨p, hp, fun q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqS
    · exact hsub₂ q ha₁ hap₂
    · exact hsub₁ q (hS q (Finset.mem_insert_of_mem hqS)).1 (hp₁S q hqS)

/-- Synchronized path-relation polymorphism closure on cycle-consistent instances: given a valid
source endpoint `x < I.numVars`, a base valid path `p₀` from `x` to `y`, and an operation
`f : (K → Fin d) → Fin d` preserving every constraint relation of `I`, if every `a k ∈ I.domSet d x`
is paired with `b k` along some valid path from `x` to `y`, then `(f a, f b)` is realized along a
single valid path from `x` to `y`. -/
theorem MultiSortedCSP.exists_pathRel_apply_of_isCycleConsistent {d : ℕ} {I : MultiSortedCSP}
    (hcc : I.IsCycleConsistent d) {x y : ℕ} (hx : x < I.numVars)
    {p₀ : List PathStep} (hp₀ : I.IsPath x y p₀)
    {K : Type*} {f : (K → Fin d) → Fin d}
    (hpoly : ∀ c ∈ I.constraints, IsPolymorphism f (c.relSet d))
    {a b : K → Fin d}
    (hab : ∀ k, a k ∈ I.domSet d x ∧ ∃ p, I.IsPath x y p ∧ (a k, b k) ∈ pathRel d p) :
    ∃ p : List PathStep, I.IsPath x y p ∧ (f a, f b) ∈ pathRel d p := by
  classical
  let S : Finset (Fin d × Fin d) := Finset.univ.filter fun q => ∃ k, (a k, b k) = q
  obtain ⟨p, hp, hSp⟩ := I.exists_sync_path_of_isCycleConsistent hcc hx hp₀ S fun q hq => by
    obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hq).2
    exact hab k
  exact ⟨p, hp, isPolymorphism_pathRel hpoly hp (fun k => fun | 0 => a k | 1 => b k) fun k =>
    hSp (a k, b k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, rfl⟩)⟩

end Cslib.Complexity.FinCSP

end
