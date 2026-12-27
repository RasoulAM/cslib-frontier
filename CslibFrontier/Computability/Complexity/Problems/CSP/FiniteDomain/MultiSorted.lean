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
public import CslibFrontier.Logics.Polymorphism

/-!
# Multi-sorted finite-domain CSP instances, path relations, cycle-consistency, and linkedness

This module defines the multi-sorted finite-domain constraint satisfaction representation
(`MultiConstraint`, `MultiSortedCSP`), its framed unary-indexed `enc_structure` encodings
(`encMultiConstraint`, `encMultiSortedCSP`), constraint paths (`PathStep`, `ValidStep`, `IsPath`,
`stepRel`, `pathRel`), 1-consistency (`Is1Consistent`), cycle-consistency (`IsCycleConsistent`),
and the closed-path linkedness relation (`linkedRel`).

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
  `Cslib.Complexity.FinCSP.MultiSortedCSP.isLocallyNonempty`: syntax and semantics of multi-sorted
  CSPs over `Fin d`.
* `Cslib.Complexity.FinCSP.PathStep`, `Cslib.Complexity.FinCSP.PathStep.rev`,
  `Cslib.Complexity.FinCSP.reversePath`, `Cslib.Complexity.FinCSP.MultiSortedCSP.ValidStep`,
  `Cslib.Complexity.FinCSP.MultiSortedCSP.IsPath`, `Cslib.Complexity.FinCSP.stepRel`,
  `Cslib.Complexity.FinCSP.pathRel`: atomic constraint steps, constraint paths, and their induced
  binary relations on `Fin d`.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.Is1Consistent`,
  `Cslib.Complexity.FinCSP.MultiSortedCSP.IsCycleConsistent`,
  `Cslib.Complexity.FinCSP.MultiSortedCSP.linkedRel`: 1-consistency (arc-consistency with scope
  agreement), cycle-consistency, and closed-path linkedness.

## Main results

* `Cslib.Complexity.FinCSP.MultiSortedCSP.isPath_append_iff`,
  `Cslib.Complexity.FinCSP.MultiSortedCSP.IsPath.reverse`,
  `Cslib.Complexity.FinCSP.MultiSortedCSP.isPath_endpoints_lt`: composition, reversal, and endpoint
  bounds for valid constraint paths.
* `Cslib.Complexity.FinCSP.mem_pathRel_append_iff`,
  `Cslib.Complexity.FinCSP.mem_pathRel_reverse_iff`: path-relation composition and transpose.
* `Cslib.Complexity.FinCSP.mem_pathRel_of_solution`: every solution tracks every valid constraint
  path.
* `Cslib.Complexity.FinCSP.isPolymorphism_pathRel`: every constraint polymorphism preserves the
  binary relation induced by any valid constraint path.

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

/-- For `x < I.domains.length`, `a ∈ I.domSet d x` iff `a.val ∈ I.domains[x]`. -/
theorem MultiSortedCSP.mem_domSet_iff_of_lt {d : ℕ} {I : MultiSortedCSP} {x : ℕ}
    (hx : x < I.domains.length) {a : Fin d} :
    a ∈ I.domSet d x ↔ a.val ∈ I.domains[x] := by
  simp only [domSet, Set.mem_ofPred_eq, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hx, Option.getD_some]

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

end Cslib.Complexity.FinCSP

end
