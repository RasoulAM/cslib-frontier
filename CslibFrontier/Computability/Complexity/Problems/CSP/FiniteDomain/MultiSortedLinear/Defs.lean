/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.MultiSorted
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Affine.MultiPrime
public import CslibFrontier.Logics.Polymorphism.FourTypes.Basic

import Mathlib.Data.List.GetD

/-!
# Definitions and compiler for multi-sorted prime-linear CSP quotients

This module defines the prime-linear quotient specification (`LinearQuotientMap`,
`encLinearQuotientMap`), its projection and quotient solution semantics
(`LinearQuotientMap.linearVars`, `linearModuli`, `eval`, `WellFormed`, `projectAssignment`,
`quotientSolutionSet`, `IsWNUQuotient`), the domain WNU algebra builder
(`MultiSortedCSP.domWNUAlg`), and the executable linear-equation compiler and solver
(`compileConstraintPrimeBlock`, `compileConstraintEquations`, `compileMultiSortedLinear`,
`solveMultiSortedLinear`).

For each constraint `c` (and each unary domain constraint on `x ∈ q.linearVars`) and each distinct
prime modulus `p` appearing in `c.scope`, `compileConstraintPrimeBlock` evaluates all tuples of `c`
at `p`-modulus scope positions via `q.maps`, shifts by the first tuple, computes a spanning kernel
basis via `FieldOps.kernelBasisWord (zmodBinOps p)`, and emits one `PrimeEquation ℕ` per kernel
basis row. Repeated scope variables are preserved directly in `PrimeEquation.terms` (where repeated
variable occurrences sum).

## Main definitions

* `Cslib.Complexity.FinCSP.LinearQuotientMap`, `Cslib.Complexity.FinCSP.encLinearQuotientMap`:
  per-variable prime-linear quotient specification (`0` for non-linear variables, prime `p` for
  prime-linear variables, plus lookup tables `maps`) and its framed binary-entry `enc_structure`.
* `Cslib.Complexity.FinCSP.LinearQuotientMap.linearVars`,
  `Cslib.Complexity.FinCSP.LinearQuotientMap.linearModuli`,
  `Cslib.Complexity.FinCSP.LinearQuotientMap.eval`,
  `Cslib.Complexity.FinCSP.LinearQuotientMap.WellFormed`,
  `Cslib.Complexity.FinCSP.LinearQuotientMap.projectAssignment`,
  `Cslib.Complexity.FinCSP.LinearQuotientMap.quotientSolutionSet`,
  `Cslib.Complexity.FinCSP.LinearQuotientMap.IsWNUQuotient`: syntax and semantics of prime-linear
  WNU quotients on `MultiSortedCSP`.
* `Cslib.Complexity.FinCSP.compileConstraintPrimeBlock`,
  `Cslib.Complexity.FinCSP.compileConstraintEquations`,
  `Cslib.Complexity.FinCSP.compileMultiSortedLinear`,
  `Cslib.Complexity.FinCSP.solveMultiSortedLinear`: executable compilation into `MultiPrimeInstance`
  and delegation to `MultiPrimeCoset.solveLinear`.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.domWNUAlg`: induced `IdemAlg (wnuSig m)` on each
  variable subdomain `I.domSet d x.val`.

## Main results

* `Cslib.Complexity.FinCSP.LinearQuotientMap.linearVars_spec`,
  `Cslib.Complexity.FinCSP.LinearQuotientMap.getD_linearVars_mem`,
  `Cslib.Complexity.FinCSP.LinearQuotientMap.idxOf_linearVars_spec`,
  `Cslib.Complexity.FinCSP.LinearQuotientMap.forall_linearCoord_eq_iff`,
  `Cslib.Complexity.FinCSP.LinearQuotientMap.projectAssignment_eq_eval`: duplicate-freeness,
  coordinate lookup, `MultiPrimeAssignment.extend` matching, and `projectAssignment` alignment for
  `q.linearVars` and `q.linearModuli`.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012] (background algebraic foundations).
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017] (background survey on algebraic CSPs).
-/

public section

namespace Cslib.Complexity.FinCSP

open Cslib.FieldOps Cslib.Logic Turing.MultiTapeTM

/-- Per-variable prime-linear quotient specification for a `MultiSortedCSP`: `moduli[x] = 0` marks
non-linear variables and prime `moduli[x] = p` marks prime-linear quotient variables with
domain-value-to-residue lookup table `maps[x]`. -/
structure LinearQuotientMap where
  /-- Per-variable modulus (`0` for non-linear variables, prime `p` for prime-linear quotient
  variables). -/
  moduli : List ℕ
  /-- Per-variable lookup tables mapping domain value `a` to residue `maps[x][a]` mod
  `moduli[x]`. -/
  maps : List (List ℕ)
deriving DecidableEq, Repr

/-- Framed binary-entry encoding of `LinearQuotientMap`: binary-encoded `moduli` and nested
binary-entry lookup tables `maps`. -/
enc_structure encLinearQuotientMap : LinearQuotientMap where
  moduli : (encList encNat),
  maps : (encList (encList encNat))

/-- Ordered list of variable indices `< q.moduli.length` assigned a nonzero modulus. -/
@[expose] def LinearQuotientMap.linearVars (q : LinearQuotientMap) : List ℕ :=
  (List.range q.moduli.length).filter fun x => decide (q.moduli.getD x 0 ≠ 0)

/-- Prime moduli aligned with `q.linearVars`. -/
@[expose] def LinearQuotientMap.linearModuli (q : LinearQuotientMap) : List ℕ :=
  q.linearVars.map fun x => q.moduli.getD x 0

/-- Structural specification of `q.linearVars` and `q.linearModuli`: duplicate-free, exact
membership characterization, equal length, and entrywise modulus alignment. -/
theorem LinearQuotientMap.linearVars_spec (q : LinearQuotientMap) :
    q.linearVars.Nodup ∧
    (∀ x, x ∈ q.linearVars ↔ x < q.moduli.length ∧ q.moduli.getD x 0 ≠ 0) ∧
    q.linearModuli.length = q.linearVars.length ∧
    (∀ k : Fin q.linearModuli.length,
      q.linearModuli[k] = q.moduli.getD (q.linearVars.getD k.val 0) 0) := by
  have hlen : q.linearModuli.length = q.linearVars.length := List.length_map _
  refine ⟨List.nodup_range.filter _, ?_, hlen, ?_⟩
  · intro x
    simp only [linearVars, List.mem_filter, List.mem_range, decide_eq_true_eq]
  · intro k
    have hk : k.val < q.linearVars.length := hlen ▸ k.isLt
    rw [Fin.getElem_fin]
    simp only [linearModuli, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk, Option.getD_some]

/-- Every coordinate `k : Fin q.linearModuli.length` refers to a variable in `q.linearVars`. -/
theorem LinearQuotientMap.getD_linearVars_mem (q : LinearQuotientMap)
    (k : Fin q.linearModuli.length) :
    q.linearVars.getD k.val 0 ∈ q.linearVars := by
  have hkl : k.val < q.linearVars.length := q.linearVars_spec.2.2.1 ▸ k.isLt
  rw [List.getD_eq_getElem _ _ hkl]
  exact List.getElem_mem hkl

/-- For any variable `x` with nonzero modulus `q.moduli.getD x 0 ≠ 0`, `q.linearVars.idxOf x`
is the unique coordinate in `Fin q.linearModuli.length` mapped to `x`, and carries modulus
`q.moduli.getD x 0`. -/
theorem LinearQuotientMap.idxOf_linearVars_spec (q : LinearQuotientMap) {x : ℕ}
    (hx : q.moduli.getD x 0 ≠ 0) :
    q.linearVars.idxOf x < q.linearModuli.length ∧
    q.linearModuli.getD (q.linearVars.idxOf x) 0 = q.moduli.getD x 0 ∧
    ∀ k : Fin q.linearModuli.length,
      q.linearVars.getD k.val 0 = x ↔ k.val = q.linearVars.idxOf x := by
  obtain ⟨hnodup, hmem, hlen, halign⟩ := q.linearVars_spec
  have hx_mem : x ∈ q.linearVars := (hmem x).2
    ⟨Nat.lt_of_not_ge fun hge => hx (List.getD_eq_default _ _ hge), hx⟩
  have hlt_v : q.linearVars.idxOf x < q.linearVars.length := List.idxOf_lt_length_of_mem hx_mem
  have hlt_m : q.linearVars.idxOf x < q.linearModuli.length := hlen.symm ▸ hlt_v
  have hget : q.linearVars.getD (q.linearVars.idxOf x) 0 = x :=
    (List.getD_eq_getElem _ _ hlt_v).trans (List.getElem_idxOf hlt_v)
  refine ⟨hlt_m, (List.getD_eq_getElem _ _ hlt_m).trans
    ((halign ⟨_, hlt_m⟩).trans (by rw [hget])), fun k => ?_⟩
  rw [List.getD_eq_getElem _ _ (hlen ▸ k.isLt)]
  exact ⟨fun h => by rw [← h, hnodup.idxOf_getElem],
    fun h => by simpa only [h] using List.getElem_idxOf hlt_v⟩

/-- Quotient residue of domain value `a` at variable `x` in `ZMod (q.moduli.getD x 0)`. -/
@[expose] def LinearQuotientMap.eval (q : LinearQuotientMap) (x a : ℕ) :
    ZMod (q.moduli.getD x 0) :=
  (((q.maps.getD x []).getD a 0 : ℕ) : ZMod (q.moduli.getD x 0))

/-- Structural well-formedness of `q` relative to `I`: `q.moduli` has length `I.numVars` and
every variable modulus is either `0` (non-linear) or prime. -/
@[expose] def LinearQuotientMap.WellFormed (q : LinearQuotientMap) (I : MultiSortedCSP) : Prop :=
  q.moduli.length = I.numVars ∧
  ∀ x < I.numVars, q.moduli.getD x 0 = 0 ∨ (q.moduli.getD x 0).Prime

/-- Project a CSP assignment `σ : Fin I.numVars → Fin d` onto the prime-linear quotient
coordinates `q.linearVars` (defaulting out-of-range variable indices to `0`). -/
@[expose] def LinearQuotientMap.projectAssignment (q : LinearQuotientMap) (d : ℕ)
    (I : MultiSortedCSP) (σ : Fin I.numVars → Fin d) :
    MultiPrimeAssignment q.linearModuli :=
  fun k =>
    let x := q.linearVars.getD k.val 0
    if h : x < I.numVars then
      (((q.maps.getD x []).getD (σ ⟨x, h⟩).val 0 : ℕ) : ZMod q.linearModuli[k])
    else 0

/-- At any variable `x` with nonzero modulus `q.moduli.getD x 0 ≠ 0`, matching `y` on every
coordinate `k : Fin q.linearModuli.length` with `q.linearVars.getD k.val 0 = x` is equivalent to
matching `(MultiPrimeAssignment.extend y (q.linearVars.idxOf x)).val` in
`ZMod (q.moduli.getD x 0)`. -/
theorem LinearQuotientMap.forall_linearCoord_eq_iff (q : LinearQuotientMap)
    (y : MultiPrimeAssignment q.linearModuli) {x a : ℕ} (hx : q.moduli.getD x 0 ≠ 0) :
    (∀ k : Fin q.linearModuli.length, q.linearVars.getD k.val 0 = x →
      ((q.eval x a).val : ZMod q.linearModuli[k]) = y k) ↔
    q.eval x a = ((MultiPrimeAssignment.extend y (q.linearVars.idxOf x)).val :
      ZMod (q.moduli.getD x 0)) := by
  obtain ⟨hk_lt, hmod_getD, huniq⟩ := q.idxOf_linearVars_spec hx
  let k₀ : Fin q.linearModuli.length := ⟨q.linearVars.idxOf x, hk_lt⟩
  have hmod : q.linearModuli[k₀] = q.moduli.getD x 0 :=
    (List.getD_eq_getElem _ _ hk_lt).symm.trans hmod_getD
  have : NeZero (q.moduli.getD x 0) := ⟨hx⟩
  have hiff : ∀ {m₁ m₂ : ℕ} [NeZero m₁] (u : ZMod m₁) (v : ZMod m₂), m₁ = m₂ →
      (((u.val : ZMod m₂) = v) ↔ u = (v.val : ZMod m₁)) := by
    rintro _ _ _ u v rfl
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [MultiPrimeAssignment.val_extend y hk_lt]
  exact ⟨fun h => (hiff _ _ hmod.symm).1 (h k₀ ((huniq k₀).2 rfl)),
    fun h k hk => (Fin.ext ((huniq k).1 hk) : k = k₀) ▸ (hiff _ _ hmod.symm).2 h⟩

/-- At any coordinate `k : Fin q.linearModuli.length` pointing to variable `x : Fin I.numVars`,
`q.projectAssignment d I σ k` equals the cast of `(q.eval x.val (σ x).val).val`. -/
theorem LinearQuotientMap.projectAssignment_eq_eval {d : ℕ} {I : MultiSortedCSP}
    (q : LinearQuotientMap) (σ : Fin I.numVars → Fin d)
    (x : Fin I.numVars) (k : Fin q.linearModuli.length)
    (hk : q.linearVars.getD k.val 0 = x.val) :
    ((q.eval x.val (σ x).val).val : ZMod q.linearModuli[k]) =
      q.projectAssignment d I σ k := by
  have : NeZero (q.moduli.getD x.val 0) :=
    ⟨((q.linearVars_spec.2.1 x.val).1 (hk ▸ q.getD_linearVars_mem k)).2⟩
  have hmod : q.linearModuli[k] = q.moduli.getD x.val 0 := by
    rw [q.linearVars_spec.2.2.2 k, hk]
  simp only [projectAssignment, hk, x.isLt, dite_true, eval]
  rw [hmod]
  exact ZMod.natCast_zmod_val _

/-- Exact quotient solution set in `MultiPrimeAssignment q.linearModuli`: assignments `y` locally
witnessed by some domain value `a ∈ I.domSet d x` at every variable `x < I.numVars` and some
tuple `t ∈ c.relSet d` at every constraint `c ∈ I.constraints` matching `y` on all linear
coordinates. -/
@[expose] def LinearQuotientMap.quotientSolutionSet (q : LinearQuotientMap) (d : ℕ)
    (I : MultiSortedCSP) : Set (MultiPrimeAssignment q.linearModuli) :=
  {y | (∀ x : Fin I.numVars, ∃ a ∈ I.domSet d x.val,
         ∀ k : Fin q.linearModuli.length, q.linearVars.getD k.val 0 = x.val →
           ((q.eval x.val a.val).val : ZMod q.linearModuli[k]) = y k) ∧
       (∀ c ∈ I.constraints, ∃ t ∈ c.relSet d,
         ∀ i : Fin c.scope.length, ∀ k : Fin q.linearModuli.length,
           q.linearVars.getD k.val 0 = c.scope[i.val] →
             ((q.eval c.scope[i.val] (t i).val).val : ZMod q.linearModuli[k]) = y k)}

/-- `q` is a prime-linear WNU quotient of `I` with respect to `w : (Fin m → Fin d) → Fin d`:
`q` is well-formed for `I`, `2 ≤ m`, `w` is a polymorphism of `I`, every constraint tuple lies in
the corresponding variable domains, and `q.eval x` sends `w` to the coordinatewise sum on
`I.domSet d x` at every prime-linear variable `x < I.numVars`. -/
@[expose] def LinearQuotientMap.IsWNUQuotient {m : ℕ} (q : LinearQuotientMap) (d : ℕ)
    (I : MultiSortedCSP) (w : (Fin m → Fin d) → Fin d) : Prop :=
  q.WellFormed I ∧
  2 ≤ m ∧
  I.HasPolymorphism d w ∧
  (∀ c ∈ I.constraints, ∀ t ∈ c.relSet d,
    ∀ i : Fin c.scope.length, t i ∈ I.domSet d c.scope[i.val]) ∧
  (∀ x < I.numVars, (q.moduli.getD x 0).Prime →
    ∀ a : Fin m → Fin d, (∀ k : Fin m, a k ∈ I.domSet d x) →
      q.eval x (w a).val = ∑ k : Fin m, q.eval x (a k).val)

/-- Compile the `p`-prime coordinate block of a constraint `c` into linear `PrimeEquation ℕ`s via
`FieldOps.kernelBasisWord (zmodBinOps p)` on shifted quotient tuple rows. Emits the unsatisfiable
constant equation `[⟨2, [], 1⟩]` when `c.tuples` is empty. -/
@[expose] def compileConstraintPrimeBlock (q : LinearQuotientMap) (c : MultiConstraint)
    (p : ℕ) : List (PrimeEquation ℕ) :=
  let ops := zmodBinOps p
  let pos := (List.range c.scope.length).filter fun i =>
    decide (q.moduli.getD (c.scope.getD i 0) 0 = p)
  if c.tuples.isEmpty then
    [⟨2, [], 1⟩]
  else
    let vars := q.linearVars
    let evalTuple (t : List ℕ) : List ℕ :=
      pos.map fun i =>
        let x := c.scope.getD i 0
        ops.norm ((q.maps.getD x []).getD (t.getD i 0) 0)
    let u₀ := evalTuple (c.tuples.getD 0 [])
    let shifted := c.tuples.map fun t =>
      let u := evalTuple t
      (List.range pos.length).map fun j =>
        ops.sub (u.getD j ops.zero) (u₀.getD j ops.zero)
    let basis := ops.kernelBasisWord pos.length shifted
    basis.map fun row =>
      let terms := (List.range pos.length).map fun j =>
        let x := c.scope.getD (pos.getD j 0) 0
        ⟨vars.idxOf x, row.getD j ops.zero⟩
      ⟨p, terms, ops.dot row u₀⟩

/-- Compile a single multi-sorted constraint `c` into single-prime linear equations across all
distinct nonzero moduli occurring in `c.scope`. Emits `[⟨2, [], 1⟩]` if `c.tuples` is empty. -/
@[expose] def compileConstraintEquations (q : LinearQuotientMap) (c : MultiConstraint) :
    List (PrimeEquation ℕ) :=
  if c.tuples.isEmpty then
    [⟨2, [], 1⟩]
  else
    let primes :=
      ((c.scope.map fun x => q.moduli.getD x 0).filter fun p => decide (p ≠ 0)).dedup
    primes.flatMap (compileConstraintPrimeBlock q c)

/-- Compile a multi-sorted CSP `I` and prime-linear quotient map `q` into a `MultiPrimeInstance`
on `q.linearModuli`. Emits `[⟨2, [], 1⟩]` when `I.domains.length != I.numVars` or
`!I.isLocallyNonempty`; otherwise compiles unary domain constraints for `x ∈ q.linearVars`
together with every `c ∈ I.constraints`. -/
@[expose] def compileMultiSortedLinear (I : MultiSortedCSP) (q : LinearQuotientMap) :
    MultiPrimeInstance :=
  { moduli := q.linearModuli
    equations :=
      if I.domains.length != I.numVars || !I.isLocallyNonempty then
        [⟨2, [], 1⟩]
      else
        let domEqs := (q.linearVars.map fun x =>
          ⟨[x], (I.domains.getD x []).map fun a => [a]⟩).flatMap (compileConstraintEquations q)
        let conEqs := I.constraints.flatMap (compileConstraintEquations q)
        domEqs ++ conEqs
    cosets := [] }

/-- Solve the prime-linear quotient system of `I` under `q` by compiling to `MultiPrimeInstance`
and delegating to `MultiPrimeCoset.solveLinear`. -/
@[expose] def solveMultiSortedLinear (I : MultiSortedCSP) (q : LinearQuotientMap) :
    Option MultiPrimeCoset :=
  MultiPrimeCoset.solveLinear (compileMultiSortedLinear I q)

/-- Induced `IdemAlg (wnuSig m)` on the subdomain `I.domSet d x.val` of variable `x` from an
idempotent polymorphism `w` of `I`. -/
@[expose] def MultiSortedCSP.domWNUAlg {m : ℕ} [NeZero m] (I : MultiSortedCSP) (d : ℕ)
    (w : (Fin m → Fin d) → Fin d) (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hpoly : I.HasPolymorphism d w) (x : Fin I.numVars) :
    Cslib.Logic.Polymorphism.IdemAlg (Cslib.Logic.Polymorphism.IdemAlg.wnuSig m)
      (I.domSet d x.val) :=
  Cslib.Logic.Polymorphism.IdemAlg.wnuAlg m
    (fun a => ⟨w (fun k => (a k).val), hpoly.1 x.val x.isLt _ fun k => (a k).property⟩)
    (fun a => Subtype.ext (hw_idem a.val))

end Cslib.Complexity.FinCSP

end
