/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.MultiSorted
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.DomainAlg
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Affine.MultiPrime
public import CslibFrontier.Logics.Polymorphism.PCLinear
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.MultiSortedLinear.Defs

import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.MultiSortedLinear.AffineCompile
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.MultiSortedLinear.Decouple
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.MultiSortedLinear.PolyTime

/-!
# Multi-sorted prime-linear CSP compilation, solver, and PC/linear decoupling

This module provides the headline compilation, solving, decoupling, and polynomial-time
computability theorems for prime-linear WNU quotients of multi-sorted finite-domain CSPs
(`MultiSortedCSP`):

1. **Exact prime-linear compilation** (`compileMultiSortedLinear_spec`): for any well-formed
   `MultiSortedCSP` and prime-linear WNU quotient `q`, `compileMultiSortedLinear I q` produces a
   well-formed `MultiPrimeInstance` whose `solutionSet` equals `q.quotientSolutionSet d I`
   (handling repeated scope variables, nullary constraints, empty domains/tuples, and
   `q.linearVars = []`).
2. **Exact prime-linear solver** (`solveMultiSortedLinear_spec`): composing with
   `MultiPrimeCoset.solveLinear` yields exact `Option MultiPrimeCoset` characterization,
   well-formedness and witness extraction for returned cosets, and satisfiability equivalence.
3. **PC / prime-linear decoupling under cycle-consistency** (`pc_linear_decouple_spec`): in a
   well-formed, cycle-consistent instance with an idempotent WNU polymorphism `w` whose variables
   partition into subsingleton, `IsGoodPC`, and bijective prime-linear domains, every quotient
   solution `y ∈ q.quotientSolutionSet d I` lifts to a full CSP solution while independently
   allowing any single `IsGoodPC` variable `x₀` to be pinned to any value `a₀ ∈ I.domSet d x₀.val`;
   consequently `I` is satisfiable iff `solveMultiSortedLinear I q` returns `some _`.
4. **Uniform multi-tape polynomial time** (`computableInPolyTime_solveMultiSortedLinear`):
   `solveMultiSortedLinear` is `ComputableInPolyTime` under
   `encProd encMultiSortedCSP encLinearQuotientMap → encOption encMultiPrimeCoset`.

The implementation is factored across four focused submodules under `MultiSortedLinear/`:
`Defs` (structures, encodings, compiler), `AffineCompile` (finite-group affine-Maltsev closure,
prime-block splitting, and `kernelBasisWord` exactness), `Decouple` (cycle-consistent
bijection-path transport and constraintwise `subdirect_pc_primeLinear_decomp`), and `PolyTime`
(uniform multi-tape polynomial-time compilation certificates).

This is an independent formulation citing [Barto and Kozik][BartoKozik2012] and
[Barto, Krokhin, and Willard][BartoKrokhinWillard2017] for background algebraic foundations.

## Main definitions

All public prime-linear quotient definitions (`LinearQuotientMap`, `encLinearQuotientMap`,
`LinearQuotientMap.linearVars`, `linearModuli`, `eval`, `WellFormed`, `projectAssignment`,
`quotientSolutionSet`, `IsWNUQuotient`, `compileConstraintPrimeBlock`,
`compileConstraintEquations`, `compileMultiSortedLinear`, `solveMultiSortedLinear`) are
re-exported from
`CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.MultiSortedLinear.Defs`, and
`MultiSortedCSP.domWNUAlg` is re-exported from
`CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.DomainAlg`.

## Main results

* `Cslib.Complexity.FinCSP.compileMultiSortedLinear_spec`: well-formedness and exact
  quotient-solution-set equality of `compileMultiSortedLinear I q`.
* `Cslib.Complexity.FinCSP.solveMultiSortedLinear_spec`: exact solution-set coset, witness
  extraction, and nonemptiness equivalence for `solveMultiSortedLinear I q`.
* `Cslib.Complexity.FinCSP.pc_linear_decouple_spec`: independent lifting and `IsGoodPC` pinning
  of quotient solutions under cycle-consistency, yielding exact satisfiability equivalence with
  `solveMultiSortedLinear I q`.
* `Cslib.Complexity.FinCSP.computableInPolyTime_solveMultiSortedLinear`: uniform multi-tape
  polynomial-time certificate for `solveMultiSortedLinear`.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012] (background algebraic foundations).
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017] (background survey on algebraic CSPs).
-/

public section

namespace Cslib.Complexity.FinCSP

/-- Exact compilation specification: `compileMultiSortedLinear I q` is well-formed and has
`solutionSet` equal to `q.quotientSolutionSet d I`. -/
theorem compileMultiSortedLinear_spec {d m : ℕ} {I : MultiSortedCSP}
    {q : LinearQuotientMap} {w : (Fin m → Fin d) → Fin d}
    (hwf : I.WellFormed d) (hq : q.IsWNUQuotient d I w) :
    (compileMultiSortedLinear I q).WellFormed ∧
    (compileMultiSortedLinear I q).solutionSet = q.quotientSolutionSet d I := by
  have hbeq : (I.domains.length != I.numVars) = false := bne_eq_false_iff_eq.mpr hwf.1
  have hcos : (compileMultiSortedLinear I q).cosets = [] := rfl
  cases hne : I.isLocallyNonempty
  · have heqs : (compileMultiSortedLinear I q).equations = [⟨2, [], 1⟩] := by
      simp only [compileMultiSortedLinear, hbeq, hne, Bool.not_false, Bool.false_or, ↓reduceIte]
    refine ⟨⟨linearModuli_prime hq.1, fun e he => List.mem_singleton.1 (heqs ▸ he) ▸
      ⟨Nat.prime_two, fun _ ht => (List.not_mem_nil ht).elim⟩,
      fun _ h => (List.not_mem_nil h).elim⟩, Set.ext fun y => ?_⟩
    simp only [MultiPrimeInstance.solutionSet, Set.mem_ofPred_eq, heqs, hcos,
      List.mem_singleton, forall_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      PrimeEquation.Holds, List.map_nil, List.sum_nil]
    refine ⟨fun h => False.elim ((by decide : (0 : ZMod 2) ≠ 1) h), fun hy =>
      (Bool.false_ne_true (hne.symm.trans ((I.isLocallyNonempty_iff hwf).2
        ⟨fun x => (hy.1 x).imp fun _ h => h.1, fun c hc => (hy.2 c hc).imp fun _ h => h.1⟩))).elim⟩
  · have hdom_ne := ((I.isLocallyNonempty_iff hwf).1 hne).1
    let domCon (x : ℕ) : MultiConstraint := ⟨[x], (I.domains.getD x []).map ([·])⟩
    have heqs : (compileMultiSortedLinear I q).equations =
        (q.linearVars.map domCon).flatMap (compileConstraintEquations q) ++
          I.constraints.flatMap (compileConstraintEquations q) := by
      simp only [compileMultiSortedLinear, hbeq, hne, Bool.not_true, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte, domCon]
    have hxlt_of_mem : ∀ x ∈ q.linearVars, x < I.numVars := fun x hx =>
      hq.1.1 ▸ ((q.linearVars_spec.2.1 x).1 hx).1
    have hdom_spec (x : ℕ) (hx : x ∈ q.linearVars) :
        (∀ e ∈ compileConstraintEquations q (domCon x), e.WellFormed (q.linearModuli.getD · 0)) ∧
        ∀ y : MultiPrimeAssignment q.linearModuli,
          (∀ e ∈ compileConstraintEquations q (domCon x), e.Holds (MultiPrimeAssignment.extend y)) ↔
            ∃ a ∈ I.domSet d x, ∀ k : Fin q.linearModuli.length,
              q.linearVars.getD k.val 0 = x →
                ((q.eval x a.val).val : ZMod q.linearModuli[k]) = y k := by
      have hxlt := hxlt_of_mem x hx
      have hrel (t : Fin 1 → Fin d) : t ∈ (domCon x).relSet d ↔ t 0 ∈ I.domSet d x := by
        change List.ofFn (fun i : Fin 1 => (t i).val) ∈ (I.domains.getD x []).map ([·]) ↔
          (t 0).val ∈ I.domains.getD x []
        simp only [List.ofFn_succ, List.ofFn_zero, List.mem_map, List.cons.injEq, and_true,
          exists_eq_right]
      have hc_wf : (domCon x).WellFormed d I.numVars :=
        ⟨fun z hz => List.mem_singleton.1 hz ▸ hxlt, fun t ht => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hwf.1.symm ▸ hxlt),
            Option.getD_some] at ha
          exact ⟨rfl, fun v hv => List.mem_singleton.1 hv ▸ hwf.2.1 _ (List.getElem_mem _) a ha⟩⟩
      obtain ⟨hwf_e, hiff_e⟩ := compileConstraintEquations_spec hc_wf
        hq.1 hq.2.1 (fun t ht i => Fin.eq_zero i ▸ (hrel t).1 ht)
        (fun ts hts => (hrel _).2 (hq.2.2.1.1 x hxlt _ fun r => (hrel _).1 (hts r))) hq.2.2.2.2
      exact ⟨hwf_e, fun y => (hiff_e y).trans ⟨fun ⟨t, ht, hm⟩ => ⟨t 0, (hrel t).1 ht, hm 0⟩,
        fun ⟨a, ha, hm⟩ => ⟨fun _ => a, (hrel _).2 ha, fun i => Fin.eq_zero i ▸ hm⟩⟩⟩
    have hcon_spec := fun c hc =>
      compileConstraintEquations_spec (hwf.2.2 c hc) hq.1 hq.2.1
        (hq.2.2.2.1 c hc) (hq.2.2.1.2 c hc) hq.2.2.2.2
    refine ⟨⟨linearModuli_prime hq.1, fun e he => ?_, fun _ h => (List.not_mem_nil h).elim⟩,
      Set.ext fun y => ?_⟩
    · simp only [heqs, List.mem_append, List.mem_flatMap, List.mem_map] at he
      exact he.elim (fun ⟨_, ⟨x, hx, rfl⟩, heq⟩ => (hdom_spec x hx).1 e heq)
        fun ⟨c, hc, heq⟩ => (hcon_spec c hc).1 e heq
    · simp only [MultiPrimeInstance.solutionSet, LinearQuotientMap.quotientSolutionSet,
        Set.mem_ofPred_eq, heqs, hcos, List.mem_append, List.mem_flatMap,
        List.mem_map, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      refine ⟨fun hy => ⟨fun x => ?_, fun c hc =>
          ((hcon_spec c hc).2 y).1 fun e he => hy e (Or.inr ⟨c, hc, he⟩)⟩,
        fun ⟨hdom_y, hcon_y⟩ e h => h.elim
          (fun ⟨_, ⟨x, hx, rfl⟩, he⟩ =>
            ((hdom_spec x hx).2 y).2 (hdom_y ⟨x, hxlt_of_mem x hx⟩) e he)
          (fun ⟨c, hc, he⟩ => ((hcon_spec c hc).2 y).2 (hcon_y c hc) e he)⟩
      by_cases hx : x.val ∈ q.linearVars
      · exact ((hdom_spec x.val hx).2 y).1 fun e he =>
          hy e (Or.inl ⟨domCon x.val, ⟨x.val, hx, rfl⟩, he⟩)
      · exact (hdom_ne x).elim fun a ha =>
          ⟨a, ha, fun k hk => absurd (hk ▸ q.getD_linearVars_mem k) hx⟩

/-- Exact solver specification for `solveMultiSortedLinear I q`: `optToSet` equals
`q.quotientSolutionSet d I`, every returned coset `C` is well-formed with witness in
`q.quotientSolutionSet d I`, and `q.quotientSolutionSet d I` is nonempty iff
`solveMultiSortedLinear` returns `some _`. -/
theorem solveMultiSortedLinear_spec {d m : ℕ} {I : MultiSortedCSP}
    {q : LinearQuotientMap} {w : (Fin m → Fin d) → Fin d}
    (hwf : I.WellFormed d) (hq : q.IsWNUQuotient d I w) :
    MultiPrimeCoset.optToSet q.linearModuli (solveMultiSortedLinear I q) =
      q.quotientSolutionSet d I ∧
    (∀ C, solveMultiSortedLinear I q = some C →
      C.WellFormed q.linearModuli ∧
      C.witnessAssignment q.linearModuli ∈ q.quotientSolutionSet d I) ∧
    ((q.quotientSolutionSet d I).Nonempty ↔ (solveMultiSortedLinear I q).isSome = true) := by
  obtain ⟨hinst_wf, hinst_set⟩ := compileMultiSortedLinear_spec hwf hq
  have hopt :
      MultiPrimeCoset.optToSet q.linearModuli (solveMultiSortedLinear I q) =
        q.quotientSolutionSet d I :=
    (MultiPrimeCoset.solveLinear_spec (compileMultiSortedLinear I q) hinst_wf).trans hinst_set
  have hcos : ∀ C, solveMultiSortedLinear I q = some C →
      C.WellFormed q.linearModuli ∧
      C.witnessAssignment q.linearModuli ∈ q.quotientSolutionSet d I := by
    intro C hC
    have hCwf : C.WellFormed q.linearModuli :=
      MultiPrimeCoset.wellFormed_solveLinear (compileMultiSortedLinear I q) hC
    refine ⟨hCwf, ?_⟩
    rw [← hopt, hC, MultiPrimeCoset.optToSet]
    exact MultiPrimeCoset.witnessAssignment_mem hCwf
  refine ⟨hopt, hcos, fun ⟨y, hy⟩ => ?_, fun hsome => ?_⟩
  · rw [← hopt] at hy
    cases hsol : solveMultiSortedLinear I q with
    | none =>
      rw [hsol, MultiPrimeCoset.optToSet] at hy
      exact hy.elim
    | some _ =>
      rfl
  · obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hsome
    exact ⟨C.witnessAssignment q.linearModuli, (hcos C hC).2⟩

/-- Decoupling of `IsGoodPC`, subsingleton, and bijective prime-linear variables under
cycle-consistency: every quotient solution lifts to a global CSP solution while allowing any
single `IsGoodPC` variable to be pinned to any domain value, and global satisfiability is
equivalent to `(solveMultiSortedLinear I q).isSome = true`. -/
theorem pc_linear_decouple_spec {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {q : LinearQuotientMap} {w : (Fin m → Fin d) → Fin d}
    (hwf : I.WellFormed d) (hcc : I.IsCycleConsistent d)
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hq : q.IsWNUQuotient d I w)
    (hclass : ∀ x : Fin I.numVars,
      Subsingleton (I.domSet d x.val) ∨
      Cslib.Logic.Polymorphism.IdemAlg.IsGoodPC (I.domWNUAlg d w hw_idem hq.2.2.1 x) ∨
      ((q.moduli.getD x.val 0).Prime ∧
        Function.Bijective (fun a : I.domSet d x.val => q.eval x.val a.val.val))) :
    (∀ y ∈ q.quotientSolutionSet d I,
      (∀ (x₀ : Fin I.numVars) (a₀ : Fin d), a₀ ∈ I.domSet d x₀.val →
        Cslib.Logic.Polymorphism.IdemAlg.IsGoodPC (I.domWNUAlg d w hw_idem hq.2.2.1 x₀) →
        ∃ σ ∈ I.solutionSet d, q.projectAssignment d I σ = y ∧ σ x₀ = a₀) ∧
      (∃ σ ∈ I.solutionSet d, q.projectAssignment d I σ = y)) ∧
    ((I.solutionSet d).Nonempty ↔ (solveMultiSortedLinear I q).isSome = true) ∧
    (∀ (x₀ : Fin I.numVars) (a₀ : Fin d), a₀ ∈ I.domSet d x₀.val →
      Cslib.Logic.Polymorphism.IdemAlg.IsGoodPC (I.domWNUAlg d w hw_idem hq.2.2.1 x₀) →
      ((I.solutionSet d).Nonempty ↔ ∃ σ ∈ I.solutionSet d, σ x₀ = a₀)) := by
  have hscope : ∀ c ∈ I.constraints, ∀ x ∈ c.scope, x < I.numVars := fun c hc => (hwf.2.2 c hc).1
  have hlift : ∀ y ∈ q.quotientSolutionSet d I,
      (∀ (x₀ : Fin I.numVars) (a₀ : Fin d), a₀ ∈ I.domSet d x₀.val →
        Cslib.Logic.Polymorphism.IdemAlg.IsGoodPC (I.domWNUAlg d w hw_idem hq.2.2.1 x₀) →
        ∃ σ ∈ I.solutionSet d, q.projectAssignment d I σ = y ∧ σ x₀ = a₀) ∧
      (∃ σ ∈ I.solutionSet d, q.projectAssignment d I σ = y) := fun y hy =>
    ⟨fun x₀ a₀ ha₀ hpc₀ =>
      let ⟨σ, hσ, hproj, hpin⟩ :=
        lift_quotientSolution_with_pc_pin hscope hcc hw_idem hq hclass hy
          (some ⟨x₀, ⟨a₀, ha₀, hpc₀⟩⟩)
      ⟨σ, hσ, hproj, hpin x₀ a₀ ha₀ hpc₀ rfl⟩,
    let ⟨σ, hσ, hproj, _⟩ :=
      lift_quotientSolution_with_pc_pin hscope hcc hw_idem hq hclass hy none
    ⟨σ, hσ, hproj⟩⟩
  refine ⟨hlift, ?_, fun x₀ a₀ ha₀ hpc₀ => ?_⟩
  · exact ⟨fun ⟨σ, hσ⟩ =>
        (solveMultiSortedLinear_spec hwf hq).2.2.mp
          ⟨q.projectAssignment d I σ, projectAssignment_mem_quotientSolutionSet hσ⟩,
      fun hsome =>
        let ⟨y, hy⟩ := (solveMultiSortedLinear_spec hwf hq).2.2.mpr hsome
        let ⟨σ, hσ, _⟩ := (hlift y hy).2
        ⟨σ, hσ⟩⟩
  · exact ⟨fun ⟨σ, hσ⟩ =>
        let ⟨σ', hσ', _, hx₀⟩ :=
          (hlift _ (projectAssignment_mem_quotientSolutionSet hσ)).1 x₀ a₀ ha₀ hpc₀
        ⟨σ', hσ', hx₀⟩,
      fun ⟨σ, hσ, _⟩ => ⟨σ, hσ⟩⟩

/-- Uniform multi-tape polynomial-time certificate for `solveMultiSortedLinear`. -/
theorem computableInPolyTime_solveMultiSortedLinear :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : MultiSortedCSP × LinearQuotientMap => solveMultiSortedLinear p.1 p.2)
      (Turing.MultiTapeTM.encProd encMultiSortedCSP encLinearQuotientMap)
      (Turing.MultiTapeTM.encOption encMultiPrimeCoset) := by
  exact MultiPrimeCoset.computableInPolyTime_solveLinear.comp
    computableInPolyTime_compileMultiSortedLinear

attribute [fun_prop] computableInPolyTime_solveMultiSortedLinear

end Cslib.Complexity.FinCSP

end

/-! ### Executable boundary witnesses -/

namespace Cslib.Complexity.FinCSP

open Cslib.FieldOps Turing.MultiTapeTM

/-- Boundary witness: mixed prime-2 / prime-3 solvable `MultiSortedCSP` (`x₀ + x₂ ≡ 1 (mod 2)`
and `x₁ ≡ 2 (mod 3)`) compiles and solves to `some C` with witness satisfying both equations. -/
private example :
    let I : MultiSortedCSP :=
      ⟨3, [[0, 1], [0, 1, 2], [0, 1]],
        [⟨[0, 2], [[0, 1], [1, 0]]⟩, ⟨[1], [[2]]⟩]⟩
    let q : LinearQuotientMap := ⟨[2, 3, 2], [[0, 1], [0, 1, 2], [0, 1]]⟩
    ((solveMultiSortedLinear I q).map fun C =>
      let w := C.witness
      w.length == 3 && (w.getD 0 0 + w.getD 2 0) % 2 == 1 && w.getD 1 0 % 3 == 2) =
      some true := by
  unfold solveMultiSortedLinear compileMultiSortedLinear compileConstraintEquations
    compileConstraintPrimeBlock LinearQuotientMap.linearVars LinearQuotientMap.linearModuli
    MultiSortedCSP.isLocallyNonempty MultiPrimeCoset.solveLinear MultiPrimeCoset.witness
    solvePrimeBlock equationToRow coordsOf affineCosetOfEquations affineCosetUniv
    addEquationsWith addEquation kernelBasisWord kernelStep dot zmodBinOps zmodOps
    BinaryGcd.modInv
  decide

/-- Boundary witness: mixed prime-2 / prime-3 unsatisfiable `MultiSortedCSP` (`x₀ + x₂ ≡ 0` and
`x₀ + x₂ ≡ 1 (mod 2)` alongside `x₁ ∈ ZMod 3`) solves to `none`. -/
private example :
    let I : MultiSortedCSP :=
      ⟨3, [[0, 1], [0, 1, 2], [0, 1]],
        [⟨[0, 2], [[0, 0], [1, 1]]⟩, ⟨[0, 2], [[0, 1], [1, 0]]⟩]⟩
    let q : LinearQuotientMap := ⟨[2, 3, 2], [[0, 1], [0, 1, 2], [0, 1]]⟩
    solveMultiSortedLinear I q = none := by
  unfold solveMultiSortedLinear compileMultiSortedLinear compileConstraintEquations
    compileConstraintPrimeBlock LinearQuotientMap.linearVars LinearQuotientMap.linearModuli
    MultiSortedCSP.isLocallyNonempty MultiPrimeCoset.solveLinear solvePrimeBlock equationToRow
    coordsOf affineCosetOfEquations affineCosetUniv addEquationsWith addEquation kernelBasisWord
    kernelStep dot zmodBinOps zmodOps BinaryGcd.modInv
  decide

/-- Boundary witness: repeated scope variable `scope = [0, 0]` — contradictory off-diagonal
tuples `[[0, 1], [1, 0]]` solve to `none`, while diagonal tuples `[[0, 0], [1, 1]]` solve to
`some _`. -/
private example :
    let q : LinearQuotientMap := ⟨[2], [[0, 1]]⟩
    let Iunsat : MultiSortedCSP := ⟨1, [[0, 1]], [⟨[0, 0], [[0, 1], [1, 0]]⟩]⟩
    let Isat : MultiSortedCSP := ⟨1, [[0, 1]], [⟨[0, 0], [[0, 0], [1, 1]]⟩]⟩
    solveMultiSortedLinear Iunsat q = none ∧ (solveMultiSortedLinear Isat q).isSome = true := by
  unfold solveMultiSortedLinear compileMultiSortedLinear compileConstraintEquations
    compileConstraintPrimeBlock LinearQuotientMap.linearVars LinearQuotientMap.linearModuli
    MultiSortedCSP.isLocallyNonempty MultiPrimeCoset.solveLinear solvePrimeBlock equationToRow
    coordsOf affineCosetOfEquations affineCosetUniv addEquationsWith addEquation kernelBasisWord
    kernelStep dot zmodBinOps zmodOps BinaryGcd.modInv
  decide

/-- Boundary witness: isolated singleton linear variable (`x₀ ∈ {1}` mapped to `2 mod 3`, no
constraints) solves to `some C` with witness `[2]`. -/
private example :
    let I : MultiSortedCSP := ⟨1, [[1]], []⟩
    let q : LinearQuotientMap := ⟨[3], [[0, 2]]⟩
    (solveMultiSortedLinear I q).map MultiPrimeCoset.witness = some [2] := by
  unfold solveMultiSortedLinear compileMultiSortedLinear compileConstraintEquations
    compileConstraintPrimeBlock LinearQuotientMap.linearVars LinearQuotientMap.linearModuli
    MultiSortedCSP.isLocallyNonempty MultiPrimeCoset.solveLinear MultiPrimeCoset.witness
    solvePrimeBlock equationToRow coordsOf affineCosetOfEquations affineCosetUniv
    addEquationsWith addEquation kernelBasisWord kernelStep dot zmodBinOps zmodOps
    BinaryGcd.modInv
  decide

/-- Boundary witness: empty `numVars = 0`, nullary nonempty constraint `⟨[], [[]]⟩`, nullary
empty constraint `⟨[], []⟩`, and malformed `domains.length ≠ numVars` guard. -/
private example :
    let q0 : LinearQuotientMap := ⟨[], []⟩
    let Iempty : MultiSortedCSP := ⟨0, [], []⟩
    let InullSat : MultiSortedCSP := ⟨0, [], [⟨[], [[]]⟩]⟩
    let InullUnsat : MultiSortedCSP := ⟨0, [], [⟨[], []⟩]⟩
    let Imalformed : MultiSortedCSP := ⟨1, [], []⟩
    (solveMultiSortedLinear Iempty q0).map MultiPrimeCoset.witness = some [] ∧
    (solveMultiSortedLinear InullSat q0).map MultiPrimeCoset.witness = some [] ∧
    solveMultiSortedLinear InullUnsat q0 = none ∧
    solveMultiSortedLinear Imalformed ⟨[2], [[0]]⟩ = none := by
  unfold solveMultiSortedLinear compileMultiSortedLinear compileConstraintEquations
    compileConstraintPrimeBlock LinearQuotientMap.linearVars LinearQuotientMap.linearModuli
    MultiSortedCSP.isLocallyNonempty MultiPrimeCoset.solveLinear MultiPrimeCoset.witness
    solvePrimeBlock equationToRow coordsOf affineCosetOfEquations affineCosetUniv
    addEquationsWith addEquation kernelBasisWord kernelStep dot zmodBinOps zmodOps
    BinaryGcd.modInv
  decide

/-- Non-vacuity witness for `pc_linear_decouple_spec`: a cycle-consistent 3-variable
`MultiSortedCSP` with a nontrivial ternary constraint `x₀ = 0 ∧ x₁ + x₂ = 1 (mod 2)` combining
a subsingleton variable `x₀ ∈ {0}` carrying nonzero prime modulus `2` (exercising the absence of a
`q.moduli.getD x.val 0 = 0` requirement on subsingleton variables) with two bijective `ZMod 2`
prime-linear variables `x₁, x₂ ∈ {0, 1}` under ternary addition `w` on `Fin 2`. -/
private example :
    let c : MultiConstraint := ⟨[0, 1, 2], [[0, 0, 1], [0, 1, 0]]⟩
    let I : MultiSortedCSP := ⟨3, [[0], [0, 1], [0, 1]], [c]⟩
    let q : LinearQuotientMap := ⟨[2, 2, 2], [[0], [0, 1], [0, 1]]⟩
    (I.solutionSet 2).Nonempty ↔ (solveMultiSortedLinear I q).isSome = true := by
  intro c I q
  let w : (Fin 3 → Fin 2) → Fin 2 := fun a => a 0 + a 1 + a 2
  have h0 (a : Fin 2) : a ∈ I.domSet 2 0 ↔ a = 0 := by
    fin_cases a <;> simp [I, MultiSortedCSP.domSet]
  have h1 (a : Fin 2) : a ∈ I.domSet 2 1 := by fin_cases a <;> simp [I, MultiSortedCSP.domSet]
  have h2 (a : Fin 2) : a ∈ I.domSet 2 2 := by fin_cases a <;> simp [I, MultiSortedCSP.domSet]
  have hrel (t : Fin 3 → Fin 2) : t ∈ c.relSet 2 ↔ t 0 = 0 ∧ t 1 + t 2 = 1 :=
    (by decide : ∀ a b e : Fin 2,
      [a.val, b.val, e.val] ∈ [[0, 0, 1], [0, 1, 0]] ↔ a = 0 ∧ b + e = 1) (t 0) (t 1) (t 2)
  have hsol (b : Fin 2) : (fun i : Fin 3 => ![0, b, 1 - b] i) ∈ I.solutionSet 2 :=
    ⟨fun | ⟨0, _⟩ => (h0 _).2 rfl | ⟨1, _⟩ => h1 _ | ⟨2, _⟩ => h2 _,
     fun _ hc' => List.mem_singleton.1 hc' ▸
      ⟨fun i => by fin_cases i <;> decide, (hrel _).2 ⟨rfl, by fin_cases b <;> rfl⟩⟩⟩
  have hcc : I.IsCycleConsistent 2 :=
    ⟨⟨fun _ hc' t ht => by
        obtain rfl := List.mem_singleton.1 hc'
        exact ⟨fun i => by
            fin_cases i <;> [exact (h0 _).2 ((hrel t).1 ht).1; exact h1 _; exact h2 _],
          fun i j h => by fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)⟩,
      fun _ hc' i a ha => by
        obtain rfl := List.mem_singleton.1 hc'
        fin_cases i <;> [exact ⟨![0, 0, 1], (hrel _).2 ⟨rfl, rfl⟩, ((h0 a).1 ha).symm⟩;
          exact ⟨![0, a, 1 - a], (hrel _).2 ⟨rfl, by fin_cases a <;> rfl⟩, rfl⟩;
          exact ⟨![0, 1 - a, a], (hrel _).2 ⟨rfl, by fin_cases a <;> rfl⟩, rfl⟩]⟩,
     fun | 0, hx, a, ha, _, hp => ((h0 a).1 ha).symm ▸ mem_pathRel_of_solution (hsol 0) hx hx hp
         | 1, hx, a, _, _, hp => mem_pathRel_of_solution (hsol a) hx hx hp
         | 2, hx, a, _, _, hp => (show (1 - (1 - a) : Fin 2) = a by fin_cases a <;> rfl) ▸
            mem_pathRel_of_solution (hsol (1 - a)) hx hx hp⟩
  have hpoly : I.HasPolymorphism 2 w :=
    ⟨fun | 0, _, a, ha => (h0 _).2 (by
            simp [w, (h0 _).1 (ha 0), (h0 _).1 (ha 1), (h0 _).1 (ha 2)])
         | 1, _, _, _ => h1 _ | 2, _, _, _ => h2 _,
     fun _ hc' ts hts => by
      obtain rfl := List.mem_singleton.1 hc'
      exact (hrel _).2 ⟨by simp [w, fun k => ((hrel _).1 (hts k)).1],
       (by decide : ∀ a₀ b₀ a₁ b₁ a₂ b₂ : Fin 2, a₀ + b₀ = 1 → a₁ + b₁ = 1 → a₂ + b₂ = 1 →
         (a₀ + a₁ + a₂) + (b₀ + b₁ + b₂) = 1) _ _ _ _ _ _
         ((hrel _).1 (hts 0)).2 ((hrel _).1 (hts 1)).2 ((hrel _).1 (hts 2)).2⟩⟩
  have hq : q.IsWNUQuotient 2 I w :=
    ⟨⟨rfl, fun | 0, _ | 1, _ | 2, _ => Or.inr Nat.prime_two⟩, by decide, hpoly,
     fun c' hc' t ht => (hcc.1.1 c' hc' t ht).1,
     fun x hx _ a _ => (by decide : ∀ (j : Fin 3) (u : Fin 3 → Fin 2),
       q.eval j.val (w u).val = ∑ k : Fin 3, q.eval j.val (u k).val) ⟨x, hx⟩ a⟩
  have hbij {k : ℕ} {f : I.domSet 2 k → ZMod 2} (hf : ∀ a, f a = (a.val.val : ZMod 2))
      (hd : ∀ a : Fin 2, a ∈ I.domSet 2 k) : Function.Bijective f :=
    ⟨fun ⟨a, _⟩ ⟨b, _⟩ hab => Subtype.ext (by
        have h' : (a.val : ZMod 2) = (b.val : ZMod 2) := (hf _).symm.trans (hab.trans (hf _))
        fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h' (by decide)),
     fun z => by fin_cases z <;> [exact ⟨⟨0, hd 0⟩, hf _⟩; exact ⟨⟨1, hd 1⟩, hf _⟩]⟩
  exact (pc_linear_decouple_spec
    ⟨rfl, by decide, fun _ h => List.mem_singleton.1 h ▸ ⟨by decide, by decide⟩⟩ hcc (by decide) hq
    fun
    | ⟨0, _⟩ => Or.inl ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => Subtype.ext (((h0 a).1 ha).trans ((h0 b).1 hb).symm)⟩
    | ⟨1, _⟩ => Or.inr (Or.inr ⟨Nat.prime_two, hbij (fun ⟨a, _⟩ => by fin_cases a <;> rfl) h1⟩)
    | ⟨2, _⟩ => Or.inr (Or.inr ⟨Nat.prime_two, hbij (fun ⟨a, _⟩ => by fin_cases a <;> rfl) h2⟩)).2.1

end Cslib.Complexity.FinCSP
