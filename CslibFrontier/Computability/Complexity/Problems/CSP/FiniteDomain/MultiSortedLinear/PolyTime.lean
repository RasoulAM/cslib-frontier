/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.MultiSortedLinear.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Tactic.PolyTime

/-!
# Multi-tape polynomial-time certificate for multi-sorted prime-linear compilation

This submodule certifies that `compileMultiSortedLinear` runs in uniform multi-tape polynomial time
under `encProd encMultiSortedCSP encLinearQuotientMap → encMultiPrimeInstance`, composing
`FieldOps.IsPolyTime.kernelBasisWord` and `FieldOps.IsPolyTime.dot` on `zmodBinOps_isPolyTime`.

## Main results

* `Cslib.Complexity.FinCSP.computableInPolyTime_compileMultiSortedLinear`: uniform multi-tape
  polynomial-time certificate for `compileMultiSortedLinear`.

## References

* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017] (background survey on algebraic CSPs).
-/

namespace Cslib.Complexity.FinCSP

open Cslib.FieldOps Turing.MultiTapeTM

/-! ### Internal polynomial-time decomposition lemmas -/

/-- `LinearQuotientMap.linearVars` is computable in polynomial time. -/
private theorem isPolyTime_linearVars :
    ComputableInPolyTime LinearQuotientMap.linearVars
      encLinearQuotientMap (encList encUnary) := by
  polytime [LinearQuotientMap.linearVars]

/-- `LinearQuotientMap.linearModuli` is computable in polynomial time. -/
private theorem isPolyTime_linearModuli :
    ComputableInPolyTime LinearQuotientMap.linearModuli
      encLinearQuotientMap (encList encNat) := by
  have hvars := isPolyTime_linearVars
  polytime [LinearQuotientMap.linearModuli]

/-- `compileConstraintPrimeBlock` is computable in polynomial time via
`FieldOps.IsPolyTime.kernelBasisWord` and `FieldOps.IsPolyTime.dot` on `zmodBinOps_isPolyTime`. -/
private theorem isPolyTime_compileConstraintPrimeBlock :
    ComputableInPolyTime
      (fun p : (LinearQuotientMap × MultiConstraint) × ℕ =>
        compileConstraintPrimeBlock p.1.1 p.1.2 p.2)
      (encProd (encProd encLinearQuotientMap encMultiConstraint) encNat)
      (encList encPrimeEquation) := by
  open ComputableInPolyTime in
  let P := (LinearQuotientMap × MultiConstraint) × ℕ
  let encIn := encProd (encProd encLinearQuotientMap encMultiConstraint) encNat
  let pos (p : P) : List ℕ :=
    (List.range p.1.2.scope.length).filter fun i =>
      decide (p.1.1.moduli.getD (p.1.2.scope.getD i 0) 0 = p.2)
  have hpos : ComputableInPolyTime pos encIn (encList encUnary) := by polytime [pos]
  let evalTuple (p : P) (t : List ℕ) : List ℕ :=
    (pos p).map fun i =>
      (zmodBinOps p.2).norm ((p.1.1.maps.getD (p.1.2.scope.getD i 0) []).getD (t.getD i 0) 0)
  have heval : ComputableInPolyTime (fun pt : P × List ℕ => evalTuple pt.1 pt.2)
      (encProd encIn (encList encUnary)) (encList encNat) :=
    mapWithInput (hpos.comp (fst _ _)) (zmodBinOps_isPolyTime.norm (by polytime) (by polytime))
  let u₀ (p : P) : List ℕ := evalTuple p (p.1.2.tuples.getD 0 [])
  have hu₀ : ComputableInPolyTime u₀ encIn (encList encNat) :=
    heval.comp (id'.prod (listGetDWithInput (by polytime) (const 0) []))
  have hshifted : ComputableInPolyTime
      (fun p : P => p.1.2.tuples.map fun t => (List.range (pos p).length).map fun j =>
        (zmodBinOps p.2).sub
          ((evalTuple p t).getD j (zmodBinOps p.2).zero) ((u₀ p).getD j (zmodBinOps p.2).zero))
      encIn (encWordMatrix encNat) := by
    refine mapWithInput (by polytime) (listTabulate (hpos.length_list'.comp (fst _ _)) ?_)
    have hz : ComputableInPolyTime (fun r : (P × List ℕ) × ℕ => (zmodBinOps r.1.1.2).zero)
        (encProd (encProd encIn (encList encUnary)) encUnary) encNat :=
      zmodBinOps_isPolyTime.zero (by polytime)
    exact zmodBinOps_isPolyTime.sub (by polytime)
      (listGetD_dyn (heval.comp (fst _ _)) (snd _ _) hz)
      (listGetD_dyn (hu₀.comp ((fst _ _).comp (fst _ _))) (snd _ _) hz)
  have hbasis := zmodBinOps_isPolyTime.kernelBasisWord (snd _ _) hpos.length_list' hshifted
  have hterms : ComputableInPolyTime
      (fun pr : P × List ℕ => (List.range (pos pr.1).length).map fun j =>
        ⟨pr.1.1.1.linearVars.idxOf (pr.1.1.2.scope.getD ((pos pr.1).getD j 0) 0),
          pr.2.getD j (zmodBinOps pr.1.2).zero⟩)
      (encProd encIn (encList encNat)) (encList encPrimeTerm) := by
    refine listTabulate (hpos.length_list'.comp (fst _ _)) ?_
    have hz : ComputableInPolyTime (fun r : (P × List ℕ) × ℕ => (zmodBinOps r.1.1.2).zero)
        (encProd (encProd encIn (encList encNat)) encUnary) encNat :=
      zmodBinOps_isPolyTime.zero (by polytime)
    exact encPrimeTerm_mk_polyTime
      (idxOfWithInput (isPolyTime_linearVars.comp (by polytime))
        (listGetDWithInput (by polytime)
          (listGetDWithInput (hpos.comp ((fst _ _).comp (fst _ _))) (snd _ _) 0) 0))
      (listGetD_dyn ((snd _ _).comp (fst _ _)) (snd _ _) hz)
  unfold compileConstraintPrimeBlock
  dsimp only
  exact (by polytime : ComputableInPolyTime (fun p : P => p.1.2.tuples.isEmpty)
    encIn encBool).ite (const ([⟨2, [], 1⟩] : List (PrimeEquation ℕ)))
    (mapWithInput hbasis (encPrimeEquation_mk_polyTime (by polytime) hterms
      (zmodBinOps_isPolyTime.dot (by polytime) (snd _ _) (hu₀.comp (fst _ _)))))

/-- `compileConstraintEquations` is computable in polynomial time. -/
private theorem isPolyTime_compileConstraintEquations :
    ComputableInPolyTime
      (fun p : LinearQuotientMap × MultiConstraint => compileConstraintEquations p.1 p.2)
      (encProd encLinearQuotientMap encMultiConstraint)
      (encList encPrimeEquation) := by
  have hblock := isPolyTime_compileConstraintPrimeBlock
  polytime [compileConstraintEquations]

/-! ### Cross-module public API -/

public section

/-- Uniform multi-tape polynomial-time certificate for `compileMultiSortedLinear`. -/
theorem computableInPolyTime_compileMultiSortedLinear :
    ComputableInPolyTime
      (fun p : MultiSortedCSP × LinearQuotientMap => compileMultiSortedLinear p.1 p.2)
      (encProd encMultiSortedCSP encLinearQuotientMap)
      encMultiPrimeInstance := by
  have hvars := isPolyTime_linearVars
  have hmods := isPolyTime_linearModuli
  have heqs := isPolyTime_compileConstraintEquations
  polytime [compileMultiSortedLinear]

attribute [fun_prop] computableInPolyTime_compileMultiSortedLinear

end

end Cslib.Complexity.FinCSP
