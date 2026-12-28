/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.MultiSortedLinear.Defs

import CslibFrontier.Foundations.Algebra.Group.ShiftAddSubgroup
import CslibFrontier.Foundations.Data.ZMod.PrimeSplitting
import Mathlib.Data.List.GetD

/-!
# Algebraic soundness and completeness of multi-sorted prime-linear compilation

This submodule provides the compilation correctness building blocks used to assemble
`compileMultiSortedLinear_spec` in `MultiSortedLinear.lean`: prime-modulus well-formedness
(`linearModuli_prime`), unified single-constraint compilation soundness and completeness
(`compileConstraintEquations_spec`), and quotient projection of CSP solutions
(`projectAssignment_mem_quotientSolutionSet`).

The single-constraint characterization (`compileConstraintEquations_spec`) applies uniformly to
both unary domain constraints on `x ∈ q.linearVars` and multi-ary constraints `c ∈ I.constraints`:
`Cslib.ForMathlib.AddSubgroup.affineMaltsev_of_closed_sum` derives affine-Maltsev closure
`x - y + z` from `m`-ary sum closure (`2 ≤ m`) without requiring idempotency of `w`,
`Cslib.ForMathlib.ZMod.primeSplit_of_affineMaltsev` splits affine-Maltsev relations across
distinct prime blocks, and `kernelBasisWord_primeEquations_holds_iff` (from
`CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Affine.MultiPrime`) proves that
the kernel-basis equations cut out each single-prime affine block exactly (including repeated scope
variables, singleton domains, and nullary constraints).

## Main results

* `Cslib.Complexity.FinCSP.linearModuli_prime`: every modulus in `q.linearModuli` is prime when
  `q.WellFormed I`.
* `Cslib.Complexity.FinCSP.compileConstraintEquations_spec`: well-formedness and exact
  linear-coordinate characterization of `compileConstraintEquations q c`.
* `Cslib.Complexity.FinCSP.projectAssignment_mem_quotientSolutionSet`: every solution of `I`
  projects into `q.quotientSolutionSet d I`.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012] (background algebraic foundations).
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017] (background survey on algebraic CSPs).
-/

namespace Cslib.Complexity.FinCSP

open Cslib.FieldOps Cslib.Logic

/-! ### Internal compilation DAG lemmas -/

/-- Every equation emitted by `compileConstraintPrimeBlock q c p` is well-formed against
`q.linearModuli` whenever `p` is prime. -/
private theorem compileConstraintPrimeBlock_wellFormed {q : LinearQuotientMap}
    {c : MultiConstraint} {p : ℕ} (hp : p.Prime) :
    ∀ e ∈ compileConstraintPrimeBlock q c p, e.WellFormed (q.linearModuli.getD · 0) := by
  unfold compileConstraintPrimeBlock
  dsimp only
  split_ifs
  · exact fun e he => List.mem_singleton.mp he ▸ ⟨Nat.prime_two, by simp⟩
  · intro e he
    obtain ⟨row, _, rfl⟩ := List.mem_map.mp he
    refine ⟨hp, fun t ht => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    set pos := (List.range c.scope.length).filter fun i =>
      decide (q.moduli.getD (c.scope.getD i 0) 0 = p)
    have hpos_mem : pos.getD j 0 ∈ pos :=
      List.getD_eq_getElem _ _ (List.mem_range.mp hj) ▸ List.getElem_mem (List.mem_range.mp hj)
    have hx_mod : q.moduli.getD (c.scope.getD (pos.getD j 0) 0) 0 = p :=
      of_decide_eq_true (List.mem_filter.mp hpos_mem).2
    exact (q.idxOf_linearVars_spec (hx_mod ▸ hp.ne_zero)).2.1.trans hx_mod

/-- Exactness of `compileConstraintPrimeBlock q c p` on a single prime block `p`: when the
prime-coordinate image `R` of `c.relSet d` is affine-Maltsev-closed and `c.tuples` is nonempty,
an assignment `y : MultiPrimeAssignment q.linearModuli` satisfies all kernel-basis equations of
block `p` iff some `t ∈ c.relSet d` matches `y.extend` via `q.eval` at all `p`-modulus scope
positions of `c`. -/
private theorem compileConstraintPrimeBlock_holds_iff {d : ℕ} {I : MultiSortedCSP}
    {q : LinearQuotientMap} {c : MultiConstraint} {p : ℕ}
    (hc : c.WellFormed d I.numVars) (hne : c.tuples ≠ []) (hp : p.Prime)
    (hM :
      let R : Set (∀ i : {i : Fin c.scope.length // (q.moduli.getD c.scope[i.val] 0).Prime},
          ZMod (q.moduli.getD c.scope[i.val.val] 0)) :=
        (fun t i => q.eval c.scope[i.val.val] (t i.val).val) '' c.relSet d
      ∀ u ∈ R, ∀ v ∈ R, ∀ w ∈ R, u - v + w ∈ R)
    (y : MultiPrimeAssignment q.linearModuli) :
    (∀ e ∈ compileConstraintPrimeBlock q c p, e.Holds (MultiPrimeAssignment.extend y)) ↔
      ∃ t ∈ c.relSet d, ∀ i : Fin c.scope.length, q.moduli.getD c.scope[i.val] 0 = p →
        q.eval c.scope[i.val] (t i).val =
          ((MultiPrimeAssignment.extend y (q.linearVars.idxOf c.scope[i.val])).val :
            ZMod (q.moduli.getD c.scope[i.val] 0)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let ops := zmodBinOps p
  let pos := (List.range c.scope.length).filter fun i =>
    decide (q.moduli.getD (c.scope.getD i 0) 0 = p)
  have hpos_lt (j : Fin pos.length) : pos[j.val] < c.scope.length :=
    List.mem_range.mp (List.mem_filter.mp (List.getElem_mem j.isLt)).1
  let idx (j : Fin pos.length) : Fin c.scope.length := ⟨pos[j.val], hpos_lt j⟩
  have hmod (j : Fin pos.length) : q.moduli.getD c.scope[(idx j).val] 0 = p :=
    List.getD_eq_getElem c.scope 0 (hpos_lt j) ▸
      of_decide_eq_true (List.mem_filter.mp (List.getElem_mem j.isLt)).2
  let evalTuple (t : List ℕ) :=
    pos.map fun i => ops.norm ((q.maps.getD (c.scope.getD i 0) []).getD (t.getD i 0) 0)
  let evalRel (t : Fin c.scope.length → Fin d) (j : Fin pos.length) : ZMod p :=
    hmod j ▸ q.eval c.scope[(idx j).val] (t (idx j)).val
  have heval_ofFn (t : Fin c.scope.length → Fin d) (j : Fin pos.length) :
      ((evalTuple (List.ofFn fun i => (t i).val)).getD j.val ops.zero : ZMod p) = evalRel t j := by
    rw [List.getD_eq_getElem _ _ (by simp [evalTuple, j.isLt])]
    simp only [evalTuple, evalRel, ops, List.getElem_map, zmodBinOps_ringLawful.toRing_norm]
    rw [List.getD_eq_getElem c.scope 0 (hpos_lt j),
      List.getD_eq_getElem (List.ofFn _) 0 (by simpa only [List.length_ofFn] using hpos_lt j),
      List.getElem_ofFn, LinearQuotientMap.eval]
    exact (by rintro _ rfl _; rfl : ∀ {m₁ : ℕ} (h : m₁ = p) (n : ℕ),
      (n : ZMod p) = h ▸ (n : ZMod m₁)) (hmod j) _
  have hrows_iff (v : Fin pos.length → ZMod p) :
      (∃ r ∈ c.tuples.map evalTuple, v = fun j => (r.getD j.val ops.zero : ZMod p)) ↔
      ∃ t ∈ c.relSet d, v = evalRel t :=
    ⟨fun ⟨_, hr, hv⟩ =>
      let ⟨_, ht, hr'⟩ := List.mem_map.1 hr
      let ⟨tf, htf, hof⟩ := MultiConstraint.exists_relSet_of_mem_tuples hc ht
      ⟨tf, htf, hv.trans (hr' ▸ hof ▸ funext (heval_ofFn tf))⟩,
     fun ⟨tf, htf, hv⟩ =>
      ⟨evalTuple _, List.mem_map_of_mem htf, hv.trans (funext fun j => (heval_ofFn tf j).symm)⟩⟩
  have hM_rows :
      let R : Set (Fin pos.length → ZMod p) :=
        {v | ∃ r ∈ c.tuples.map evalTuple, v = fun j => (r.getD j.val ops.zero : ZMod p)}
      ∀ u ∈ R, ∀ v ∈ R, ∀ w ∈ R, u - v + w ∈ R := fun u hu v hv w hw => by
    obtain ⟨t₁, ht₁, rfl⟩ := (hrows_iff u).1 hu
    obtain ⟨t₂, ht₂, rfl⟩ := (hrows_iff v).1 hv
    obtain ⟨t₃, ht₃, rfl⟩ := (hrows_iff w).1 hw
    obtain ⟨t, ht, hteq⟩ := hM _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ _ ⟨t₃, ht₃, rfl⟩
    refine (hrows_iff _).2 ⟨t, ht, funext fun j =>
      (by rintro _ rfl _ _ _ _ h; exact h.symm : ∀ {m₁ : ℕ} (h : m₁ = p) {a b c d : ZMod m₁},
        d = a - b + c → (h ▸ a) - (h ▸ b) + (h ▸ c) = h ▸ d)
        (hmod j) (congrFun hteq ⟨idx j, (hmod j) ▸ hp⟩)⟩
  have hK := kernelBasisWord_primeEquations_holds_iff hp (List.map_eq_nil_iff.not.2 hne)
    (fun j => q.linearVars.idxOf (c.scope.getD (pos.getD j 0) 0))
    (MultiPrimeAssignment.extend y) hM_rows
  have h0 := List.length_pos_of_ne_nil hne
  simp only [compileConstraintPrimeBlock, List.isEmpty_eq_false_iff.mpr hne,
    Bool.false_eq_true, ↓reduceIte, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  dsimp only at hK
  rw [List.getD_eq_getElem _ _ (by simpa using h0), List.getElem_map,
    ← List.getD_eq_getElem _ _ h0, List.map_map] at hK
  have hcast_eq : ∀ {m₁ : ℕ} (h : m₁ = p) (a : ZMod m₁) (n : ℕ),
      (n : ZMod p) = h ▸ a ↔ a = (n : ZMod m₁) := by rintro _ rfl _ _; exact eq_comm
  refine (hK.trans (hrows_iff _)).trans (exists_congr fun t => and_congr_right fun _ =>
    ⟨fun h i hi => ?_, fun h => funext fun j => ?_⟩)
  · obtain ⟨j, hj, hposj⟩ := List.mem_iff_getElem.1 (show i.val ∈ pos from List.mem_filter.2
      ⟨List.mem_range.2 i.isLt, decide_eq_true (List.getD_eq_getElem c.scope 0 i.isLt ▸ hi)⟩)
    have hhj := (hcast_eq (hmod ⟨j, hj⟩) _ _).1 (by simpa only [evalRel] using congrFun h ⟨j, hj⟩)
    rw [List.getD_eq_getElem pos 0 hj, List.getD_eq_getElem c.scope 0 (hpos_lt ⟨j, hj⟩)] at hhj
    exact (Fin.ext hposj : idx ⟨j, hj⟩ = i) ▸ hhj
  · rw [List.getD_eq_getElem pos 0 j.isLt, List.getD_eq_getElem c.scope 0 (hpos_lt j)]
    exact (hcast_eq (hmod j) _ _).2 (h (idx j) (hmod j))

/-! ### Cross-module public API -/

public section

/-- Every modulus in `q.linearModuli` is prime when `q` is well-formed for `I`. -/
theorem linearModuli_prime {I : MultiSortedCSP} {q : LinearQuotientMap}
    (hq : q.WellFormed I) :
    ∀ p ∈ q.linearModuli, p.Prime := by
  intro p hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
  have ⟨hxlt, hxne⟩ := (q.linearVars_spec.2.1 x).1 hx
  exact (hq.2 x (hq.1 ▸ hxlt)).resolve_left hxne

/-- Unified single-constraint compilation correctness (covering both unary domain constraints on
`x ∈ q.linearVars` and multi-ary constraints `c ∈ I.constraints`): `compileConstraintEquations q c`
emits well-formed `PrimeEquation`s cutting out the exact linear-coordinate projection of
`c.relSet d` (via `Cslib.ForMathlib.AddSubgroup.affineMaltsev_of_closed_sum` and
`Cslib.ForMathlib.ZMod.primeSplit_of_affineMaltsev`). -/
theorem compileConstraintEquations_spec {d m : ℕ} {I : MultiSortedCSP}
    {q : LinearQuotientMap} {w : (Fin m → Fin d) → Fin d} {c : MultiConstraint}
    (hc : c.WellFormed d I.numVars)
    (hq : q.WellFormed I) (hm : 2 ≤ m)
    (hdom : ∀ t ∈ c.relSet d, ∀ i : Fin c.scope.length, t i ∈ I.domSet d c.scope[i.val])
    (hpoly : IsPolymorphism w (c.relSet d))
    (hhom : ∀ x < I.numVars, (q.moduli.getD x 0).Prime →
      ∀ a : Fin m → Fin d, (∀ k : Fin m, a k ∈ I.domSet d x) →
        q.eval x (w a).val = ∑ k : Fin m, q.eval x (a k).val) :
    (∀ e ∈ compileConstraintEquations q c, e.WellFormed (q.linearModuli.getD · 0)) ∧
    ∀ y : MultiPrimeAssignment q.linearModuli,
      (∀ e ∈ compileConstraintEquations q c, e.Holds (MultiPrimeAssignment.extend y)) ↔
        ∃ t ∈ c.relSet d, ∀ i : Fin c.scope.length, ∀ k : Fin q.linearModuli.length,
          q.linearVars.getD k.val 0 = c.scope[i.val] →
            ((q.eval c.scope[i.val] (t i).val).val : ZMod q.linearModuli[k]) = y k := by
  by_cases hne : c.tuples = []
  · simp only [compileConstraintEquations, hne, List.isEmpty_nil, ↓reduceIte,
      List.mem_singleton, forall_eq, MultiConstraint.relSet, Set.mem_ofPred_eq,
      List.not_mem_nil, false_and, exists_false, iff_false]
    exact ⟨⟨Nat.prime_two, fun _ ht => (List.not_mem_nil ht).elim⟩, fun _ h =>
      (by decide : (0 : ZMod 2) ≠ 1) (by simpa only [PrimeEquation.Holds, List.map_nil,
        List.sum_nil, Nat.cast_one] using h)⟩
  let primes := ((c.scope.map fun x => q.moduli.getD x 0).filter fun p => decide (p ≠ 0)).dedup
  let κ := {i : Fin c.scope.length // (q.moduli.getD c.scope[i.val] 0).Prime}
  let mod (i : κ) : ℕ := q.moduli.getD c.scope[i.val.val] 0
  have (i : κ) : Fact (mod i).Prime := ⟨i.property⟩
  have hrange (p : ℕ) : p ∈ Set.range mod ↔ p ∈ primes := by
    simp only [primes, List.mem_dedup, List.mem_filter, List.mem_map, decide_eq_true_eq]
    refine ⟨fun ⟨⟨i, hi⟩, hp⟩ => ⟨⟨c.scope[i.val], List.getElem_mem i.isLt, hp⟩, hp ▸ hi.ne_zero⟩,
      fun ⟨⟨_, hx, hp⟩, hne0⟩ => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    exact ⟨⟨⟨i, hi⟩, (hq.2 _ (hc.1 _ (List.getElem_mem hi))).resolve_left (hp.symm ▸ hne0)⟩, hp⟩
  have hprime {p : ℕ} (hp : p ∈ primes) : p.Prime :=
    ((hrange p).2 hp).elim fun i hi => hi ▸ i.property
  let proj (t : Fin _ → Fin d) (i : κ) : ZMod (mod i) := q.eval c.scope[i.val.val] (t i.val).val
  let R : Set (∀ i : κ, ZMod (mod i)) := proj '' c.relSet d
  have hRne : R.Nonempty :=
    let ⟨_, ht₀⟩ := List.exists_mem_of_ne_nil _ hne
    let ⟨tf, htf, _⟩ := MultiConstraint.exists_relSet_of_mem_tuples hc ht₀
    ⟨proj tf, tf, htf, rfl⟩
  have hM : ∀ u ∈ R, ∀ v ∈ R, ∀ w ∈ R, u - v + w ∈ R :=
    Cslib.ForMathlib.AddSubgroup.affineMaltsev_of_closed_sum hm fun a ha => by
      choose ts hts hproj using ha
      refine ⟨fun i => w (fun r => ts r i), hpoly ts hts, funext fun i => ?_⟩
      rw [Finset.sum_apply]
      exact (hhom _ (hc.1 _ (List.getElem_mem i.val.isLt)) i.property _
        fun r => hdom _ (hts r) i.val).trans (Finset.sum_congr rfl fun r _ => congrFun (hproj r) i)
  simp only [compileConstraintEquations, List.isEmpty_eq_false_iff.mpr hne,
    Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, forall_exists_index, and_imp]
  refine ⟨fun e p hp hep => compileConstraintPrimeBlock_wellFormed (hprime hp) e hep, fun y => ?_⟩
  let z (i : κ) : ZMod (mod i) :=
    ((MultiPrimeAssignment.extend y (q.linearVars.idxOf c.scope[i.val.val])).val : ZMod (mod i))
  have hsplit := Cslib.ForMathlib.ZMod.primeSplit_of_affineMaltsev
    mod (Set.finite_range mod) hM hRne z
  refine ⟨fun h => ?_, fun ⟨t, ht, h⟩ e p hp hep =>
    (compileConstraintPrimeBlock_holds_iff hc hne (hprime hp) hM y).2
      ⟨t, ht, fun i hi => (q.forall_linearCoord_eq_iff y (hi ▸ (hprime hp).ne_zero)).1 (h i)⟩
      e hep⟩
  obtain ⟨t, ht, htz⟩ := hsplit.2 fun p hp => by
    obtain ⟨t, ht, hteq⟩ :=
      (compileConstraintPrimeBlock_holds_iff hc hne (hprime ((hrange p).1 hp)) hM y).1
        fun e he => h e p ((hrange p).1 hp) he
    exact ⟨proj t, ⟨t, ht, rfl⟩, fun i hi => hteq i.val hi⟩
  refine ⟨t, ht, fun i k hk => ?_⟩
  have hne0 := ((q.linearVars_spec.2.1 _).1 (hk ▸ q.getD_linearVars_mem k)).2
  exact (q.forall_linearCoord_eq_iff y hne0).2
    (congrFun htz ⟨i, (hq.2 _ (hc.1 _ (List.getElem_mem i.isLt))).resolve_left hne0⟩) k hk

/-- Every satisfying assignment `σ ∈ I.solutionSet d` projects under `q.projectAssignment d I` into
`q.quotientSolutionSet d I` (requiring no well-formedness or WNU hypotheses). -/
theorem projectAssignment_mem_quotientSolutionSet {d : ℕ} {I : MultiSortedCSP}
    {q : LinearQuotientMap} {σ : Fin I.numVars → Fin d}
    (hσ : σ ∈ I.solutionSet d) :
    q.projectAssignment d I σ ∈ q.quotientSolutionSet d I :=
  ⟨fun x => ⟨σ x, hσ.1 x, q.projectAssignment_eq_eval σ x⟩,
    fun c hc => let ⟨hscope, ht⟩ := hσ.2 c hc
      ⟨fun i => σ ⟨c.scope[i.val], hscope i⟩, ht,
        fun i => q.projectAssignment_eq_eval σ ⟨c.scope[i.val], hscope i⟩⟩⟩

end

end Cslib.Complexity.FinCSP
