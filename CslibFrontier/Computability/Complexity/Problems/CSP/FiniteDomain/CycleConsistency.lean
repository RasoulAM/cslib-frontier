/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.CSP.ExactArity
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.MultiSorted
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.CycleConsistency.PowersetReach
import CslibFrontier.Computability.PolyTime.CSP.DistinctVars
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD

/-!
# Cycle-consistency closure, linkedness congruence, and native `P` semilattice CSP tractability

This module implements deterministic native polynomial-time cycle-consistency closure
(`MultiSortedCSP.cycleConsistentClosure d`) for fixed finite domain size `d : ℕ`, proves that
closure preserves well-formedness, solution sets, and polymorphisms of arbitrary arity `J`,
proves that closed-path linkedness (`MultiSortedCSP.linkedRel`) on a cycle-consistent instance is
a polymorphism-preserving equivalence relation (congruence), and applies the closure directly to
obtain native `P (encCSP encRel encNat)` tractability for every fixed finite-domain constraint
language admitting a semilattice polymorphism (`exactCSPSAT_mem_P_of_semilattice`).

The architecture has three layers:
1. `FiniteDomain.MultiSorted`: multi-sorted CSP structures, unary-indexed `enc_structure`
   encodings, path relations, 1-consistency, cycle-consistency, and linkedness.
2. `FiniteDomain.CycleConsistency.PowersetReach`: exact `n × 2 ^ d` powerset-propagation
   reachability deciding closed-path diagonal membership in native `ComputableInPolyTime`.
3. `FiniteDomain.CycleConsistency` (this module): `n * d + 1`-round fixpoint closure alternating
   scope/domain tuple filtering with 1-consistency and powerset cycle-consistency domain pruning,
   linkedness congruence via finite-product path synchronization, and guarded compilation of
   fixed-template semilattice `ExactCSPSAT` into cycle-consistency closure plus local nonemptiness.

## Scope and limitations

Covers multi-sorted CSP representation, 1-consistency, cycle-consistency, linkedness congruence,
native `ComputableInPolyTime` cycle-consistency closure, and native `P` tractability of
finite-domain semilattice CSPs (including empty `D`, singleton `D`, empty `Rel`, empty relations,
nullary relations, duplicate scope variables, and malformed arities). Does not cover Zhuk's
four-type structure theorem, bridges or reduction soundness, or the full WNU CSP dichotomy solver.

## Main definitions

* `Cslib.Complexity.FinCSP.filterConstraint`, `Cslib.Complexity.FinCSP.arcConsistentAt`,
  `Cslib.Complexity.FinCSP.closureRound`: single-round tuple filtering and domain pruning steps.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.cycleConsistentClosure`: deterministic `n * d + 1`-round
  cycle-consistency closure preserving `numVars` definitionally.

## Main results

* `Cslib.Complexity.FinCSP.MultiSortedCSP.cycleConsistentClosure_spec`: well-formedness,
  cycle-consistency, and exact solution-set preservation of `cycleConsistentClosure d`.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.cycleConsistentClosure_preserves_polymorphism`:
  preservation of every polymorphism `f : (J → Fin d) → Fin d` of arbitrary arity `J`.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.linkedRel_isEquivalence_and_polymorphism`: closed-path
  linkedness on a cycle-consistent instance is an equivalence relation and a congruence for every
  polymorphism.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.computableInPolyTime_cycleConsistentClosure`: native
  multi-tape polynomial-time computability of `cycleConsistentClosure d` under `encMultiSortedCSP`.
* `Cslib.Complexity.FinCSP.exactCSPSAT_mem_P_of_semilattice`: native `P (encCSP encRel encNat)`
  membership for every fixed finite-domain constraint language with a semilattice polymorphism.

## References

* [L. Barto, A. Krokhin, R. Willard, *Polymorphisms, and How to Use Them*]
  [BartoKrokhinWillard2017] (background survey on algebraic CSPs and semilattice / width-1
  tractability).
* [M. Bodirsky, *Graph Homomorphisms and Universal Algebra*][Bodirsky2026] (background reference on
  polymorphisms and finite-domain CSP tractability).
* [H. Chen, *A Rendezvous of Logic, Complexity, and Algebra*][Chen2006CSP] (background reference on
  polymorphisms and finite-domain CSPs).
-/

public section

namespace Cslib.Complexity.FinCSP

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

/-- Check 1-consistency support for assigning value `a` to variable `x` in `I`: every constraint
occurrence of `x` at scope position `i` admits some tuple `t ∈ c.tuples` with `t[i] = a`. -/
@[expose] def arcConsistentAt (d : ℕ) (I : MultiSortedCSP) (x a : ℕ) : Bool :=
  I.constraints.all fun c =>
    (List.range c.scope.length).all fun i =>
      !decide (c.scope.getD i 0 = x) ||
      c.tuples.any fun t => decide (t.getD i d = a)

/-- One round of cycle-consistency closure: filter constraint tuples against current domains and
repeated scope variables, then prune each domain list to values passing both 1-consistency support
and powerset-propagation cycle-consistency on the filtered instance. -/
@[expose] def closureRound (d : ℕ) (I : MultiSortedCSP) : MultiSortedCSP :=
  let cs₁ := I.constraints.map (filterConstraint d I.domains)
  let I₁ : MultiSortedCSP := ⟨I.numVars, I.domains, cs₁⟩
  let doms₂ := I.domains.zipIdx.map fun (dom, x) =>
    dom.filter fun a => arcConsistentAt d I₁ x a && cycleConsistentAt d I₁ x a
  ⟨I.numVars, doms₂, cs₁⟩

/-- Deterministic cycle-consistency closure of `I` for fixed domain size `d : ℕ`, running
`I.numVars * d + 1` fixpoint rounds of `closureRound d` while keeping `numVars` definitionally
unchanged. -/
@[expose] def MultiSortedCSP.cycleConsistentClosure (d : ℕ) (I : MultiSortedCSP) :
    MultiSortedCSP :=
  let res := (closureRound d)^[I.numVars * d + 1] I
  { numVars := I.numVars, domains := res.domains, constraints := res.constraints }

end Cslib.Complexity.FinCSP

end

namespace Cslib.Complexity.FinCSP

open Cslib.Logic Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-! ### Internal proof-decomposition lemmas for closure correctness and polymorphism preservation -/

theorem filterConstraint_spec {d : ℕ} {I : MultiSortedCSP} (hwf : I.WellFormed d)
    {c : MultiConstraint} (hc : c ∈ I.constraints) :
    (filterConstraint d I.domains c).WellFormed d I.numVars ∧
      ∀ t : Fin c.scope.length → Fin d,
        t ∈ (filterConstraint d I.domains c).relSet d ↔
          t ∈ c.relSet d ∧
          (∀ i : Fin c.scope.length, t i ∈ I.domSet d c.scope[i.val]) ∧
          (∀ i j : Fin c.scope.length, c.scope[i.val] = c.scope[j.val] → t i = t j) := by
  have hcwf := hwf.2.2 c hc
  refine ⟨⟨hcwf.1, fun t ht => hcwf.2 t (List.mem_of_mem_filter ht)⟩, fun t => ?_⟩
  have hlt (i : ℕ) (hi : i < c.scope.length) :
      (List.ofFn fun k => (t k).val).getD i d = (t ⟨i, hi⟩).val := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, dite_true, Option.getD_some]
  have hsc (i : ℕ) (hi : i < c.scope.length) : c.scope.getD i 0 = c.scope[i] :=
    List.getD_eq_getElem _ _ hi
  simp only [filterConstraint, MultiConstraint.relSet, MultiSortedCSP.domSet, Set.mem_ofPred_eq,
    List.mem_filter, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true,
    beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · constructor
    · intro h i
      obtain ⟨_, a, ha, heq⟩ := h i.val i.isLt
      rw [hlt i.val i.isLt] at heq
      rw [hsc i.val i.isLt] at ha
      exact heq ▸ ha
    · intro h i hi
      refine ⟨?_, (t ⟨i, hi⟩).val, ?_, (hlt i hi).symm⟩
      · rw [hlt i hi]
        exact (t ⟨i, hi⟩).isLt
      · rw [hsc i hi]
        exact h ⟨i, hi⟩
  · constructor
    · intro h i j hij
      apply Fin.ext
      rcases h i.val i.isLt j.val j.isLt with hne | heq
      · rw [hsc i.val i.isLt, hsc j.val j.isLt] at hne
        exact (hne hij).elim
      · rw [hlt i.val i.isLt, hlt j.val j.isLt] at heq
        exact heq
    · intro h i hi j hj
      by_cases hij : c.scope[i] = c.scope[j]
      · right
        rw [hlt i hi, hlt j hj]
        exact congrArg Fin.val (h ⟨i, hi⟩ ⟨j, hj⟩ hij)
      · left
        rw [hsc i hi, hsc j hj]
        exact hij

theorem arcConsistentAt_eq_true_iff {d : ℕ} {I : MultiSortedCSP}
    (hcwf : ∀ c ∈ I.constraints, c.WellFormed d I.numVars) (x : ℕ) (a : Fin d) :
    arcConsistentAt d I x a.val = true ↔
      ∀ c ∈ I.constraints, ∀ i : Fin c.scope.length, c.scope[i.val] = x →
        ∃ t ∈ c.relSet d, t i = a := by
  unfold arcConsistentAt
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, List.any_eq_true, decide_eq_true_eq]
  constructor
  · intro h c hc i hi
    have hstep := h c hc i.val i.isLt
    rw [List.getD_eq_getElem _ _ i.isLt] at hstep
    obtain ⟨t, ht, hti⟩ := hstep.resolve_left (not_not.mpr hi)
    obtain ⟨tf, htf, rfl⟩ := MultiConstraint.exists_relSet_of_mem_tuples (hcwf c hc) ht
    refine ⟨tf, htf, Fin.ext ?_⟩
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, dite_true,
      Option.getD_some] using hti
  · intro h c hc i hi
    by_cases hxi : c.scope.getD i 0 = x
    · right
      rw [List.getD_eq_getElem _ _ hi] at hxi
      obtain ⟨t, ht, hti⟩ := h c hc ⟨i, hi⟩ hxi
      refine ⟨List.ofFn (fun j => (t j).val), ht, ?_⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte,
        Option.getD_some]
      exact congrArg Fin.val hti
    · exact Or.inl hxi

theorem mem_domSet_closureRound_iff {d : ℕ} {I : MultiSortedCSP} {x : ℕ}
    (hx : x < I.domains.length) {a : Fin d} :
    a ∈ (closureRound d I).domSet d x ↔
      a ∈ I.domSet d x ∧
      arcConsistentAt d ⟨I.numVars, I.domains, I.constraints.map (filterConstraint d I.domains)⟩
        x a.val = true ∧
      cycleConsistentAt d ⟨I.numVars, I.domains, I.constraints.map (filterConstraint d I.domains)⟩
        x a.val = true := by
  simp only [closureRound, MultiSortedCSP.domSet, Set.mem_ofPred_eq,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx,
    List.getElem?_eq_getElem hx, Option.map_some, Option.getD_some, zero_add,
    List.mem_filter, Bool.and_eq_true]

theorem closureRound_wellFormed {d : ℕ} {I : MultiSortedCSP} (hwf : I.WellFormed d) :
    (closureRound d I).WellFormed d := by
  refine ⟨by simp only [closureRound, List.length_map, List.length_zipIdx, hwf.1], ?_, ?_⟩
  · intro dom hdom v hv
    obtain ⟨⟨dom', x⟩, hdx, rfl⟩ := List.mem_map.mp hdom
    have hdom' : dom' ∈ I.domains := by
      obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hdx
      rw [List.getElem_zipIdx] at hEq
      have hi' : i < I.domains.length := by simpa only [List.length_zipIdx] using hi
      exact (Prod.mk.inj hEq).1 ▸ List.getElem_mem hi'
    exact hwf.2.1 dom' hdom' v (List.mem_of_mem_filter hv)
  · intro c' hc'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    exact (filterConstraint_spec hwf hc).1

theorem closureRound_domSet_subset (d : ℕ) (I : MultiSortedCSP) (x : ℕ) :
    (closureRound d I).domSet d x ⊆ I.domSet d x := by
  intro a ha
  by_cases hx : x < I.domains.length
  · exact ((mem_domSet_closureRound_iff hx).mp ha).1
  · have hx' : I.domains.length ≤ x := Nat.le_of_not_lt hx
    simp only [closureRound, MultiSortedCSP.domSet, Set.mem_ofPred_eq,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx,
      List.getElem?_eq_none hx', Option.map_none, Option.getD_none, List.not_mem_nil] at ha

theorem closureRound_solutionSet_eq {d : ℕ} {I : MultiSortedCSP} (hwf : I.WellFormed d) :
    (closureRound d I).solutionSet d = I.solutionSet d := by
  ext σ
  constructor
  · rintro ⟨hdom, hcs⟩
    refine ⟨fun x => closureRound_domSet_subset d I x.val (hdom x), fun c hc => ?_⟩
    obtain ⟨hscope, hrel⟩ := hcs (filterConstraint d I.domains c) (List.mem_map_of_mem hc)
    exact ⟨hscope, ((filterConstraint_spec hwf hc).2 _).mp hrel |>.1⟩
  · intro hσ
    let I₁ : MultiSortedCSP :=
      ⟨I.numVars, I.domains, I.constraints.map (filterConstraint d I.domains)⟩
    have hcwf₁ : ∀ c' ∈ I₁.constraints, c'.WellFormed d I₁.numVars := by
      intro c' hc'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      exact (filterConstraint_spec hwf hc).1
    have hσ₁ : σ ∈ I₁.solutionSet d := by
      refine ⟨hσ.1, fun c' hc' => ?_⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      obtain ⟨hscope, hrel⟩ := hσ.2 c hc
      exact ⟨hscope, ((filterConstraint_spec hwf hc).2 _).mpr ⟨hrel,
        fun i => hσ.1 ⟨c.scope[i.val], hscope i⟩, fun _ _ hij => congrArg σ (Fin.ext hij)⟩⟩
    refine ⟨fun x => (mem_domSet_closureRound_iff (hwf.1.symm ▸ x.isLt)).mpr
      ⟨hσ.1 x, ?_, ?_⟩, hσ₁.2⟩
    · exact (arcConsistentAt_eq_true_iff hcwf₁ x.val (σ x)).mpr fun c' hc' i hi => by
        obtain ⟨hscope, hrel⟩ := hσ₁.2 c' hc'
        exact ⟨fun j => σ ⟨c'.scope[j.val], hscope j⟩, hrel, congrArg σ (Fin.ext hi)⟩
    · exact (cycleConsistentAt_eq_true_iff d I₁ hcwf₁ x.val (σ x)).mpr fun p hp =>
        mem_pathRel_of_solution hσ₁ x.isLt x.isLt hp

theorem closureRound_isCycleConsistent_of_domSet_eq {d : ℕ} {I : MultiSortedCSP}
    (hwf : I.WellFormed d) (heq : ∀ x < I.numVars, (closureRound d I).domSet d x = I.domSet d x) :
    (closureRound d I).IsCycleConsistent d := by
  let cs₁ := I.constraints.map (filterConstraint d I.domains)
  let I₁ : MultiSortedCSP := ⟨I.numVars, I.domains, cs₁⟩
  have hcwf₁ : ∀ c' ∈ I₁.constraints, c'.WellFormed d I₁.numVars := by
    intro c' hc'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    exact (filterConstraint_spec hwf hc).1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro c' hc' t ht
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨_, hdom, hagree⟩ := ((filterConstraint_spec hwf hc).2 t).mp ht
    refine ⟨fun i => ?_, hagree⟩
    have hi : c.scope[i.val] < I.numVars := (hwf.2.2 c hc).1 _ (List.getElem_mem i.isLt)
    exact (heq _ hi).symm ▸ hdom i
  · intro c' hc' i a ha
    have hi : c'.scope[i.val] < I.numVars := (hcwf₁ c' hc').1 _ (List.getElem_mem i.isLt)
    have harc := ((mem_domSet_closureRound_iff (hwf.1.symm ▸ hi)).mp ha).2.1
    exact (arcConsistentAt_eq_true_iff hcwf₁ _ a).mp harc c' hc' i rfl
  · intro x hx a ha p hp
    have hpath : ∀ {u v : ℕ} {q : List PathStep},
        (closureRound d I).IsPath u v q → I₁.IsPath u v q := by
      intro u v q hq
      induction q generalizing u with
      | nil => exact hq
      | cons s qs ih =>
        obtain ⟨z, hs, hqs⟩ := hq
        exact ⟨z, hs, ih hqs⟩
    have hcyc := ((mem_domSet_closureRound_iff (hwf.1.symm ▸ hx)).mp ha).2.2
    exact (cycleConsistentAt_eq_true_iff d I₁ hcwf₁ x a).mp hcyc p (hpath hp)

theorem closureRound_eq_self_of_isCycleConsistent {d : ℕ} {I : MultiSortedCSP}
    (hwf : I.WellFormed d) (hcc : I.IsCycleConsistent d) :
    closureRound d I = I := by
  have hcs : I.constraints.map (filterConstraint d I.domains) = I.constraints := by
    refine (List.map_congr_left fun c hc => ?_).trans (List.map_id _)
    obtain ⟨_, hmem⟩ := filterConstraint_spec hwf hc
    cases c with
    | mk scope tuples =>
      simp only [filterConstraint, id_eq, MultiConstraint.mk.injEq, true_and]
      refine List.filter_eq_self.mpr fun t ht => ?_
      obtain ⟨tf, htf, hofFn⟩ := MultiConstraint.exists_relSet_of_mem_tuples
        (hwf.2.2 ⟨scope, tuples⟩ hc) ht
      have htf' : List.ofFn (fun i => (tf i).val) ∈
          (filterConstraint d I.domains ⟨scope, tuples⟩).tuples :=
        (hmem tf).mpr ⟨htf, hcc.1.1 _ hc tf htf⟩
      rw [hofFn] at htf'
      exact (List.mem_filter.mp htf').2
  have hdoms :
      (I.domains.zipIdx.map fun (dom, x) =>
        dom.filter fun a => arcConsistentAt d I x a && cycleConsistentAt d I x a) = I.domains := by
    refine List.ext_getElem (by simp only [List.length_map, List.length_zipIdx]) fun x hx _ => ?_
    have hx' : x < I.domains.length := by simpa only [List.length_map, List.length_zipIdx] using hx
    simp only [List.getElem_map, List.getElem_zipIdx, zero_add]
    refine List.filter_eq_self.mpr fun a ha => ?_
    let af : Fin d := ⟨a, hwf.2.1 _ (List.getElem_mem hx') a ha⟩
    have ha_dom : af ∈ I.domSet d x := (MultiSortedCSP.mem_domSet_iff_of_lt hx').mpr ha
    have harc : arcConsistentAt d I x a = true :=
      (arcConsistentAt_eq_true_iff hwf.2.2 x af).mpr fun c hc i hi =>
        hcc.1.2 c hc i af (hi.symm ▸ ha_dom)
    have hcyc : cycleConsistentAt d I x a = true :=
      (cycleConsistentAt_eq_true_iff d I hwf.2.2 x af).mpr (hcc.2 x (hwf.1 ▸ hx') af ha_dom)
    rw [harc, hcyc, Bool.and_self]
  cases I with
  | mk numVars domains constraints =>
    dsimp only [closureRound] at hcs hdoms ⊢
    rw [hcs, hdoms]

theorem exists_fixed_round_le {d : ℕ} {I : MultiSortedCSP} (hwf : I.WellFormed d) :
    ∃ k ≤ I.numVars * d, ∀ x < I.numVars,
      ((closureRound d)^[k + 1] I).domSet d x = ((closureRound d)^[k] I).domSet d x := by
  classical
  let D (k : ℕ) : Finset (Fin I.domains.length × Fin d) :=
    Finset.univ.filter fun p => p.2 ∈ ((closureRound d)^[k] I).domSet d p.1.val
  have hsub (k : ℕ) : D (k + 1) ⊆ D k := fun p hp =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      closureRound_domSet_subset d _ _
        (Function.iterate_succ_apply' (closureRound d) k I ▸ (Finset.mem_filter.mp hp).2)⟩
  by_contra h
  push Not at h
  have hstep (k : ℕ) (hk : k ≤ I.numVars * d) : (D (k + 1)).card < (D k).card := by
    obtain ⟨x, hx, hne⟩ := h k hk
    have hss : ((closureRound d)^[k + 1] I).domSet d x ⊆ ((closureRound d)^[k] I).domSet d x := by
      rw [Function.iterate_succ_apply']
      exact closureRound_domSet_subset d _ _
    obtain ⟨a, ha, ha'⟩ := Set.not_subset.mp fun hrev => hne (Set.Subset.antisymm hss hrev)
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub k, fun heq => ha' ?_⟩)
    have hmem : (⟨x, hwf.1.symm ▸ hx⟩, a) ∈ D (k + 1) :=
      heq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
    exact (Finset.mem_filter.mp hmem).2
  have hbound : ∀ m ≤ I.numVars * d + 1, (D m).card + m ≤ (D 0).card := by
    intro m hm
    induction m with
    | zero => simp only [add_zero, le_rfl]
    | succ m ih =>
      have := hstep m (by omega)
      have := ih (by omega)
      omega
  have h0 : (D 0).card ≤ I.numVars * d := by
    calc (D 0).card ≤ Fintype.card (Fin I.domains.length × Fin d) := Finset.card_le_univ _
      _ = I.numVars * d := by simp only [Fintype.card_prod, Fintype.card_fin, hwf.1]
  have := hbound (I.numVars * d + 1) le_rfl
  omega

theorem closureRound_preserves_polymorphism {d : ℕ} {I : MultiSortedCSP} (hwf : I.WellFormed d)
    {J : Type*} {f : (J → Fin d) → Fin d} (hpoly : I.HasPolymorphism d f) :
    (closureRound d I).HasPolymorphism d f := by
  let cs₁ := I.constraints.map (filterConstraint d I.domains)
  let I₁ : MultiSortedCSP := ⟨I.numVars, I.domains, cs₁⟩
  have hcs₁ : ∀ c' ∈ cs₁, c'.WellFormed d I.numVars ∧ IsPolymorphism f (c'.relSet d) := by
    intro c' hc'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨hcwf', hiff⟩ := filterConstraint_spec hwf hc
    refine ⟨hcwf', fun t ht => (hiff _).mpr ⟨hpoly.2 c hc t fun j => ((hiff _).mp (ht j)).1,
      fun i => hpoly.1 _ ((hwf.2.2 c hc).1 _ (List.getElem_mem i.isLt)) _
        fun j => ((hiff _).mp (ht j)).2.1 i,
      fun i₁ i₂ hij => congrArg f (funext fun j => ((hiff _).mp (ht j)).2.2 i₁ i₂ hij)⟩⟩
  have hcwf₁ : ∀ c' ∈ I₁.constraints, c'.WellFormed d I₁.numVars := fun c' hc' => (hcs₁ c' hc').1
  have hpoly₁ : ∀ c' ∈ I₁.constraints, IsPolymorphism f (c'.relSet d) :=
    fun c' hc' => (hcs₁ c' hc').2
  refine ⟨fun x hx a ha => ?_, hpoly₁⟩
  have hxlen : x < I.domains.length := hwf.1.symm ▸ hx
  refine (mem_domSet_closureRound_iff hxlen).mpr
    ⟨hpoly.1 x hx a fun j => ((mem_domSet_closureRound_iff hxlen).mp (ha j)).1, ?_, ?_⟩
  · refine (arcConsistentAt_eq_true_iff hcwf₁ x (f a)).mpr fun c' hc' i hi => ?_
    choose t ht hti using fun j =>
      (arcConsistentAt_eq_true_iff hcwf₁ x (a j)).mp
        ((mem_domSet_closureRound_iff hxlen).mp (ha j)).2.1 c' hc' i hi
    exact ⟨fun k => f fun j => t j k, hpoly₁ c' hc' t ht, congrArg f (funext hti)⟩
  · exact (cycleConsistentAt_eq_true_iff d I₁ hcwf₁ x (f a)).mpr fun p hp =>
      isPolymorphism_pathRel hpoly₁ hp (fun j _ => a j) fun j =>
        (cycleConsistentAt_eq_true_iff d I₁ hcwf₁ x (a j)).mp
          ((mem_domSet_closureRound_iff hxlen).mp (ha j)).2.2 p hp

/-! ### Internal proof-decomposition lemmas for linkedness congruence -/

theorem linkedRel_equivalence (d : ℕ) (I : MultiSortedCSP) (x : ℕ) :
    Equivalence (fun a b : {a : Fin d // a ∈ I.domSet d x} ↦ (a.val, b.val) ∈ I.linkedRel d x) := by
  refine ⟨fun a => ⟨a.property, a.property, [], rfl, rfl⟩, ?_, ?_⟩
  · rintro _ _ ⟨ha, hb, p, hp, hab⟩
    exact ⟨hb, ha, reversePath p, hp.reverse, mem_pathRel_reverse_iff.mpr hab⟩
  · rintro _ b _ ⟨ha, _, p₁, hp₁, hab⟩ ⟨_, hc, p₂, hp₂, hbc⟩
    exact ⟨ha, hc, p₁ ++ p₂, MultiSortedCSP.isPath_append_iff.mpr ⟨x, hp₁, hp₂⟩,
      mem_pathRel_append_iff.mpr ⟨b.val, hab, hbc⟩⟩

theorem exists_sync_closedPath_of_isCycleConsistent {d : ℕ} {I : MultiSortedCSP}
    (hcc : I.IsCycleConsistent d) {x : ℕ} (hx : x < I.numVars)
    (S : Finset (Fin d × Fin d)) (hS : ∀ q ∈ S, q ∈ I.linkedRel d x) :
    ∃ p : List PathStep, I.IsPath x x p ∧ ∀ q ∈ S, q ∈ pathRel d p := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[], rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert q s _ ih =>
    obtain ⟨hq1, -, p₂, hp₂, hqp₂⟩ := hS q (Finset.mem_insert_self q s)
    obtain ⟨p₁, hp₁, hs₁⟩ := ih fun r hr => hS r (Finset.mem_insert_of_mem hr)
    refine ⟨p₁ ++ p₂, MultiSortedCSP.isPath_append_iff.mpr ⟨x, hp₁, hp₂⟩, fun r hr => ?_⟩
    rcases Finset.mem_insert.mp hr with rfl | hrs
    · exact mem_pathRel_append_iff.mpr ⟨r.1, hcc.2 x hx r.1 hq1 p₁ hp₁, hqp₂⟩
    · have hr2 := (hS r (Finset.mem_insert_of_mem hrs)).2.1
      exact mem_pathRel_append_iff.mpr ⟨r.2, hs₁ r hrs, hcc.2 x hx r.2 hr2 p₂ hp₂⟩

theorem linkedRel_isPolymorphism {d : ℕ} {I : MultiSortedCSP}
    (hcc : I.IsCycleConsistent d) {x : ℕ} (hx : x < I.numVars)
    {J : Type*} {f : (J → Fin d) → Fin d} (hpoly : I.HasPolymorphism d f) :
    IsPolymorphism f {p : Fin 2 → Fin d | (p 0, p 1) ∈ I.linkedRel d x} := by
  classical
  intro a ha
  let S : Finset (Fin d × Fin d) := Finset.univ.filter fun q => ∃ j, (a j 0, a j 1) = q
  obtain ⟨p, hp, hSp⟩ := exists_sync_closedPath_of_isCycleConsistent hcc hx S fun q hq => by
    obtain ⟨j, rfl⟩ := (Finset.mem_filter.mp hq).2
    exact ha j
  exact ⟨hpoly.1 x hx (fun j => a j 0) (fun j => (ha j).1),
    hpoly.1 x hx (fun j => a j 1) (fun j => (ha j).2.1),
    p, hp,
    isPolymorphism_pathRel hpoly.2 hp a fun j =>
      hSp (a j 0, a j 1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, rfl⟩)⟩

/-! ### Internal proof-decomposition lemmas for polynomial-time closure -/

theorem length_encMultiSortedCSP_closureRound_le (d : ℕ) (I : MultiSortedCSP) :
    (encMultiSortedCSP (closureRound d I)).length ≤ (encMultiSortedCSP I).length := by
  have hdom : ∀ (doms : List (List ℕ)) (k : ℕ) (f : List ℕ × ℕ → List ℕ),
      (∀ dx, (f dx).Sublist dx.1) →
      (encList (encList encUnary) ((doms.zipIdx k).map f)).length ≤
        (encList (encList encUnary) doms).length := by
    intro doms k f hf
    induction doms generalizing k with
    | nil => exact le_rfl
    | cons dom ds ih =>
      have hsub : (encList encUnary (f (dom, k))).length ≤ (encList encUnary dom).length :=
        length_encList_sublist encUnary (hf (dom, k))
      have ih' := ih (k + 1)
      simp only [List.zipIdx_cons, List.map_cons]
      enc_len
  have hcs :
      (encList encMultiConstraint (I.constraints.map (filterConstraint d I.domains))).length ≤
        (encList encMultiConstraint I.constraints).length :=
    length_encList_map_le encMultiConstraint encMultiConstraint fun c _ => by
      have hscope : (filterConstraint d I.domains c).scope = c.scope := rfl
      have hsub : (encList (encList encUnary) (filterConstraint d I.domains c).tuples).length ≤
          (encList (encList encUnary) c.tuples).length :=
        length_encList_sublist (encList encUnary) List.filter_sublist
      enc_len [encMultiConstraint_apply, hscope]
  have hd := hdom I.domains 0
    (fun x => x.1.filter fun a =>
      arcConsistentAt d ⟨I.numVars, I.domains, I.constraints.map (filterConstraint d I.domains)⟩
        x.2 a &&
      cycleConsistentAt d ⟨I.numVars, I.domains, I.constraints.map (filterConstraint d I.domains)⟩
        x.2 a)
    (fun _ => List.filter_sublist)
  enc_len [encMultiSortedCSP_apply, closureRound]

theorem computableInPolyTime_filterConstraint (d : ℕ) :
    ComputableInPolyTime
      (fun p : List (List ℕ) × MultiConstraint => filterConstraint d p.1 p.2)
      (encProd (encList (encList encUnary)) encMultiConstraint) encMultiConstraint := by
  polytime [filterConstraint]

theorem computableInPolyTime_arcConsistentAt (d : ℕ) :
    ComputableInPolyTime
      (fun p : (MultiSortedCSP × ℕ) × ℕ => arcConsistentAt d p.1.1 p.1.2 p.2)
      (encProd (encProd encMultiSortedCSP encUnary) encUnary) encBool := by
  unfold arcConsistentAt
  refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
  refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
  exact ComputableInPolyTime.bool_or' (by fun_prop)
    (ComputableInPolyTime.anyWithInput (by fun_prop) (by fun_prop))

theorem computableInPolyTime_closureRound (d : ℕ) :
    ComputableInPolyTime (closureRound d) encMultiSortedCSP encMultiSortedCSP := by
  have := computableInPolyTime_filterConstraint d
  have := computableInPolyTime_arcConsistentAt d
  polytime [closureRound]

/-! ### Internal fixed-template compilation and semilattice solvability -/

def compileToMultiSorted {Rel : Type} (d : ℕ) (template : Rel → List (List ℕ))
    (F : CSP Rel ℕ) : MultiSortedCSP :=
  let n := F.distinctVars.length
  let fd := F.denseRelabel
  ⟨n, List.replicate n (List.range d), fd.map fun c => ⟨c.scope, template c.rel⟩⟩

theorem exists_multiSorted_template {D : Type*} {d : ℕ} (eD : D ≃ Fin d)
    {Rel : Type} (arity : Rel → ℕ) (sem : Rel → List D → Bool) :
    ∃ template : Rel → List (List ℕ),
      (∀ r, ∀ t ∈ template r, t.length = arity r ∧ ∀ v ∈ t, v < d) ∧
      (∀ (r : Rel) (a : Fin (arity r) → Fin d),
        List.ofFn (fun i => (a i).val) ∈ template r ↔ sem r (List.ofFn (eD.symm ∘ a)) = true) := by
  refine ⟨fun r =>
    (Finset.univ.filter fun a : Fin (arity r) → Fin d =>
      sem r (List.ofFn (eD.symm ∘ a)) = true).toList.map
      fun a => List.ofFn fun i => (a i).val, ?_, ?_⟩
  · intro r t ht
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp ht
    refine ⟨List.length_ofFn, ?_⟩
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact (a i).isLt
  · intro r a
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨b, hb, hEq⟩
      have hba : b = a := funext fun i => Fin.ext (congrFun (List.ofFn_inj.mp hEq) i)
      exact hba ▸ hb
    · exact fun ha => ⟨a, ha, rfl⟩

theorem compileToMultiSorted_wellFormed {Rel : Type} {d : ℕ} {arity : Rel → ℕ}
    {template : Rel → List (List ℕ)}
    (htwf : ∀ r, ∀ t ∈ template r, t.length = arity r ∧ ∀ v ∈ t, v < d)
    {F : CSP Rel ℕ} (hF : F.WellFormed arity) :
    (compileToMultiSorted d template F).WellFormed d := by
  refine ⟨List.length_replicate, ?_, ?_⟩
  · intro dom hdom v hv
    rw [compileToMultiSorted] at hdom
    exact List.mem_range.mp (List.eq_of_mem_replicate hdom ▸ hv)
  · intro c' hc'
    simp only [compileToMultiSorted, CSP.denseRelabel, CSP.relabel, List.mem_map] at hc'
    obtain ⟨_, ⟨c, hc, rfl⟩, rfl⟩ := hc'
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Constraint.relabel, List.mem_map] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      exact List.idxOf_lt_length_iff.mpr
        (CSP.mem_distinctVars.mpr (List.mem_flatMap.mpr ⟨c, hc, hv⟩))
    · intro t ht
      obtain ⟨hlen, hbd⟩ := htwf c.rel t ht
      refine ⟨?_, hbd⟩
      rw [Constraint.relabel, List.length_map]
      exact hlen.trans (hF c hc).symm

theorem compileToMultiSorted_hasPolymorphism {D : Type*} {d : ℕ} (eD : D ≃ Fin d)
    {Rel : Type} {arity : Rel → ℕ} {sem : Rel → List D → Bool}
    {template : Rel → List (List ℕ)}
    (htsem : ∀ (r : Rel) (a : Fin (arity r) → Fin d),
      List.ofFn (fun i => (a i).val) ∈ template r ↔ sem r (List.ofFn (eD.symm ∘ a)) = true)
    {s : D → D → D}
    (hpoly : CSP.HasPolymorphism arity sem (fun x : Fin 2 → D ↦ s (x 0) (x 1)))
    {F : CSP Rel ℕ} (hF : F.WellFormed arity) :
    (compileToMultiSorted d template F).HasPolymorphism d
      (fun x : Fin 2 → Fin d ↦ eD (s (eD.symm (x 0)) (eD.symm (x 1)))) := by
  constructor
  · intro x hx _ _
    simp only [compileToMultiSorted] at hx
    simp only [compileToMultiSorted, MultiSortedCSP.domSet, Set.mem_ofPred_eq,
      List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hx, Option.getD_some,
      List.mem_range]
    exact Fin.isLt _
  · intro mc hmc a ha
    simp only [compileToMultiSorted, CSP.denseRelabel, CSP.relabel, Constraint.relabel,
      List.mem_map] at hmc
    rcases hmc with ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    have hlen : (c.scope.map F.distinctVars.idxOf).length = arity c.rel := by
      simp only [List.length_map, hF c hc]
    have hofFn : ∀ f : Fin (c.scope.map F.distinctVars.idxOf).length → ℕ,
        List.ofFn (fun i : Fin (arity c.rel) => f (i.cast hlen.symm)) = List.ofFn f :=
      fun f => List.ext_getElem (by simp only [List.length_ofFn, hlen]) fun i _ _ => by
        simp only [List.getElem_ofFn, Fin.cast_mk]
    have hmem := hpoly c.rel (fun j i => eD.symm (a j (i.cast hlen.symm))) fun j => by
      have hj : List.ofFn (fun i => (a j i).val) ∈ template c.rel := ha j
      rw [← hofFn, htsem] at hj
      exact hj
    rw [CSP.mem_relation_iff] at hmem
    let g : (Fin 2 → Fin d) → Fin d := fun x => eD (s (eD.symm (x 0)) (eD.symm (x 1)))
    have hgoal : List.ofFn (fun i : Fin (arity c.rel) =>
        (g (fun j => a j (i.cast hlen.symm))).val) ∈ template c.rel := by
      rw [htsem]
      simpa only [g, Function.comp_def, Equiv.symm_apply_apply] using hmem
    rw [hofFn (fun i => (g (fun j => a j i)).val)] at hgoal
    exact hgoal

theorem compileToMultiSorted_sat_iff {D : Type*} {d : ℕ} (hd : 0 < d) (eD : D ≃ Fin d)
    {Rel : Type} {arity : Rel → ℕ} {sem : Rel → List D → Bool}
    {template : Rel → List (List ℕ)}
    (htsem : ∀ (r : Rel) (a : Fin (arity r) → Fin d),
      List.ofFn (fun i => (a i).val) ∈ template r ↔ sem r (List.ofFn (eD.symm ∘ a)) = true)
    {F : CSP Rel ℕ} (hF : F.WellFormed arity) :
    F.Satisfiable sem ↔ ((compileToMultiSorted d template F).solutionSet d).Nonempty := by
  have hidx : ∀ c₀ ∈ F, ∀ v ∈ c₀.scope, F.distinctVars.idxOf v < F.distinctVars.length :=
    fun c₀ hc₀ v hv =>
      List.idxOf_lt_length_iff.mpr (CSP.mem_distinctVars.mpr (List.mem_flatMap.mpr ⟨c₀, hc₀, hv⟩))
  have hiff : ∀ c₀ ∈ F, ∀ (τ : Fin F.distinctVars.length → Fin d) (σ : ℕ → D),
      (∀ v ∈ c₀.scope, ∀ hv, eD.symm (τ ⟨F.distinctVars.idxOf v, hv⟩) = σ v) →
      let sc := c₀.scope.map F.distinctVars.idxOf
      ((∃ hscope : ∀ i : Fin sc.length, sc[i.val] < F.distinctVars.length,
        (fun i => τ ⟨sc[i.val], hscope i⟩) ∈ (⟨sc, template c₀.rel⟩ : MultiConstraint).relSet d) ↔
      c₀.eval sem σ = true) := by
    intro c₀ hc₀ τ σ hagree sc
    have hlen := hF c₀ hc₀
    have hsc : ∀ i : Fin sc.length, sc[i.val] < F.distinctVars.length := fun i => by
      have hi : i.val < c₀.scope.length := by simpa only [sc, List.length_map] using i.isLt
      simpa only [sc, List.getElem_map] using hidx c₀ hc₀ c₀.scope[i.val] (List.getElem_mem hi)
    let a : Fin (arity c₀.rel) → Fin d := fun i =>
      τ ⟨F.distinctVars.idxOf (c₀.scope[i.val]'(hlen.symm ▸ i.isLt)),
        hidx c₀ hc₀ _ (List.getElem_mem _)⟩
    have hval : List.ofFn (fun i : Fin sc.length => (τ ⟨sc[i.val], hsc i⟩).val) =
        List.ofFn (fun i => (a i).val) :=
      List.ext_getElem (by simp [sc, hlen]) fun j _ _ => by simp [sc, a]
    have hsem : List.ofFn (eD.symm ∘ a) = c₀.scope.map σ :=
      List.ext_getElem (by simp [hlen]) fun j _ _ => by
        simpa [a] using hagree _ (List.getElem_mem _) _
    have hmem : (fun i => τ ⟨sc[i.val], hsc i⟩) ∈
        (⟨sc, template c₀.rel⟩ : MultiConstraint).relSet d ↔ c₀.eval sem σ = true := by
      simp only [MultiConstraint.relSet, Set.mem_ofPred_eq, hval, htsem c₀.rel a, hsem,
        Constraint.eval]
    exact ⟨fun ⟨_, h⟩ => hmem.mp h, fun h => ⟨hsc, hmem.mpr h⟩⟩
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨fun x => eD (σ F.distinctVars[x.val]), fun x => ?_, fun c hc => ?_⟩
    · have hx : x.val < F.distinctVars.length := x.isLt
      simp only [compileToMultiSorted, MultiSortedCSP.domSet, Set.mem_ofPred_eq,
        List.getD_eq_getElem?_getD, List.getElem?_replicate, hx, ite_true, Option.getD_some,
        List.mem_range]
      exact (eD (σ F.distinctVars[x.val])).isLt
    · simp only [compileToMultiSorted, CSP.denseRelabel, CSP.relabel, Constraint.relabel,
        List.mem_map] at hc
      obtain ⟨_, ⟨c₀, hc₀, rfl⟩, rfl⟩ := hc
      exact (hiff c₀ hc₀ (fun x => eD (σ F.distinctVars[x.val])) σ fun v _ hv => by
        simp only [Equiv.symm_apply_apply, List.getElem_idxOf]).mpr (List.all_eq_true.mp hσ c₀ hc₀)
  · rintro ⟨τ, _, hcs⟩
    let σ : ℕ → D := fun v =>
      if hv : F.distinctVars.idxOf v < F.distinctVars.length then
        eD.symm (τ ⟨F.distinctVars.idxOf v, hv⟩)
      else eD.symm ⟨0, hd⟩
    refine ⟨σ, List.all_eq_true.mpr fun c₀ hc₀ => ?_⟩
    have hmem : (⟨c₀.scope.map F.distinctVars.idxOf, template c₀.rel⟩ : MultiConstraint) ∈
        (compileToMultiSorted d template F).constraints :=
      List.mem_map.mpr ⟨c₀.relabel F.distinctVars.idxOf, List.mem_map_of_mem hc₀, rfl⟩
    exact (hiff c₀ hc₀ τ σ fun v _ hv => by
      dsimp only [σ]
      rw [dite_eq_left hv]
      rfl).mp (hcs _ hmem)

theorem sat_iff_locallyNonempty_of_semilattice {d : ℕ} {I : MultiSortedCSP}
    (hwf : I.WellFormed d) (h1c : I.Is1Consistent d)
    (s : Fin d → Fin d → Fin d)
    (hidem : ∀ x, s x x = x)
    (hcomm : ∀ x y, s x y = s y x)
    (hassoc : ∀ x y z, s (s x y) z = s x (s y z))
    (hpoly : I.HasPolymorphism d (fun x : Fin 2 → Fin d ↦ s (x 0) (x 1))) :
    (I.solutionSet d).Nonempty ↔ I.isLocallyNonempty = true := by
  simp only [MultiSortedCSP.isLocallyNonempty, Bool.and_eq_true, List.all_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨σ, hdom, hcon⟩
    refine ⟨fun dom hdomMem => ?_, fun c hc => let ⟨_, ht⟩ := hcon c hc; List.ne_nil_of_mem ht⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hdomMem
    exact List.ne_nil_of_mem ((MultiSortedCSP.mem_domSet_iff_of_lt hi).mp (hdom ⟨i, hwf.1 ▸ hi⟩))
  · rintro ⟨hdom_ne, hcon_ne⟩
    classical
    let _inst : SemilatticeInf (Fin d) :=
      { le := fun a b => s a b = a
        lt := fun a b => s a b = a ∧ ¬s b a = b
        lt_iff_le_not_ge := fun _ _ => Iff.rfl
        le_refl := hidem
        le_trans := fun _ _ _ hab hbc => by rw [← hab, hassoc, hbc]
        le_antisymm := fun _ _ hab hba => by rw [← hab, hcomm, hba]
        inf := s
        inf_le_left := fun a b => by rw [hcomm (s a b) a, ← hassoc, hidem]
        inf_le_right := fun _ _ => by rw [hassoc, hidem]
        le_inf := fun _ _ _ hab hac => by rw [← hassoc, hab, hac] }
    let domFin (x : ℕ) : Finset (Fin d) := Finset.univ.filter fun a => a ∈ I.domSet d x
    have hDne (x : ℕ) (hx : x < I.numVars) : (domFin x).Nonempty := by
      have hlen : x < I.domains.length := hwf.1.symm ▸ hx
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (hdom_ne _ (List.getElem_mem hlen))
      exact ⟨⟨v, hwf.2.1 _ (List.getElem_mem hlen) v hv⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (MultiSortedCSP.mem_domSet_iff_of_lt hlen).mpr hv⟩⟩
    let σ : Fin I.numVars → Fin d := fun x => (domFin x.val).inf' (hDne x.val x.isLt) id
    refine ⟨σ, fun x => Finset.inf'_mem (I.domSet d x.val)
      (fun a ha b hb => hpoly.1 x.val x.isLt (fun | 0 => a | 1 => b) (fun | 0 => ha | 1 => hb))
      (domFin x.val) (hDne x.val x.isLt) id fun _ ha => (Finset.mem_filter.mp ha).2, fun c hc => ?_⟩
    have hscope : ∀ i : Fin c.scope.length, c.scope[i.val] < I.numVars :=
      fun i => (hwf.2.2 c hc).1 _ (List.getElem_mem i.isLt)
    let relFin : Finset (Fin c.scope.length → Fin d) := Finset.univ.filter fun t => t ∈ c.relSet d
    have hTne : relFin.Nonempty := by
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ (hcon_ne c hc)
      obtain ⟨tf, htf, _⟩ := MultiConstraint.exists_relSet_of_mem_tuples (hwf.2.2 c hc) hu
      exact ⟨tf, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htf⟩⟩
    have hmem : relFin.inf' hTne id ∈ c.relSet d := Finset.inf'_mem (c.relSet d)
      (fun u hu v hv => hpoly.2 c hc (fun | 0 => u | 1 => v) (fun | 0 => hu | 1 => hv))
      relFin hTne id fun _ ht => (Finset.mem_filter.mp ht).2
    refine ⟨hscope, (funext fun i => ?_ : (fun i : Fin c.scope.length =>
      σ ⟨c.scope[i.val], hscope i⟩) = relFin.inf' hTne id) ▸ hmem⟩
    have himg : relFin.image (fun t => t i) = domFin c.scope[i.val] := by
      ext a
      simp only [relFin, domFin, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨t, ht, hti⟩ => hti ▸ (h1c.1 c hc t ht).1 i, fun ha => h1c.2 c hc i a ha⟩
    calc
      σ ⟨c.scope[i.val], hscope i⟩
          = (relFin.image (fun t => t i)).inf' (hTne.image _) id :=
            Finset.inf'_congr _ himg.symm fun _ _ => rfl
      _ = relFin.inf' hTne (fun t => t i) := Finset.inf'_image (hTne.image _) id
      _ = relFin.inf' hTne id i :=
            (Finset.apply_inf'_eq_inf'_comp hTne (f := id) (fun t => t i) fun _ _ => rfl).symm

theorem computableInPolyTime_compileToMultiSorted {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (d : ℕ) (template : Rel → List (List ℕ)) :
    ComputableInPolyTime (compileToMultiSorted d template)
      (encCSP encRel encNat) encMultiSortedCSP := by
  have hfd : ComputableInPolyTime (CSP.denseRelabel (Rel := Rel) (V := ℕ))
      (encCSP encRel encNat) (encCSP encRel encUnary) := by
    unfold CSP.denseRelabel CSP.relabel Constraint.relabel
    polytime
  unfold compileToMultiSorted
  polytime

theorem computableInPolyTime_isLocallyNonempty :
    ComputableInPolyTime MultiSortedCSP.isLocallyNonempty encMultiSortedCSP encBool := by
  polytime [MultiSortedCSP.isLocallyNonempty]

end Cslib.Complexity.FinCSP

/-! ### Public headline theorems -/

public section

namespace Cslib.Complexity.FinCSP

namespace MultiSortedCSP

/-- **Correctness of cycle-consistency closure:** on every well-formed instance `I` over domain
size `d`, `I.cycleConsistentClosure d` is well-formed, cycle-consistent, and has the exact same
solution set as `I`. -/
theorem cycleConsistentClosure_spec (d : ℕ) (I : MultiSortedCSP) (hwf : I.WellFormed d) :
    (I.cycleConsistentClosure d).WellFormed d ∧
    (I.cycleConsistentClosure d).IsCycleConsistent d ∧
    (I.cycleConsistentClosure d).solutionSet d = I.solutionSet d := by
  have hnum (n : ℕ) : ((closureRound d)^[n] I).numVars = I.numVars := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih
  have hdef : I.cycleConsistentClosure d = (closureRound d)^[I.numVars * d + 1] I := by
    dsimp only [MultiSortedCSP.cycleConsistentClosure]
    cases h : (closureRound d)^[I.numVars * d + 1] I with
    | mk nv doms cs =>
      have hnv : nv = I.numVars := by simpa only [h] using hnum (I.numVars * d + 1)
      subst hnv
      rfl
  have hiter_wf (n : ℕ) : ((closureRound d)^[n] I).WellFormed d := by
    induction n with
    | zero => exact hwf
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact closureRound_wellFormed ih
  have hiter_sol : ∀ (n : ℕ) (J : MultiSortedCSP), J.WellFormed d →
      ({ numVars := J.numVars,
         domains := ((closureRound d)^[n] J).domains,
         constraints := ((closureRound d)^[n] J).constraints } : MultiSortedCSP).solutionSet d =
      J.solutionSet d := by
    intro n
    induction n with
    | zero => intro J _; rfl
    | succ n ih =>
      intro J hJ
      rw [Function.iterate_succ_apply]
      exact (ih (closureRound d J) (closureRound_wellFormed hJ)).trans
        (closureRound_solutionSet_eq hJ)
  refine ⟨hdef.symm ▸ hiter_wf _, hdef.symm ▸ ?_, hiter_sol _ I hwf⟩
  obtain ⟨k, hk, hfix⟩ := exists_fixed_round_le hwf
  have hcc : ((closureRound d)^[k + 1] I).IsCycleConsistent d := by
    rw [Function.iterate_succ_apply']
    exact closureRound_isCycleConsistent_of_domSet_eq (hiter_wf k) fun x hx => by
      rw [hnum k] at hx
      simpa only [Function.iterate_succ_apply'] using hfix x hx
  have hconst (m : ℕ) : (closureRound d)^[k + 1 + m] I = (closureRound d)^[k + 1] I := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
      exact closureRound_eq_self_of_isCycleConsistent (hiter_wf (k + 1)) hcc
  have heq : (closureRound d)^[I.numVars * d + 1] I = (closureRound d)^[k + 1] I := by
    rw [show I.numVars * d + 1 = k + 1 + (I.numVars * d - k) by omega]
    exact hconst _
  rw [heq]
  exact hcc

/-- **Polymorphism preservation of cycle-consistency closure:** every polymorphism
`f : (J → Fin d) → Fin d` (of arbitrary arity `J`, including nullary and infinitary operations)
of a well-formed instance `I` remains a polymorphism of `I.cycleConsistentClosure d`. -/
theorem cycleConsistentClosure_preserves_polymorphism (d : ℕ) (I : MultiSortedCSP)
    (hwf : I.WellFormed d) {J : Type*} {f : (J → Fin d) → Fin d}
    (hpoly : I.HasPolymorphism d f) :
    (I.cycleConsistentClosure d).HasPolymorphism d f := by
  have hiter (k : ℕ) :
      ((closureRound d)^[k] I).WellFormed d ∧
      ((closureRound d)^[k] I).HasPolymorphism d f ∧
      ((closureRound d)^[k] I).numVars = I.numVars := by
    induction k with
    | zero => exact ⟨hwf, hpoly, rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨closureRound_wellFormed ih.1,
        closureRound_preserves_polymorphism ih.1 ih.2.1, ih.2.2⟩
  obtain ⟨_, hp, hnum⟩ := hiter (I.numVars * d + 1)
  exact ⟨fun x hx a ha => hp.1 x (hnum.symm ▸ hx) a ha, hp.2⟩

/-- **Linkedness congruence on cycle-consistent instances:** for every variable `x < I.numVars` of
a cycle-consistent instance `I`, `I.linkedRel d x` is an equivalence relation on `I.domSet d x` and
is preserved by every polymorphism `f : (J → Fin d) → Fin d` of `I`. -/
theorem linkedRel_isEquivalence_and_polymorphism (d : ℕ) (I : MultiSortedCSP)
    (hcc : I.IsCycleConsistent d) {x : ℕ} (hx : x < I.numVars) :
    Equivalence (fun a b : {a : Fin d // a ∈ I.domSet d x} ↦ (a.val, b.val) ∈ I.linkedRel d x) ∧
    ∀ {J : Type*} {f : (J → Fin d) → Fin d}, I.HasPolymorphism d f →
      Cslib.Logic.IsPolymorphism f
        {p : Fin 2 → Fin d | (p 0, p 1) ∈ I.linkedRel d x} := by
  exact ⟨linkedRel_equivalence d I x, fun hpoly => linkedRel_isPolymorphism hcc hx hpoly⟩

/-- **Native polynomial-time cycle-consistency closure:** for every fixed domain size `d : ℕ`,
`MultiSortedCSP.cycleConsistentClosure d` is computable in deterministic multi-tape polynomial
time under `encMultiSortedCSP`. -/
theorem computableInPolyTime_cycleConsistentClosure (d : ℕ) :
    Turing.MultiTapeTM.ComputableInPolyTime (MultiSortedCSP.cycleConsistentClosure d)
      encMultiSortedCSP encMultiSortedCSP := by
  have hiter : Turing.MultiTapeTM.ComputableInPolyTime
      (fun I : MultiSortedCSP => (closureRound d)^[I.numVars * d + 1] I)
      encMultiSortedCSP encMultiSortedCSP :=
    Turing.MultiTapeTM.ComputableInPolyTime.iterate_of_bounded_growth
      (by polytime) Turing.MultiTapeTM.ComputableInPolyTime.id'
      (computableInPolyTime_closureRound d)
      (growth := 0) (fun I => by
        simpa only [add_zero] using length_encMultiSortedCSP_closureRound_le d I)
  polytime [MultiSortedCSP.cycleConsistentClosure]

attribute [fun_prop] computableInPolyTime_cycleConsistentClosure

end MultiSortedCSP

set_option linter.style.longLine false in
/-- **Native `P` tractability for finite-domain semilattice CSPs:** every fixed finite constraint
language `(arity, sem)` over a finite domain `D` (including empty `D`, singleton `D`, empty `Rel`,
empty relations, nullary relations, duplicate scope variables, and malformed arities) preserved by
a semilattice operation `s : D → D → D` lies in native `P (encCSP encRel encNat)`. Compiles densely
relabeled instances via `CSP.denseRelabel` and `ExactCSPSAT.polyTimeReducible_of_guard` directly
into `cycleConsistentClosure d` (consuming `cycleConsistentClosure_spec`,
`cycleConsistentClosure_preserves_polymorphism`, and `computableInPolyTime_cycleConsistentClosure`)
followed by `MultiSortedCSP.isLocallyNonempty`. -/
theorem exactCSPSAT_mem_P_of_semilattice
    {D : Type*} [Finite D]
    {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (s : D → D → D)
    (hidem : ∀ x, s x x = x)
    (hcomm : ∀ x y, s x y = s y x)
    (hassoc : ∀ x y z, s (s x y) z = s x (s y z))
    (hpoly : Cslib.Logic.PL.CSP.HasPolymorphism arity sem
      (fun x : Fin 2 → D ↦ s (x 0) (x 1))) :
    Cslib.Complexity.ExactCSPSAT D arity sem ∈
      Cslib.Complexity.P (Cslib.Complexity.encCSP encRel Turing.MultiTapeTM.encNat) := by
  by_cases hD : Nonempty D
  · obtain ⟨d, ⟨eD⟩⟩ := Finite.exists_equiv_fin D
    have hd : 0 < d := Fin.pos (eD (Classical.arbitrary D))
    obtain ⟨template, htwf, htsem⟩ := exists_multiSorted_template eD arity sem
    let B : Set MultiSortedCSP := {I | (I.cycleConsistentClosure d).isLocallyNonempty = true}
    let reject : MultiSortedCSP := ⟨0, [], [⟨[], []⟩]⟩
    have hred : Cslib.Complexity.PolyTimeReducible
        (Cslib.Complexity.encCSP encRel Turing.MultiTapeTM.encNat) encMultiSortedCSP
        (Cslib.Complexity.ExactCSPSAT D arity sem) B :=
      Cslib.Complexity.ExactCSPSAT.polyTimeReducible_of_guard encRel arity sem reject
        (computableInPolyTime_compileToMultiSorted encRel d template)
        (fun F hF => by
          let I := compileToMultiSorted d template F
          have hwfI : I.WellFormed d := compileToMultiSorted_wellFormed htwf hF
          obtain ⟨hwfC, hccC, hsolC⟩ := MultiSortedCSP.cycleConsistentClosure_spec d I hwfI
          let sFin : Fin d → Fin d → Fin d := fun a b => eD (s (eD.symm a) (eD.symm b))
          have hpolyI : I.HasPolymorphism d (fun x : Fin 2 → Fin d ↦ sFin (x 0) (x 1)) :=
            compileToMultiSorted_hasPolymorphism eD htsem hpoly hF
          have hpolyC :=
            MultiSortedCSP.cycleConsistentClosure_preserves_polymorphism d I hwfI hpolyI
          rw [compileToMultiSorted_sat_iff hd eD htsem hF, ← hsolC]
          exact sat_iff_locallyNonempty_of_semilattice hwfC hccC.1 sFin
            (fun x => by simp only [sFin, hidem, Equiv.apply_symm_apply])
            (fun x y => by simp only [sFin, hcomm])
            (fun x y z => by simp only [sFin, Equiv.symm_apply_apply, hassoc])
            hpolyC)
        (by
          simp only [B, Set.mem_ofPred_eq, reject, MultiSortedCSP.cycleConsistentClosure,
            Nat.zero_mul, Nat.zero_add, Function.iterate_one, closureRound, filterConstraint,
            List.map_cons, List.filter_nil, List.map_nil, MultiSortedCSP.isLocallyNonempty,
            List.all_cons, List.isEmpty_nil, Bool.not_true, Bool.false_and, Bool.and_false,
            Bool.false_eq_true, not_false_eq_true])
    exact hred.mem_P ⟨fun I => (I.cycleConsistentClosure d).isLocallyNonempty,
      computableInPolyTime_isLocallyNonempty.comp
        (MultiSortedCSP.computableInPolyTime_cycleConsistentClosure d),
      fun _ => Iff.rfl⟩
  · have hEmpty : Cslib.Complexity.ExactCSPSAT D arity sem = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, σ, _⟩ => hD ⟨σ 0⟩
    exact hEmpty ▸ Cslib.Complexity.empty_mem_P

/-! ### Inline boundary witnesses -/

-- 2-coloring of the odd cycle K₃ is 1-consistent yet pruned to empty by cycle-consistency closure.
private example :
    let k3TwoColor : MultiSortedCSP :=
      ⟨3, [[0, 1], [0, 1], [0, 1]],
        [⟨[0, 1], [[0, 1], [1, 0]]⟩, ⟨[1, 2], [[0, 1], [1, 0]]⟩, ⟨[2, 0], [[0, 1], [1, 0]]⟩]⟩
    (k3TwoColor.cycleConsistentClosure 2).isLocallyNonempty = false ∧
    (k3TwoColor.cycleConsistentClosure 2).domains = [[], [], []] := by
  decide

-- Duplicate scope variable `[0, 0]` filters out off-diagonal tuples while preserving diagonal ones.
private example :
    let dupInst : MultiSortedCSP :=
      ⟨1, [[0, 1]], [⟨[0, 0], [[0, 0], [0, 1], [1, 0], [1, 1]]⟩]⟩
    ((dupInst.cycleConsistentClosure 2).constraints.map fun c => (c.scope, c.tuples)) =
      [([0, 0], [[0, 0], [1, 1]])] ∧
    (dupInst.cycleConsistentClosure 2).isLocallyNonempty = true := by
  decide

end Cslib.Complexity.FinCSP

end
