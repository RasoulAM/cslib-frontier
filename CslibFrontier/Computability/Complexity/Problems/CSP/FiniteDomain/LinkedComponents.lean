/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.MultiSorted
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.LinkedComponents.Reach
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Tactic.PolyTime

/-!
# Linked-component restriction and splitting for multi-sorted finite-domain CSPs

This module implements deterministic native polynomial-time linked-component restriction
(`MultiSortedCSP.restrictLinkedComponent`) and canonical linked-component splitting
(`MultiSortedCSP.splitLinkedComponents`) at a variable `x₀` of a `MultiSortedCSP` instance `I` for
fixed domain size `d : ℕ`.

Given `(x₀, a₀)`, `I.restrictLinkedComponent d x₀ a₀` computes variable reachability
`varReach I x₀` and value reachability `valReach d I x₀ a₀`, restricts the domain of each
variable `y` reachable from `x₀` to values reachable from `(x₀, a₀)` along valid constraint paths
while leaving disconnected variables unchanged, and filters every constraint with
`filterConstraint d doms'`. `I.linkedClassReps d x₀` selects the canonical minimum representative
of each `I.linkedRel d x₀` equivalence class in `I.domSet d x₀`, and
`I.splitLinkedComponents d x₀` maps `I.restrictLinkedComponent d x₀` over those representatives.

## Scope and limitations

Covers exact well-formedness, unique-representative (`∃!`) solution-set partitioning, domain
inclusion and strict shrinking on unlinked variables, output linkedness on the entire
`x₀`-connected component whenever the input is 1-consistent (and in particular cycle-consistent),
preservation of cycle-consistency and arbitrary-arity idempotent polymorphisms on cycle-consistent
instances, and native multi-tape `ComputableInPolyTime` certificates for both restriction and
splitting (including unlinked, linked, disconnected-variable, non-1-consistent repeated-scope,
nullary-constraint, empty-domain, and `d = 0` boundaries). Without 1-consistency, repeated-scope
tuple filtering can drop linking tuples so output linkedness requires `I.Is1Consistent d`. Does
not cover covering decompositions or the full WNU finite-domain CSP dichotomy solver.

## Main definitions

* `Cslib.Complexity.FinCSP.MultiSortedCSP.restrictLinkedComponent`: restrict reachable variable
  domains to the `(x₀, a₀)`-reachable component while preserving disconnected variables and
  `numVars` definitionally.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.linkedClassReps`: canonical minimum representatives of
  `I.linkedRel d x₀` classes inside `I.domSet d x₀`.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.splitLinkedComponents`: partition `I` into its
  linked-component subinstances at variable `x₀`.

## Main results

* `Cslib.Complexity.FinCSP.MultiSortedCSP.mem_linkedClassReps_iff`: canonical minimum-representative
  characterization of `I.linkedClassReps d x₀`.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.restrictLinkedComponent_spec`: well-formedness, exact
  solution-set characterization, domain inclusion and root linked-class equality, output linkedness
  on all `x₀`-reachable variables under `I.Is1Consistent d`, and preservation of cycle-consistency
  and arbitrary-arity idempotent polymorphisms under cycle-consistency.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.splitLinkedComponents_spec`: duplicate-free canonical
  minimum-representative characterization, per-component invariants (including output linkedness
  under `I.Is1Consistent d`), unique-representative (`∃!`) solution-set partition and
  satisfiability equivalence, and strict domain shrinking with at least two components whenever
  `I` is unlinked at `x₀`.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.computableInPolyTime_restrictLinkedComponent`: native
  multi-tape polynomial-time computability of `MultiSortedCSP.restrictLinkedComponent d`.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.computableInPolyTime_splitLinkedComponents`: native
  multi-tape polynomial-time computability of `MultiSortedCSP.splitLinkedComponents d`.

## References

* [L. Barto, A. Krokhin, R. Willard, *Polymorphisms, and How to Use Them*]
  [BartoKrokhinWillard2017] (background survey on algebraic CSPs).
-/

public section

namespace Cslib.Complexity.FinCSP

/-- Restrict a multi-sorted CSP instance `I` at variable `x₀` to the linked component of value
`a₀`: reachable variables keep values reachable from `(x₀, a₀)` via `valReach`, disconnected
variables retain their original domains unchanged, every constraint is filtered with
`filterConstraint`, and `numVars` is preserved definitionally. -/
@[expose] def MultiSortedCSP.restrictLinkedComponent (d : ℕ) (I : MultiSortedCSP)
    (x₀ a₀ : ℕ) : MultiSortedCSP :=
  let vReach := varReach I x₀
  let valR := valReach d I x₀ a₀
  let doms' := I.domains.zipIdx.map fun (dom, y) =>
    if vReach.any (· == y) then
      dom.filter fun b => valR.any (· == (y, b))
    else
      dom
  { numVars := I.numVars
    domains := doms'
    constraints := I.constraints.map (filterConstraint d doms') }

/-- Canonical minimum representatives of the closed-path linkedness classes (`I.linkedRel d x₀`)
in `I.domSet d x₀`, obtained by filtering `List.range d` to domain elements `a` having no smaller
domain element `b < a` reachable from `(x₀, a)` at `x₀`. -/
@[expose] def MultiSortedCSP.linkedClassReps (d : ℕ) (I : MultiSortedCSP) (x₀ : ℕ) : List ℕ :=
  let dom := I.domains.getD x₀ []
  (List.range d).filter fun a =>
    dom.any (· == a) &&
    let valR := valReach d I x₀ a
    !(List.range a).any fun b => dom.any (· == b) && valR.any (· == (x₀, b))

/-- Split a multi-sorted CSP instance `I` at variable `x₀` into one linked-component subinstance
per canonical equivalence-class representative in `I.linkedClassReps d x₀`. -/
@[expose] def MultiSortedCSP.splitLinkedComponents (d : ℕ) (I : MultiSortedCSP)
    (x₀ : ℕ) : List MultiSortedCSP :=
  (I.linkedClassReps d x₀).map (I.restrictLinkedComponent d x₀)

end Cslib.Complexity.FinCSP

end

namespace Cslib.Complexity.FinCSP

open Cslib.Logic Turing.MultiTapeTM

/-! ### Internal proof-decomposition lemmas for linked-component restriction -/

private theorem mem_domSet_restrictLinkedComponent_iff {d : ℕ} {I : MultiSortedCSP}
    (hwf : I.WellFormed d) (x₀ : ℕ) (a₀ : Fin d) {y : ℕ} (hy : y < I.numVars) (b : Fin d) :
    b ∈ (I.restrictLinkedComponent d x₀ a₀.val).domSet d y ↔
      b ∈ I.domSet d y ∧
        ((∃ p, I.IsPath x₀ y p) → ∃ p, I.IsPath x₀ y p ∧ (a₀, b) ∈ pathRel d p) := by
  have hy' : y < I.domains.length := hwf.1.symm ▸ hy
  have hy'' : y < (I.restrictLinkedComponent d x₀ a₀.val).domains.length := by
    simp only [MultiSortedCSP.restrictLinkedComponent, List.length_map, List.length_zipIdx]
    exact hy'
  have hvar : y ∈ varReach I x₀ ↔ ∃ p, I.IsPath x₀ y p :=
    mem_varReach_iff I (fun c hc => (hwf.2.2 c hc).1) x₀ y
  have hval : (y, b.val) ∈ valReach d I x₀ a₀.val ↔
      ∃ p, I.IsPath x₀ y p ∧ (a₀, b) ∈ pathRel d p :=
    mem_valReach_iff d I hwf.2.2 x₀ a₀ y b
  rw [MultiSortedCSP.mem_domSet_iff_of_lt hy'', MultiSortedCSP.mem_domSet_iff_of_lt hy']
  simp only [MultiSortedCSP.restrictLinkedComponent, List.getElem_map, List.getElem_zipIdx,
    Nat.zero_add]
  by_cases hreach : (varReach I x₀).any (· == y) = true
  · rw [ite_eq_left hreach, List.mem_filter]
    simp only [List.any_eq_true, beq_iff_eq, exists_eq_right] at hreach ⊢
    exact ⟨fun ⟨hb, hv⟩ => ⟨hb, fun _ => hval.mp hv⟩,
      fun ⟨hb, hv⟩ => ⟨hb, hval.mpr (hv (hvar.mp hreach))⟩⟩
  · rw [ite_eq_right hreach]
    simp only [List.any_eq_true, beq_iff_eq, exists_eq_right] at hreach
    exact ⟨fun hb => ⟨hb, fun hex => (hreach (hvar.mpr hex)).elim⟩, And.left⟩

private theorem restrictLinkedComponent_wellFormed {d : ℕ} {I : MultiSortedCSP}
    (hwf : I.WellFormed d) (x₀ a₀ : ℕ) :
    (I.restrictLinkedComponent d x₀ a₀).WellFormed d := by
  refine ⟨by simp only [MultiSortedCSP.restrictLinkedComponent, List.length_map,
      List.length_zipIdx, hwf.1], ?_, ?_⟩
  · intro dom hdom v hv
    obtain ⟨⟨dom', _⟩, hdy, rfl⟩ := List.mem_map.mp hdom
    have hdom' : dom' ∈ I.domains := by
      obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hdy
      rw [List.getElem_zipIdx] at hEq
      exact (Prod.mk.inj hEq).1 ▸ List.getElem_mem (by simpa only [List.length_zipIdx] using hi)
    dsimp only at hv
    exact hwf.2.1 dom' hdom' v (by split at hv <;> [exact List.mem_of_mem_filter hv; exact hv])
  · intro c' hc'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    exact (filterConstraint_spec _ (hwf.2.2 c hc)).1

private theorem restrictLinkedComponent_domSet_subset (d : ℕ) (I : MultiSortedCSP)
    (x₀ a₀ x : ℕ) :
    (I.restrictLinkedComponent d x₀ a₀).domSet d x ⊆ I.domSet d x := by
  intro b hb
  simp only [MultiSortedCSP.domSet, Set.mem_ofPred_eq, MultiSortedCSP.restrictLinkedComponent,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx] at hb ⊢
  cases h : I.domains[x]? with
  | none =>
    simp only [h, Option.map_none, Option.getD_none, List.not_mem_nil] at hb
  | some dom =>
    simp only [h, Option.map_some, Option.getD_some, Nat.zero_add] at hb ⊢
    split at hb
    · exact List.mem_of_mem_filter hb
    · exact hb

private theorem restrictLinkedComponent_domSet_root {d : ℕ} {I : MultiSortedCSP}
    (hwf : I.WellFormed d) {x₀ : ℕ} (hx₀ : x₀ < I.numVars)
    {a₀ : Fin d} (ha₀ : a₀ ∈ I.domSet d x₀) :
    (I.restrictLinkedComponent d x₀ a₀.val).domSet d x₀ =
      {b : Fin d | (a₀, b) ∈ I.linkedRel d x₀} := by
  ext b
  rw [mem_domSet_restrictLinkedComponent_iff hwf x₀ a₀ hx₀ b]
  simp only [MultiSortedCSP.linkedRel, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hb, h⟩
    exact ⟨ha₀, hb, h ⟨[], rfl⟩⟩
  · rintro ⟨_, hb, h⟩
    exact ⟨hb, fun _ => h⟩

private theorem restrictLinkedComponent_solutionSet {d : ℕ} {I : MultiSortedCSP}
    (hwf : I.WellFormed d) {x₀ : ℕ} (hx₀ : x₀ < I.numVars)
    {a₀ : Fin d} (ha₀ : a₀ ∈ I.domSet d x₀) :
    (I.restrictLinkedComponent d x₀ a₀.val).solutionSet d =
      {σ ∈ I.solutionSet d | (a₀, σ ⟨x₀, hx₀⟩) ∈ I.linkedRel d x₀} := by
  ext σ
  constructor
  · rintro ⟨hdom, hcs⟩
    refine ⟨⟨fun x => restrictLinkedComponent_domSet_subset d I x₀ a₀.val x.val (hdom x),
      fun c hc => ?_⟩, ?_⟩
    · obtain ⟨hscope, hrel⟩ :=
        hcs (filterConstraint d (I.restrictLinkedComponent d x₀ a₀.val).domains c)
          (List.mem_map_of_mem hc)
      exact ⟨hscope, (((filterConstraint_spec _ (hwf.2.2 c hc)).2 _).mp hrel).1⟩
    · have hx₀_mem := hdom ⟨x₀, hx₀⟩
      rw [restrictLinkedComponent_domSet_root hwf hx₀ ha₀] at hx₀_mem
      exact hx₀_mem
  · rintro ⟨hσ, _, _, q, hq, haq⟩
    have hdom : ∀ y : Fin I.numVars,
        σ y ∈ (I.restrictLinkedComponent d x₀ a₀.val).domSet d y.val := by
      intro y
      refine (mem_domSet_restrictLinkedComponent_iff hwf x₀ a₀ y.isLt (σ y)).mpr
        ⟨hσ.1 y, fun ⟨p, hp⟩ => ?_⟩
      refine ⟨q ++ p, MultiSortedCSP.isPath_append_iff.mpr ⟨x₀, hq, hp⟩, ?_⟩
      exact mem_pathRel_append_iff.mpr
        ⟨σ ⟨x₀, hx₀⟩, haq, mem_pathRel_of_solution hσ hx₀ y.isLt hp⟩
    refine ⟨hdom, fun c' hc' => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨hscope, hrel⟩ := hσ.2 c hc
    exact ⟨hscope, ((filterConstraint_spec _ (hwf.2.2 c hc)).2 _).mpr
      ⟨hrel, fun i => hdom ⟨c.scope[i.val], hscope i⟩, fun _ _ hij => congrArg σ (Fin.ext hij)⟩⟩

private theorem restrictLinkedComponent_tuple_closed {d : ℕ} {I : MultiSortedCSP}
    (hwf : I.WellFormed d) (h1c : I.Is1Consistent d) (x₀ : ℕ) (a₀ : Fin d)
    {c : MultiConstraint} (hc : c ∈ I.constraints)
    {t : Fin c.scope.length → Fin d} (ht : t ∈ c.relSet d)
    (htouch : ∃ i : Fin c.scope.length,
      t i ∈ (I.restrictLinkedComponent d x₀ a₀.val).domSet d c.scope[i.val]) :
    t ∈ (filterConstraint d (I.restrictLinkedComponent d x₀ a₀.val).domains c).relSet d ∧
    ∀ j : Fin c.scope.length,
      t j ∈ (I.restrictLinkedComponent d x₀ a₀.val).domSet d c.scope[j.val] := by
  have hmem : ∀ j : Fin c.scope.length,
      t j ∈ (I.restrictLinkedComponent d x₀ a₀.val).domSet d c.scope[j.val] := by
    obtain ⟨i, hi⟩ := htouch
    have hi_lt : c.scope[i.val] < I.numVars := (hwf.2.2 c hc).1 _ (List.getElem_mem i.isLt)
    have hreach_i :=
      ((mem_domSet_restrictLinkedComponent_iff hwf x₀ a₀ hi_lt (t i)).mp hi).2
    intro j
    have hj_lt : c.scope[j.val] < I.numVars := (hwf.2.2 c hc).1 _ (List.getElem_mem j.isLt)
    refine (mem_domSet_restrictLinkedComponent_iff hwf x₀ a₀ hj_lt (t j)).mpr
      ⟨(h1c.1 c hc t ht).1 j, fun ⟨q, hq⟩ => ?_⟩
    obtain ⟨p, hp, hrel⟩ := hreach_i ⟨q ++ [⟨c, j.val, i.val⟩],
      MultiSortedCSP.isPath_append_iff.mpr
        ⟨c.scope[j.val], hq, c.scope[i.val], ⟨hc, ⟨j.isLt, rfl⟩, ⟨i.isLt, rfl⟩⟩, rfl⟩⟩
    refine ⟨p ++ [⟨c, i.val, j.val⟩], ?_, ?_⟩
    · exact MultiSortedCSP.isPath_append_iff.mpr
        ⟨c.scope[i.val], hp, c.scope[j.val], ⟨hc, ⟨i.isLt, rfl⟩, ⟨j.isLt, rfl⟩⟩, rfl⟩
    · exact mem_pathRel_append_iff.mpr
        ⟨t i, hrel, t j, ⟨i.isLt, j.isLt, t, ht, rfl, rfl⟩, rfl⟩
  exact ⟨((filterConstraint_spec (I.restrictLinkedComponent d x₀ a₀.val).domains
      (hwf.2.2 c hc)).2 t).mpr ⟨ht, hmem, (h1c.1 c hc t ht).2⟩, hmem⟩

private theorem restrictLinkedComponent_is1Consistent {d : ℕ} {I : MultiSortedCSP}
    (hwf : I.WellFormed d) (h1c : I.Is1Consistent d) (x₀ : ℕ) (a₀ : Fin d) :
    (I.restrictLinkedComponent d x₀ a₀.val).Is1Consistent d := by
  refine ⟨?_, ?_⟩
  · intro c' hc' t ht
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    exact (((filterConstraint_spec (I.restrictLinkedComponent d x₀ a₀.val).domains
      (hwf.2.2 c hc)).2 t).mp ht).2
  · intro c' hc' i a ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    have ha' : a ∈ I.domSet d c.scope[i.val] :=
      restrictLinkedComponent_domSet_subset d I x₀ a₀.val c.scope[i.val] ha
    obtain ⟨t, ht, hti⟩ := h1c.2 c hc i a ha'
    have hclosed := restrictLinkedComponent_tuple_closed hwf h1c x₀ a₀ hc ht ⟨i, hti.symm ▸ ha⟩
    exact ⟨t, hclosed.1, hti⟩

private theorem restrictLinkedComponent_pathRel_of_mem_domSet {d : ℕ} {I : MultiSortedCSP}
    (hwf : I.WellFormed d) (h1c : I.Is1Consistent d) (x₀ : ℕ) (a₀ : Fin d)
    {u v : ℕ} {q q₀ : List PathStep} (hq₀ : I.IsPath u v q₀)
    (hmatch : List.Forall₂
      (fun s' s => s' = ⟨filterConstraint d (I.restrictLinkedComponent d x₀ a₀.val).domains
        s.constraint, s.srcPos, s.dstPos⟩) q q₀)
    {a b : Fin d}
    (ha : a ∈ (I.restrictLinkedComponent d x₀ a₀.val).domSet d u)
    (hab : (a, b) ∈ pathRel d q₀) :
    (a, b) ∈ pathRel d q ∧ b ∈ (I.restrictLinkedComponent d x₀ a₀.val).domSet d v := by
  induction hmatch generalizing u a with
  | nil =>
    cases hq₀
    dsimp only [pathRel, Set.mem_ofPred_eq] at hab
    exact ⟨hab, hab ▸ ha⟩
  | cons hs _ ih =>
    subst hs
    rcases hq₀ with ⟨z, ⟨hc, ⟨hi, hsrc⟩, ⟨hj, hdst⟩⟩, hps₀⟩
    dsimp only [pathRel, stepRel, Set.mem_ofPred_eq] at hab
    rcases hab with ⟨c, ⟨_, _, t, ht, hti, htc⟩, hcb⟩
    obtain ⟨ht', hmem⟩ :=
      restrictLinkedComponent_tuple_closed hwf h1c x₀ a₀ hc ht ⟨⟨_, hi⟩, by rwa [hsrc, hti]⟩
    have hc_dom : c ∈ (I.restrictLinkedComponent d x₀ a₀.val).domSet d z := by
      rw [← htc, ← hdst]
      exact hmem ⟨_, hj⟩
    obtain ⟨hcb', hb_dom⟩ := ih hps₀ hc_dom hcb
    exact ⟨⟨c, ⟨hi, hj, t, ht', hti, htc⟩, hcb'⟩, hb_dom⟩

private theorem restrictLinkedComponent_linked_of_is1Consistent {d : ℕ} {I : MultiSortedCSP}
    (hwf : I.WellFormed d) (h1c : I.Is1Consistent d) (x₀ : ℕ) (a₀ : Fin d)
    {y : ℕ} (hy : y < I.numVars) (hreach : ∃ p, I.IsPath x₀ y p)
    {b₁ b₂ : Fin d}
    (hb₁ : b₁ ∈ (I.restrictLinkedComponent d x₀ a₀.val).domSet d y)
    (hb₂ : b₂ ∈ (I.restrictLinkedComponent d x₀ a₀.val).domSet d y) :
    (b₁, b₂) ∈ (I.restrictLinkedComponent d x₀ a₀.val).linkedRel d y := by
  let J := I.restrictLinkedComponent d x₀ a₀.val
  let mapStep (s : PathStep) : PathStep :=
    ⟨filterConstraint d J.domains s.constraint, s.srcPos, s.dstPos⟩
  have hmap : ∀ {u v : ℕ} {q₀ : List PathStep},
      I.IsPath u v q₀ → J.IsPath u v (q₀.map mapStep) := by
    intro u v q₀ hq₀
    induction q₀ generalizing u with
    | nil => exact hq₀
    | cons s qs ih =>
      rcases hq₀ with ⟨z, ⟨hc, hsrc, hdst⟩, hqs⟩
      exact ⟨z, ⟨List.mem_map_of_mem hc, hsrc, hdst⟩, ih hqs⟩
  obtain ⟨p₁, hp₁, hrel₁⟩ :=
    ((mem_domSet_restrictLinkedComponent_iff hwf x₀ a₀ hy b₁).mp hb₁).2 hreach
  obtain ⟨p₂, hp₂, hrel₂⟩ :=
    ((mem_domSet_restrictLinkedComponent_iff hwf x₀ a₀ hy b₂).mp hb₂).2 hreach
  let p₀ := reversePath p₁ ++ p₂
  have hp₀ : I.IsPath y y p₀ := MultiSortedCSP.isPath_append_iff.mpr ⟨x₀, hp₁.reverse, hp₂⟩
  have hrel₀ : (b₁, b₂) ∈ pathRel d p₀ :=
    mem_pathRel_append_iff.mpr ⟨a₀, mem_pathRel_reverse_iff.mpr hrel₁, hrel₂⟩
  have hmatch : List.Forall₂ (fun s' s => s' = mapStep s) (p₀.map mapStep) p₀ :=
    List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr fun _ _ => rfl)
  exact ⟨hb₁, hb₂, p₀.map mapStep, hmap hp₀,
    (restrictLinkedComponent_pathRel_of_mem_domSet hwf h1c x₀ a₀ hp₀ hmatch hb₁ hrel₀).1⟩

private theorem restrictLinkedComponent_isCycleConsistent {d : ℕ} {I : MultiSortedCSP}
    (hwf : I.WellFormed d) (hcc : I.IsCycleConsistent d) (x₀ : ℕ) (a₀ : Fin d) :
    (I.restrictLinkedComponent d x₀ a₀.val).IsCycleConsistent d := by
  refine ⟨restrictLinkedComponent_is1Consistent hwf hcc.1 x₀ a₀, fun x hx a ha p hp => ?_⟩
  have hlift : ∀ {u v : ℕ} {q : List PathStep},
      (I.restrictLinkedComponent d x₀ a₀.val).IsPath u v q →
      ∃ q₀, I.IsPath u v q₀ ∧
        List.Forall₂
          (fun s' s => s' = ⟨filterConstraint d (I.restrictLinkedComponent d x₀ a₀.val).domains
            s.constraint, s.srcPos, s.dstPos⟩) q q₀ := by
    intro u v q hq
    induction q generalizing u with
    | nil =>
      cases hq
      exact ⟨[], rfl, .nil⟩
    | cons s qs ih =>
      rcases s with ⟨sc, sp, dp⟩
      rcases hq with ⟨z, ⟨hc', hsrc, hdst⟩, hqs⟩
      obtain ⟨c, hc, hcEq⟩ := List.mem_map.mp hc'
      subst hcEq
      obtain ⟨q₀, hq₀, hmatch⟩ := ih hqs
      exact ⟨⟨c, sp, dp⟩ :: q₀, ⟨z, ⟨hc, hsrc, hdst⟩, hq₀⟩, .cons rfl hmatch⟩
  obtain ⟨p₀, hp₀, hmatch⟩ := hlift hp
  have haI : a ∈ I.domSet d x := restrictLinkedComponent_domSet_subset d I x₀ a₀.val x ha
  exact (restrictLinkedComponent_pathRel_of_mem_domSet hwf hcc.1 x₀ a₀ hp₀ hmatch ha
    (hcc.2 x hx a haI p₀ hp₀)).1

private theorem restrictLinkedComponent_hasPolymorphism {d : ℕ} {I : MultiSortedCSP}
    (hwf : I.WellFormed d) (hcc : I.IsCycleConsistent d)
    {x₀ : ℕ} (hx₀ : x₀ < I.numVars) {a₀ : Fin d} (ha₀ : a₀ ∈ I.domSet d x₀)
    {K : Type*} {f : (K → Fin d) → Fin d}
    (hidem : ∀ a : Fin d, f (fun _ => a) = a) (hpoly : I.HasPolymorphism d f) :
    (I.restrictLinkedComponent d x₀ a₀.val).HasPolymorphism d f := by
  let J := I.restrictLinkedComponent d x₀ a₀.val
  have hdom : ∀ y < I.numVars, ∀ b : K → Fin d,
      (∀ k, b k ∈ J.domSet d y) → f b ∈ J.domSet d y := by
    intro y hy b hb
    have hb' := fun k => (mem_domSet_restrictLinkedComponent_iff hwf x₀ a₀ hy (b k)).mp (hb k)
    refine (mem_domSet_restrictLinkedComponent_iff hwf x₀ a₀ hy (f b)).mpr
      ⟨hpoly.1 y hy b fun k => (hb' k).1, fun ⟨p₀, hp₀⟩ => ?_⟩
    simpa only [hidem a₀] using
      I.exists_pathRel_apply_of_isCycleConsistent hcc hx₀ hp₀ hpoly.2 (a := fun _ => a₀) (b := b)
        fun k => ⟨ha₀, (hb' k).2 ⟨p₀, hp₀⟩⟩
  refine ⟨hdom, fun c' hc' => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
  exact isPolymorphism_filterConstraint (hpoly.2 c hc) fun x hx => hdom x ((hwf.2.2 c hc).1 x hx)

/-! ### Internal proof-decomposition lemmas for canonical class representatives and polytime -/

private theorem computableInPolyTime_linkedClassReps (d : ℕ) :
    ComputableInPolyTime
      (fun p : MultiSortedCSP × ℕ => p.1.linkedClassReps d p.2)
      (encProd encMultiSortedCSP encUnary) (encList encUnary) := by
  polytime [MultiSortedCSP.linkedClassReps]

end Cslib.Complexity.FinCSP

/-! ### Public headline theorems -/

public section

namespace Cslib.Complexity.FinCSP

namespace MultiSortedCSP

/-- Exact canonical minimum-representative characterization of `I.linkedClassReps d x₀`:
`a ∈ I.linkedClassReps d x₀` iff `a < d`, `a ∈ I.domSet d x₀`, and no strictly smaller value
`b < a` is closed-path linked to `a` at `x₀`. -/
theorem mem_linkedClassReps_iff {d : ℕ} {I : MultiSortedCSP}
    (hcwf : ∀ c ∈ I.constraints, c.WellFormed d I.numVars) (x₀ a : ℕ) :
    a ∈ I.linkedClassReps d x₀ ↔
      ∃ ha : a < d, (⟨a, ha⟩ : Fin d) ∈ I.domSet d x₀ ∧
        ∀ b : Fin d, b.val < a → (⟨a, ha⟩, b) ∉ I.linkedRel d x₀ := by
  simp only [MultiSortedCSP.linkedClassReps, MultiSortedCSP.domSet, MultiSortedCSP.linkedRel,
    Set.mem_ofPred_eq, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    List.any_eq_true, List.any_eq_false, beq_iff_eq, exists_eq_right]
  constructor
  · rintro ⟨ha, hdom, hmin⟩
    refine ⟨ha, hdom, fun b hba ⟨_, hbdom, hp⟩ => ?_⟩
    exact hmin b.val hba ⟨hbdom, (mem_valReach_iff d I hcwf x₀ ⟨a, ha⟩ x₀ b).mpr hp⟩
  · rintro ⟨ha, hdom, hmin⟩
    refine ⟨ha, hdom, fun b hba ⟨hbdom, hreach⟩ => ?_⟩
    have hb : b < d := lt_trans hba ha
    exact hmin ⟨b, hb⟩ hba
      ⟨hdom, hbdom, (mem_valReach_iff d I hcwf x₀ ⟨a, ha⟩ x₀ ⟨b, hb⟩).mp hreach⟩

private theorem exists_linkedClassRep_of_mem_domSet {d : ℕ} {I : MultiSortedCSP}
    (hwf : I.WellFormed d) (x₀ : ℕ)
    {b : Fin d} (hb : b ∈ I.domSet d x₀) :
    ∃ r ∈ I.linkedClassReps d x₀, ∃ hr : r < d, (⟨r, hr⟩, b) ∈ I.linkedRel d x₀ := by
  classical
  have heq := linkedRel_equivalence d I x₀
  have hex : ∃ a : ℕ, ∃ ha : a < d, (⟨a, ha⟩, b) ∈ I.linkedRel d x₀ :=
    ⟨b.val, b.isLt, heq.refl ⟨b, hb⟩⟩
  let r := Nat.find hex
  obtain ⟨hr, hrb⟩ := Nat.find_spec hex
  refine ⟨r, (mem_linkedClassReps_iff hwf.2.2 x₀ r).mpr ⟨hr, hrb.1, ?_⟩, hr, hrb⟩
  intro c hcr hrc
  exact Nat.find_min hex hcr
    ⟨c.isLt, heq.trans (x := ⟨c, hrc.2.1⟩) (y := ⟨⟨r, hr⟩, hrb.1⟩) (z := ⟨b, hb⟩)
      (heq.symm hrc) hrb⟩

/-- **Correctness of linked-component restriction:** restricting a well-formed instance `I` at
`(x₀, a₀)` (`a₀ ∈ I.domSet d x₀`) preserves well-formedness, yields the exact subset of solutions
whose `x₀`-value is linked to `a₀`, makes each output domain a subset of its input domain
(`I.domSet d x₀` becomes the linkedness class of `a₀`), makes every `x₀`-reachable variable linked
when `I` is 1-consistent, and under cycle-consistency preserves cycle-consistency and every
idempotent polymorphism of arbitrary arity `K`. -/
theorem restrictLinkedComponent_spec (d : ℕ) (I : MultiSortedCSP)
    (hwf : I.WellFormed d) {x₀ : ℕ} (hx₀ : x₀ < I.numVars)
    {a₀ : Fin d} (ha₀ : a₀ ∈ I.domSet d x₀) :
    (I.restrictLinkedComponent d x₀ a₀.val).WellFormed d ∧
    (I.restrictLinkedComponent d x₀ a₀.val).solutionSet d =
      {σ ∈ I.solutionSet d | (a₀, σ ⟨x₀, hx₀⟩) ∈ I.linkedRel d x₀} ∧
    (∀ x < I.numVars, (I.restrictLinkedComponent d x₀ a₀.val).domSet d x ⊆ I.domSet d x) ∧
    (I.restrictLinkedComponent d x₀ a₀.val).domSet d x₀ =
      {b : Fin d | (a₀, b) ∈ I.linkedRel d x₀} ∧
    (I.Is1Consistent d →
      ∀ y < I.numVars, (∃ p, I.IsPath x₀ y p) →
        ∀ b₁ ∈ (I.restrictLinkedComponent d x₀ a₀.val).domSet d y,
        ∀ b₂ ∈ (I.restrictLinkedComponent d x₀ a₀.val).domSet d y,
          (b₁, b₂) ∈ (I.restrictLinkedComponent d x₀ a₀.val).linkedRel d y) ∧
    (I.IsCycleConsistent d → (I.restrictLinkedComponent d x₀ a₀.val).IsCycleConsistent d) ∧
    (I.IsCycleConsistent d → ∀ {K : Type*} {f : (K → Fin d) → Fin d},
      (∀ a : Fin d, f (fun _ => a) = a) → I.HasPolymorphism d f →
      (I.restrictLinkedComponent d x₀ a₀.val).HasPolymorphism d f) := by
  exact ⟨restrictLinkedComponent_wellFormed hwf x₀ a₀.val,
    restrictLinkedComponent_solutionSet hwf hx₀ ha₀,
    fun x _ => restrictLinkedComponent_domSet_subset d I x₀ a₀.val x,
    restrictLinkedComponent_domSet_root hwf hx₀ ha₀,
    fun h1c y hy hreach b₁ hb₁ b₂ hb₂ =>
      restrictLinkedComponent_linked_of_is1Consistent hwf h1c x₀ a₀ hy hreach hb₁ hb₂,
    fun hcc => restrictLinkedComponent_isCycleConsistent hwf hcc x₀ a₀,
    fun hcc _ _ hidem hpoly =>
      restrictLinkedComponent_hasPolymorphism hwf hcc hx₀ ha₀ hidem hpoly⟩

/-- **Correctness of linked-component splitting:** `I.linkedClassReps d x₀` enumerates distinct
canonical minimum representatives of `I.linkedRel d x₀` classes in `I.domSet d x₀`, every split
subinstance preserves well-formedness, domain inclusion, output linkedness on `x₀`-reachable
variables (when `I` is 1-consistent), and (when `I` is cycle-consistent) cycle-consistency and
arbitrary-arity idempotent polymorphisms, the subinstances partition `I.solutionSet d` uniquely
(`∃!`) and preserve satisfiability, and whenever `I` is unlinked at `x₀` the split produces at
least two subinstances each strictly shrinking `I.domSet d x₀`. -/
theorem splitLinkedComponents_spec (d : ℕ) (I : MultiSortedCSP)
    (hwf : I.WellFormed d) {x₀ : ℕ} (hx₀ : x₀ < I.numVars) :
    (I.linkedClassReps d x₀).Nodup ∧
    (∀ a : ℕ, a ∈ I.linkedClassReps d x₀ ↔
      ∃ ha : a < d, (⟨a, ha⟩ : Fin d) ∈ I.domSet d x₀ ∧
        ∀ b : Fin d, b.val < a → (⟨a, ha⟩, b) ∉ I.linkedRel d x₀) ∧
    (∀ J ∈ I.splitLinkedComponents d x₀,
      J.WellFormed d ∧
      (∀ x < I.numVars, J.domSet d x ⊆ I.domSet d x) ∧
      (I.Is1Consistent d →
        ∀ y < I.numVars, (∃ p, I.IsPath x₀ y p) →
          ∀ b₁ ∈ J.domSet d y, ∀ b₂ ∈ J.domSet d y, (b₁, b₂) ∈ J.linkedRel d y) ∧
      (I.IsCycleConsistent d → J.IsCycleConsistent d) ∧
      (I.IsCycleConsistent d → ∀ {K : Type*} {f : (K → Fin d) → Fin d},
        (∀ a : Fin d, f (fun _ => a) = a) → I.HasPolymorphism d f → J.HasPolymorphism d f)) ∧
    (∀ σ : Fin I.numVars → Fin d,
      σ ∈ I.solutionSet d ↔
        ∃! a, a ∈ I.linkedClassReps d x₀ ∧ σ ∈ (I.restrictLinkedComponent d x₀ a).solutionSet d) ∧
    ((I.solutionSet d).Nonempty ↔
      ∃ J ∈ I.splitLinkedComponents d x₀, (J.solutionSet d).Nonempty) ∧
    ((∃ a ∈ I.domSet d x₀, ∃ b ∈ I.domSet d x₀, (a, b) ∉ I.linkedRel d x₀) →
      2 ≤ (I.splitLinkedComponents d x₀).length ∧
      ∀ J ∈ I.splitLinkedComponents d x₀, J.domSet d x₀ ⊂ I.domSet d x₀) := by
  have hreps := mem_linkedClassReps_iff hwf.2.2 x₀
  have heq := linkedRel_equivalence d I x₀
  have hsol : ∀ σ : Fin I.numVars → Fin d,
      σ ∈ I.solutionSet d ↔
        ∃! a, a ∈ I.linkedClassReps d x₀ ∧
          σ ∈ (I.restrictLinkedComponent d x₀ a).solutionSet d := fun σ => by
    refine ⟨fun hσ => ?_, fun ⟨a, ⟨ha, hσa⟩, _⟩ =>
      ((restrictLinkedComponent_solutionSet hwf hx₀ ((hreps a).mp ha).2.1) ▸ hσa).1⟩
    obtain ⟨r, hr, hrd, hrel⟩ := exists_linkedClassRep_of_mem_domSet hwf x₀ (hσ.1 ⟨x₀, hx₀⟩)
    obtain ⟨_, hrdom, hrmin⟩ := (hreps r).mp hr
    refine ⟨r, ⟨hr, (restrictLinkedComponent_solutionSet hwf hx₀ hrdom).symm ▸ ⟨hσ, hrel⟩⟩,
      fun a ⟨ha, hσa⟩ => ?_⟩
    obtain ⟨had, hadom, hamin⟩ := (hreps a).mp ha
    have har : (⟨a, had⟩, ⟨r, hrd⟩) ∈ I.linkedRel d x₀ :=
      heq.trans (x := ⟨⟨a, had⟩, hadom⟩) (y := ⟨σ ⟨x₀, hx₀⟩, hrel.2.1⟩) (z := ⟨⟨r, hrd⟩, hrdom⟩)
        ((restrictLinkedComponent_solutionSet hwf hx₀ hadom) ▸ hσa).2 (heq.symm hrel)
    rcases lt_trichotomy a r with hlt | rfl | hgt
    · exact (hrmin ⟨a, had⟩ hlt
        (heq.symm (x := ⟨⟨a, had⟩, hadom⟩) (y := ⟨⟨r, hrd⟩, hrdom⟩) har)).elim
    · rfl
    · exact (hamin ⟨r, hrd⟩ hgt har).elim
  refine ⟨List.nodup_range.filter _, hreps, ?_, hsol, ?_, ?_⟩
  · intro J hJ
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hJ
    have hspec := restrictLinkedComponent_spec d I hwf hx₀ ((hreps a).mp ha).2.1
    exact ⟨hspec.1, hspec.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2⟩
  · refine ⟨fun ⟨σ, hσ⟩ => ?_, fun ⟨J, hJ, σ, hσ⟩ => ?_⟩
    · obtain ⟨a, ⟨ha, hσa⟩, _⟩ := (hsol σ).mp hσ
      exact ⟨I.restrictLinkedComponent d x₀ a, List.mem_map_of_mem ha, σ, hσa⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hJ
      exact ⟨σ, ((restrictLinkedComponent_solutionSet hwf hx₀ ((hreps a).mp ha).2.1) ▸ hσ).1⟩
  · rintro ⟨a, ha, b, hb, hnab⟩
    obtain ⟨r₁, hr₁, hr₁d, hr₁a⟩ := exists_linkedClassRep_of_mem_domSet hwf x₀ ha
    obtain ⟨r₂, hr₂, hr₂d, hr₂b⟩ := exists_linkedClassRep_of_mem_domSet hwf x₀ hb
    have hne : r₁ ≠ r₂ := fun h => hnab <|
      heq.trans (x := ⟨a, ha⟩) (y := ⟨⟨r₁, hr₁d⟩, hr₁a.1⟩) (z := ⟨b, hb⟩)
        (heq.symm hr₁a) (h ▸ hr₂b)
    refine ⟨?_, fun J hJ => ?_⟩
    · rw [splitLinkedComponents, List.length_map]
      match h : I.linkedClassReps d x₀ with
      | [] => exact (List.not_mem_nil (h ▸ hr₁)).elim
      | [_] => exact (hne ((List.mem_singleton.mp (h ▸ hr₁)).trans
          (List.mem_singleton.mp (h ▸ hr₂)).symm)).elim
      | _ :: _ :: l => exact Nat.le_add_left 2 l.length
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hJ
      obtain ⟨hrd, hrdom, _⟩ := (hreps r).mp hr
      rw [restrictLinkedComponent_domSet_root hwf hx₀ hrdom]
      refine Set.ssubset_iff_subset_ne.mpr ⟨fun _ hx => hx.2.1, fun hEq => hnab ?_⟩
      exact heq.trans (x := ⟨a, ha⟩) (y := ⟨⟨r, hrd⟩, hrdom⟩) (z := ⟨b, hb⟩)
        (heq.symm ((Set.ext_iff.mp hEq a).mpr ha)) ((Set.ext_iff.mp hEq b).mpr hb)

/-- **Native polynomial-time linked-component restriction:** for every fixed domain size `d : ℕ`,
`MultiSortedCSP.restrictLinkedComponent d` is computable in deterministic multi-tape polynomial
time under `encMultiSortedCSP` and unary indices. -/
theorem computableInPolyTime_restrictLinkedComponent (d : ℕ) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (MultiSortedCSP × ℕ) × ℕ => p.1.1.restrictLinkedComponent d p.1.2 p.2)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd encMultiSortedCSP Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encUnary)
      encMultiSortedCSP := by
  polytime [MultiSortedCSP.restrictLinkedComponent]

attribute [fun_prop] computableInPolyTime_restrictLinkedComponent

/-- **Native polynomial-time linked-component splitting:** for every fixed domain size `d : ℕ`,
`MultiSortedCSP.splitLinkedComponents d` is computable in deterministic multi-tape polynomial
time under `encMultiSortedCSP` and unary variable index. -/
theorem computableInPolyTime_splitLinkedComponents (d : ℕ) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : MultiSortedCSP × ℕ => p.1.splitLinkedComponents d p.2)
      (Turing.MultiTapeTM.encProd encMultiSortedCSP Turing.MultiTapeTM.encUnary)
      (Turing.MultiTapeTM.encList encMultiSortedCSP) := by
  have := computableInPolyTime_linkedClassReps d
  polytime [MultiSortedCSP.splitLinkedComponents]

attribute [fun_prop] computableInPolyTime_splitLinkedComponents

end MultiSortedCSP

/-! ### Inline boundary witnesses -/

-- Unlinked 2-component instance splits into 2 strictly smaller subinstances.
private example :
    let unlinkedEq : MultiSortedCSP :=
      ⟨2, [[0, 1], [0, 1]], [⟨[0, 1], [[0, 0], [1, 1]]⟩]⟩
    unlinkedEq.linkedClassReps 2 0 = [0, 1] ∧
    (unlinkedEq.splitLinkedComponents 2 0).length = 2 ∧
    (unlinkedEq.splitLinkedComponents 2 0).map MultiSortedCSP.domains =
      [[[0], [0]], [[1], [1]]] ∧
    ((unlinkedEq.splitLinkedComponents 2 0).map fun J =>
      J.constraints.map MultiConstraint.tuples) = [[[[0, 0]]], [[[1, 1]]]] := by
  decide

-- Linked instance (0 and 1 connected via shared value 0 at variable 1) returns 1 subinstance.
private example :
    let linkedInst : MultiSortedCSP :=
      ⟨2, [[0, 1], [0, 1]], [⟨[0, 1], [[0, 0], [1, 0], [1, 1]]⟩]⟩
    linkedInst.linkedClassReps 2 0 = [0] ∧
    (linkedInst.splitLinkedComponents 2 0).length = 1 ∧
    (linkedInst.splitLinkedComponents 2 0).map MultiSortedCSP.domains =
      [[[0, 1], [0, 1]]] := by
  decide

-- Disconnected variable 2 is preserved unchanged when splitting at variable 0.
private example :
    let disconnInst : MultiSortedCSP :=
      ⟨3, [[0, 1], [0, 1], [0, 1]], [⟨[0, 1], [[0, 0], [1, 1]]⟩]⟩
    varReach disconnInst 0 = [0, 1] ∧
    (disconnInst.splitLinkedComponents 2 0).map MultiSortedCSP.domains =
      [[[0], [0], [0, 1]], [[1], [1], [0, 1]]] := by
  decide

-- Non-1-consistent repeated-scope instance: off-diagonal tuple `[0, 1]` links 0 and 1 in the
-- input so representatives are `[0, 2]`, while `filterConstraint` drops `[0, 1]` in the output
-- (leaving `[0, 1]` unlinked without `I.Is1Consistent d`).
private example :
    let non1c : MultiSortedCSP := ⟨1, [[0, 1, 2]], [⟨[0, 0], [[0, 1]]⟩]⟩
    non1c.linkedClassReps 3 0 = [0, 2] ∧
    (non1c.restrictLinkedComponent 3 0 0).domains = [[0, 1]] ∧
    ((non1c.restrictLinkedComponent 3 0 0).constraints.map fun c => (c.scope, c.tuples)) =
      [([0, 0], [])] := by
  decide

-- Nullary empty and nonempty constraints are preserved cleanly without domain corruption.
private example :
    let nullEmpty : MultiSortedCSP := ⟨1, [[0, 1]], [⟨[], []⟩]⟩
    let nullUnit : MultiSortedCSP := ⟨1, [[0, 1]], [⟨[], [[]]⟩]⟩
    nullEmpty.linkedClassReps 2 0 = [0, 1] ∧
    ((nullEmpty.restrictLinkedComponent 2 0 0).constraints.map fun c => (c.scope, c.tuples)) =
      [([], [])] ∧
    nullUnit.linkedClassReps 2 0 = [0, 1] ∧
    ((nullUnit.restrictLinkedComponent 2 0 0).constraints.map fun c => (c.scope, c.tuples)) =
      [([], [[]])] := by
  decide

-- Empty domain at x₀ yields no representatives and no subinstances.
private example :
    let emptyDom : MultiSortedCSP := ⟨2, [[], [0, 1]], [⟨[0, 1], []⟩]⟩
    emptyDom.linkedClassReps 2 0 = [] ∧
    emptyDom.splitLinkedComponents 2 0 = [] := by
  decide

-- Degenerate domain size d = 0 yields no representatives and no subinstances.
private example :
    let zeroDom : MultiSortedCSP := ⟨1, [[]], []⟩
    zeroDom.linkedClassReps 0 0 = [] ∧
    zeroDom.splitLinkedComponents 0 0 = [] := by
  decide

end Cslib.Complexity.FinCSP

end
