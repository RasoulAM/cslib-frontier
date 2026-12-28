/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.MultiSorted
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic

/-!
# Covering morphisms, acyclic 1-consistency, and component decomposition for multi-sorted CSPs

This module develops three structural tools for multi-sorted finite-domain constraint satisfaction
instances (`MultiSortedCSP`):

1. **Covering morphisms** (`MultiSortedCSP.IsCovering` and `MultiSortedCSP.isCovering_spec`):
   maps `φ : Fin I.numVars → Fin J.numVars` preserving variable subdomains and lifting each
   constraint of `I` onto an equal-arity constraint of `J` with the same semantic relation. Without
   any well-formedness hypothesis, coverings pull back solutions, 1-consistency, cycle-consistency,
   and polymorphisms of arbitrary arity `K`, push forward valid constraint paths with exact
   `pathRel` preservation, and push forward closed-path linkedness (`linkedRel`).
2. **Acyclic 1-consistency** (`MultiSortedCSP.incidenceGraph` and
   `MultiSortedCSP.acyclic_is1Consistent_spec`): when the bipartite variable–constraint incidence
   graph of a well-formed, locally nonempty, 1-consistent instance `I` is acyclic, every single
   variable-value pair `(x₀, a₀)` with `a₀ ∈ I.domSet d x₀.val` extends to a global solution
   `σ ∈ I.solutionSet d` with `σ x₀ = a₀`. Consequently `I` is satisfiable (including when
   `I.numVars = 0` or nullary/repeated-scope constraints occur) and cycle-consistent.
3. **Variable-restriction component decomposition** (`MultiSortedCSP.restrictVars` and
   `MultiSortedCSP.restrictVars_component_spec`): restricting `I` to the two sides `(vars₁, vars₂)`
   of a constraint-separating variable partition produces two well-formed covering subinstances
   whose solutions glue uniquely into solutions of `I`, and decomposes satisfiability,
   1-consistency, cycle-consistency, arbitrary-arity polymorphisms, and closed-path linkedness
   exactly across the two components.

This is an independent formalization referencing
[Barto, Krokhin, and Willard][BartoKrokhinWillard2017] as background survey context on algebraic
CSPs and consistency.

## Main definitions

* `Cslib.Complexity.FinCSP.MultiSortedCSP.IsCovering`: covering morphism between multi-sorted CSP
  instances preserving domains and constraint relations.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.incidenceGraph`: bipartite variable–constraint simple
  graph of a multi-sorted CSP instance.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.restrictVars`: subinstance induced on an ordered list of
  variables, retaining all constraints whose scopes lie in the list (including nullary constraints).

## Main results

* `Cslib.Complexity.FinCSP.MultiSortedCSP.isCovering_spec`: solution pullback, path pushforward,
  1-consistency pullback, cycle-consistency pullback, arbitrary-arity polymorphism pullback, and
  linkedness pushforward for covering morphisms.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.acyclic_is1Consistent_spec`: satisfiability, global
  1-consistency (solution extension from any valid `(x₀, a₀)`), and cycle-consistency for
  well-formed, locally nonempty, 1-consistent instances with acyclic incidence graphs.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.restrictVars_component_spec`: well-formedness, covering
  maps, unique solution gluing, and exact decomposition of satisfiability, 1-consistency,
  cycle-consistency, arbitrary-arity polymorphisms, and closed-path linkedness across a
  constraint-separating variable partition.

## References

* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017] (background survey on algebraic CSPs and consistency).
-/

public section

namespace Cslib.Complexity.FinCSP

/-- A covering morphism `φ : Fin I.numVars → Fin J.numVars` from `I` to `J` over domain size `d`:
each variable `x` of `I` has the same subdomain as `φ x` in `J`, and every constraint `c` of `I`
corresponds to an equal-arity constraint `c'` of `J` whose scope is the `φ`-image of `c.scope` and
whose semantic relation matches `c.relSet d` up to `Fin.cast`. -/
@[expose] def MultiSortedCSP.IsCovering (d : ℕ) (I J : MultiSortedCSP)
    (φ : Fin I.numVars → Fin J.numVars) : Prop :=
  (∀ x : Fin I.numVars, I.domSet d x.val = J.domSet d (φ x).val) ∧
  (∀ c ∈ I.constraints, ∃ c' ∈ J.constraints, ∃ hlen : c'.scope.length = c.scope.length,
    (∀ i : Fin c.scope.length, ∃ hx : c.scope[i.val] < I.numVars,
      (φ ⟨c.scope[i.val], hx⟩).val = c'.scope[i.val]'(hlen.symm ▸ i.isLt)) ∧
    (∀ t : Fin c.scope.length → Fin d,
      t ∈ c.relSet d ↔ (fun i : Fin c'.scope.length => t (i.cast hlen)) ∈ c'.relSet d))

/-- Bipartite variable–constraint incidence graph of `I` on
`Fin I.numVars ⊕ Fin I.constraints.length`: variable `x` is adjacent to constraint index `k` iff
`x.val ∈ I.constraints[k].scope`. -/
@[expose] def MultiSortedCSP.incidenceGraph (I : MultiSortedCSP) :
    SimpleGraph (Fin I.numVars ⊕ Fin I.constraints.length) where
  Adj u v :=
    match u, v with
    | .inl x, .inr k => x.val ∈ I.constraints[k].scope
    | .inr k, .inl x => x.val ∈ I.constraints[k].scope
    | _, _ => False
  symm := ⟨by rintro (x | k) (y | l) h <;> exact h⟩
  loopless := ⟨by rintro (x | k) h <;> exact h⟩

/-- Restriction of `I` to the ordered variable list `vars`: `numVars := vars.length` definitionally,
domains are projected via `I.domains.getD x []`, and every constraint whose entire scope lies in
`vars` (including nullary constraints with `c.scope = []`) is kept with scope reindexed via
`vars.idxOf` and identical tuple table. -/
@[expose] def MultiSortedCSP.restrictVars (I : MultiSortedCSP) (vars : List ℕ) : MultiSortedCSP :=
  { numVars := vars.length
    domains := vars.map (fun x => I.domains.getD x [])
    constraints :=
      (I.constraints.filter fun c => c.scope.all (fun x => vars.contains x)).map fun c =>
        ⟨c.scope.map vars.idxOf, c.tuples⟩ }

/-! ### Section 1: Covering morphisms -/

private theorem isCovering_pushStep {d : ℕ} {I J : MultiSortedCSP}
    {φ : Fin I.numVars → Fin J.numVars} (hcov : I.IsCovering d J φ)
    {s : PathStep} {x : Fin I.numVars} {z : ℕ} (hs : I.ValidStep s x.val z) :
    ∃ (hz : z < I.numVars) (s' : PathStep),
      J.ValidStep s' (φ x).val (φ ⟨z, hz⟩).val ∧ stepRel d s' = stepRel d s := by
  rcases hs with ⟨hc, ⟨hi, hsrc⟩, ⟨hj, hdst⟩⟩
  obtain ⟨c', hc', hlen, hmap, hrel⟩ := hcov.2 s.constraint hc
  obtain ⟨hx', hφx⟩ := hmap ⟨s.srcPos, hi⟩
  obtain ⟨hz', hφz⟩ := hmap ⟨s.dstPos, hj⟩
  have hz : z < I.numVars := hdst ▸ hz'
  refine ⟨hz, ⟨c', s.srcPos, s.dstPos⟩, ⟨hc', ?_, ?_⟩, ?_⟩
  · refine ⟨hlen.symm ▸ hi, ?_⟩
    rw [← hφx]
    exact congrArg (fun v => (φ v).val) (Fin.ext hsrc)
  · refine ⟨hlen.symm ▸ hj, ?_⟩
    rw [← hφz]
    exact congrArg (fun v => (φ v).val) (Fin.ext hdst)
  · ext p
    constructor
    · rintro ⟨_, _, t', ht', h1, h2⟩
      exact ⟨hi, hj, fun i => t' (i.cast hlen.symm), (hrel _).mpr ht', h1, h2⟩
    · rintro ⟨hi', hj', t, ht, h1, h2⟩
      exact ⟨hlen.symm ▸ hi', hlen.symm ▸ hj', fun i => t (i.cast hlen), (hrel t).mp ht, h1, h2⟩

private theorem isCovering_pushPath {d : ℕ} {I J : MultiSortedCSP}
    {φ : Fin I.numVars → Fin J.numVars} (hcov : I.IsCovering d J φ)
    {x y : Fin I.numVars} {p : List PathStep} (hp : I.IsPath x.val y.val p) :
    ∃ p', J.IsPath (φ x).val (φ y).val p' ∧ pathRel d p' = pathRel d p := by
  induction p generalizing x with
  | nil =>
    exact ⟨[], congrArg (fun v => (φ v).val) (Fin.ext hp), rfl⟩
  | cons s ps ih =>
    rcases hp with ⟨z, hs, hps⟩
    obtain ⟨hz, s', hs', hstepRel⟩ := isCovering_pushStep hcov hs
    obtain ⟨ps', hps', hpathRel⟩ := ih (x := ⟨z, hz⟩) hps
    refine ⟨s' :: ps', ⟨(φ ⟨z, hz⟩).val, hs', hps'⟩, ?_⟩
    simp only [pathRel, hstepRel, hpathRel]

private theorem isCovering_pullback_is1Consistent {d : ℕ} {I J : MultiSortedCSP}
    {φ : Fin I.numVars → Fin J.numVars} (hcov : I.IsCovering d J φ)
    (hJ : J.Is1Consistent d) :
    I.Is1Consistent d := by
  obtain ⟨hdom, hconstr⟩ := hcov
  obtain ⟨hJdomEq, hJext⟩ := hJ
  refine ⟨fun c hc t ht => ?_, fun c hc i a ha => ?_⟩
  · obtain ⟨c', hc', hlen, hscope, hrel⟩ := hconstr c hc
    obtain ⟨hdom', heq'⟩ := hJdomEq c' hc' (fun k => t (k.cast hlen)) ((hrel t).mp ht)
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · obtain ⟨hx, hφi⟩ := hscope i
      rw [hdom ⟨c.scope[i.val], hx⟩, hφi]
      exact hdom' (i.cast hlen.symm)
    · obtain ⟨hxi, hφi⟩ := hscope i
      obtain ⟨hxj, hφj⟩ := hscope j
      exact heq' (i.cast hlen.symm) (j.cast hlen.symm)
        (hφi.symm.trans ((congrArg (fun v => (φ v).val) (Fin.ext hij)).trans hφj))
  · obtain ⟨c', hc', hlen, hscope, hrel⟩ := hconstr c hc
    obtain ⟨hx, hφi⟩ := hscope i
    have ha' : a ∈ J.domSet d c'.scope[(i.cast hlen.symm).val] := by
      rwa [hdom ⟨c.scope[i.val], hx⟩, hφi] at ha
    obtain ⟨t', ht', ht'i⟩ := hJext c' hc' (i.cast hlen.symm) a ha'
    exact ⟨fun k => t' (k.cast hlen.symm), (hrel _).mpr ht', ht'i⟩

namespace MultiSortedCSP

/-- **Covering-morphism specification:** any covering `φ : Fin I.numVars → Fin J.numVars` pulls
back solutions, 1-consistency, cycle-consistency, and polymorphisms of arbitrary arity `K`, pushes
forward valid constraint paths with exact `pathRel` equality, and pushes forward closed-path
linkedness. -/
theorem isCovering_spec {d : ℕ} {I J : MultiSortedCSP}
    {φ : Fin I.numVars → Fin J.numVars} (hcov : I.IsCovering d J φ) :
    (∀ σ ∈ J.solutionSet d, (σ ∘ φ) ∈ I.solutionSet d) ∧
    (∀ {x y : Fin I.numVars} {p : List PathStep}, I.IsPath x.val y.val p →
      ∃ p', J.IsPath (φ x).val (φ y).val p' ∧ pathRel d p' = pathRel d p) ∧
    (J.Is1Consistent d → I.Is1Consistent d) ∧
    (J.IsCycleConsistent d → I.IsCycleConsistent d) ∧
    (∀ {K : Type*} {f : (K → Fin d) → Fin d},
      J.HasPolymorphism d f → I.HasPolymorphism d f) ∧
    (∀ x : Fin I.numVars, I.linkedRel d x.val ⊆ J.linkedRel d (φ x).val) := by
  refine ⟨?_, fun hp => isCovering_pushPath hcov hp, isCovering_pullback_is1Consistent hcov,
    ?_, ?_, ?_⟩
  · intro σ hσ
    refine ⟨fun x => (hcov.1 x).symm ▸ hσ.1 (φ x), fun c hc => ?_⟩
    obtain ⟨c', hc', hlen, hmap, hrel⟩ := hcov.2 c hc
    obtain ⟨hscope', ht'⟩ := hσ.2 c' hc'
    choose hscope heq using hmap
    refine ⟨hscope, (hrel _).mpr ?_⟩
    have hfun : (fun i : Fin c'.scope.length =>
        (σ ∘ φ) ⟨c.scope[(i.cast hlen).val], hscope (i.cast hlen)⟩) =
        fun i : Fin c'.scope.length => σ ⟨c'.scope[i.val], hscope' i⟩ :=
      funext fun i => congrArg σ (Fin.ext (heq (i.cast hlen)))
    exact hfun ▸ ht'
  · intro hJ
    refine ⟨isCovering_pullback_is1Consistent hcov hJ.1, fun x hx a ha p hp => ?_⟩
    obtain ⟨p', hp', hrel⟩ := isCovering_pushPath hcov (x := ⟨x, hx⟩) (y := ⟨x, hx⟩) hp
    exact hrel ▸ hJ.2 (φ ⟨x, hx⟩).val (φ ⟨x, hx⟩).isLt a (hcov.1 ⟨x, hx⟩ ▸ ha) p' hp'
  · intro K f hpoly
    refine ⟨fun x hx a ha => ?_, fun c hc => ?_⟩
    · have hdom : I.domSet d x = J.domSet d (φ ⟨x, hx⟩).val := hcov.1 ⟨x, hx⟩
      rw [hdom] at ha ⊢
      exact hpoly.1 (φ ⟨x, hx⟩).val (φ ⟨x, hx⟩).isLt a ha
    · obtain ⟨c', hc', hlen, _, hrel⟩ := hcov.2 c hc
      rw [show c.relSet d = {t | t ∘ Fin.cast hlen ∈ c'.relSet d} from Set.ext hrel]
      exact (hpoly.2 c' hc').substitute (Fin.cast hlen)
  · rintro x q ⟨hq1, hq2, p, hp, hrel⟩
    obtain ⟨p', hp', hpathRel⟩ := isCovering_pushPath hcov (x := x) (y := x) hp
    exact ⟨hcov.1 x ▸ hq1, hcov.1 x ▸ hq2, p', hp', hpathRel.symm ▸ hrel⟩

end MultiSortedCSP

/-! ### Section 2: Acyclic 1-consistent instances -/

private theorem isLocallyNonempty_domSet_nonempty {d : ℕ} {I : MultiSortedCSP}
    (hwf : I.WellFormed d) (hne : I.isLocallyNonempty = true) (x : Fin I.numVars) :
    (I.domSet d x.val).Nonempty := by
  have hx : x.val < I.domains.length := hwf.1.symm ▸ x.isLt
  have hmem : I.domains[x.val] ∈ I.domains := List.getElem_mem hx
  simp only [MultiSortedCSP.isLocallyNonempty, Bool.and_eq_true, List.all_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff] at hne
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (hne.1 _ hmem)
  exact ⟨⟨v, hwf.2.1 _ hmem v hv⟩, (MultiSortedCSP.mem_domSet_iff_of_lt hx).mpr hv⟩

private theorem isLocallyNonempty_nullary_satisfied {d : ℕ} {I : MultiSortedCSP}
    (hwf : I.WellFormed d) (hne : I.isLocallyNonempty = true)
    {c : MultiConstraint} (hc : c ∈ I.constraints) (hscope : c.scope = [])
    (σ : Fin I.numVars → Fin d) :
    ∃ hlt : ∀ i : Fin c.scope.length, c.scope[i.val] < I.numVars,
      (fun i : Fin c.scope.length => σ ⟨c.scope[i.val], hlt i⟩) ∈ c.relSet d := by
  simp only [MultiSortedCSP.isLocallyNonempty, Bool.and_eq_true, List.all_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff] at hne
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil c.tuples (hne.2 c hc)
  have htlen : t.length = 0 :=
    ((hwf.2.2 c hc).2 t ht).1.trans (congrArg List.length hscope)
  have hnil : [] ∈ c.tuples := List.eq_nil_of_length_eq_zero htlen ▸ ht
  cases c with
  | mk scope tuples =>
    cases hscope
    exact ⟨fun i => Fin.elim0 i, hnil⟩

private theorem acyclic_component_extend {d : ℕ} {I : MultiSortedCSP}
    (hwf : I.WellFormed d) (h1c : I.Is1Consistent d) (hacyc : I.incidenceGraph.IsAcyclic)
    (comp : I.incidenceGraph.ConnectedComponent)
    (r : Fin I.numVars) (hr : .inl r ∈ comp) (a₀ : Fin d) (ha₀ : a₀ ∈ I.domSet d r.val) :
    ∃ σ : Fin I.numVars → Fin d,
      σ r = a₀ ∧
      (∀ x : Fin I.numVars, .inl x ∈ comp → σ x ∈ I.domSet d x.val) ∧
      (∀ k : Fin I.constraints.length, .inr k ∈ comp →
        ∃ hscope : ∀ i : Fin I.constraints[k].scope.length,
          I.constraints[k].scope[i.val] < I.numVars,
          (fun i => σ ⟨I.constraints[k].scope[i.val], hscope i⟩) ∈
            I.constraints[k].relSet d) := by
  classical
  have hscope (k : Fin I.constraints.length) (i : Fin I.constraints[k].scope.length) :
      I.constraints[k].scope[i.val] < I.numVars :=
    (hwf.2.2 I.constraints[k] (List.getElem_mem k.isLt)).1 _ (List.getElem_mem i.isLt)
  let hT : comp.toSimpleGraph.IsTree := hacyc.isTree_connectedComponent comp
  let root : comp := ⟨.inl r, hr⟩
  let Data : Fin I.numVars ⊕ Fin I.constraints.length → Type :=
    Sum.elim (fun x => ↥(I.domSet d x.val)) (fun k => ↥(I.constraints[k].relSet d))
  let step : ∀ (u v : comp), I.incidenceGraph.Adj u.val v.val → Data v.val → Data u.val
    | ⟨.inl x, _⟩, ⟨.inr k, _⟩, hadj, t =>
      let i : Fin I.constraints[k].scope.length :=
        ⟨I.constraints[k].scope.idxOf x.val, List.idxOf_lt_length_iff.mpr hadj⟩
      ⟨t.val i, congrArg (I.domSet d) (List.getElem_idxOf i.isLt) ▸
        (h1c.1 _ (List.getElem_mem k.isLt) t.val t.property).1 i⟩
    | ⟨.inr k, _⟩, ⟨.inl x, _⟩, hadj, a =>
      let i₀ : Fin I.constraints[k].scope.length :=
        ⟨I.constraints[k].scope.idxOf x.val, List.idxOf_lt_length_iff.mpr hadj⟩
      let hex := h1c.2 _ (List.getElem_mem k.isLt) i₀ a.val
        (congrArg (I.domSet d) (List.getElem_idxOf i₀.isLt).symm ▸ a.property)
      ⟨hex.choose, hex.choose_spec.1⟩
    | ⟨.inl _, _⟩, ⟨.inl _, _⟩, hadj, _ => hadj.elim
    | ⟨.inr _, _⟩, ⟨.inr _, _⟩, hadj, _ => hadj.elim
  let assign : (u : comp) → Data u.val :=
    (measure fun u : comp => (hT.pathTo root u).length).wf.fix fun u ih =>
      if hu : u = root then hu ▸ (⟨a₀, ha₀⟩ : Data root.val)
      else step u (hT.parent root u) (hT.adj_parent root hu)
        (ih (hT.parent root u) (Nat.lt_of_succ_le (hT.length_pathTo_parent root hu).le))
  have hassign_par {u v : comp} (hne : u ≠ root) (hpar : hT.parent root u = v)
      (hadj : I.incidenceGraph.Adj u.val v.val) : assign u = step u v hadj (assign v) := by
    subst hpar
    exact (WellFounded.fix_eq ..).trans (dite_eq_right hne)
  let σ : Fin I.numVars → Fin d := fun x =>
    if hx : .inl x ∈ comp then (assign ⟨.inl x, hx⟩).val else a₀
  refine ⟨σ, ?_, fun x hx => (show σ x = (assign ⟨.inl x, hx⟩).val from dite_eq_left hx).symm ▸
      (assign ⟨.inl x, hx⟩).property, fun k hk => ⟨hscope k, ?_⟩⟩
  · rw [show σ r = (assign root).val from dite_eq_left hr,
      show assign root = _ from WellFounded.fix_eq .., dite_eq_left rfl]
  · convert (assign ⟨.inr k, hk⟩).property using 1
    funext i
    let x : Fin I.numVars := ⟨I.constraints[k].scope[i.val], hscope k i⟩
    have hadj : I.incidenceGraph.Adj (.inl x) (.inr k) := List.getElem_mem i.isLt
    have hx : .inl x ∈ comp := (SimpleGraph.ConnectedComponent.sound hadj.reachable).trans hk
    let j : Fin I.constraints[k].scope.length :=
      ⟨I.constraints[k].scope.idxOf x.val, List.idxOf_lt_length_iff.mpr hadj⟩
    have hdom_x : (assign ⟨.inl x, hx⟩).val ∈ I.domSet d I.constraints[k].scope[j.val] :=
      congrArg (I.domSet d) (List.getElem_idxOf j.isLt).symm ▸ (assign ⟨.inl x, hx⟩).property
    rw [show σ x = (assign ⟨.inl x, hx⟩).val from dite_eq_left hx]
    rcases (hT.adj_iff_parent root).mp
        (show comp.toSimpleGraph.Adj ⟨.inl x, hx⟩ ⟨.inr k, hk⟩ from hadj) with
        ⟨hne, hpar⟩ | ⟨hne, hpar⟩
    · rw [hassign_par hne hpar hadj]
      exact (h1c.1 _ (List.getElem_mem k.isLt) _ (assign ⟨.inr k, hk⟩).property).2 j i
        (List.getElem_idxOf j.isLt)
    · have hstep : (assign ⟨.inr k, hk⟩).val j = (assign ⟨.inl x, hx⟩).val := by
        rw [hassign_par hne hpar hadj.symm]
        exact (h1c.2 I.constraints[k] (List.getElem_mem k.isLt) j
          (assign ⟨.inl x, hx⟩).val hdom_x).choose_spec.2
      exact (((h1c.1 _ (List.getElem_mem k.isLt) _
        (assign ⟨.inr k, hk⟩).property).2 i j (List.getElem_idxOf j.isLt).symm).trans hstep).symm

private theorem acyclic_exists_solution_extending {d : ℕ} {I : MultiSortedCSP}
    (hwf : I.WellFormed d) (h1c : I.Is1Consistent d)
    (hne : I.isLocallyNonempty = true) (hacyc : I.incidenceGraph.IsAcyclic)
    (x₀ : Fin I.numVars) (a₀ : Fin d) (ha₀ : a₀ ∈ I.domSet d x₀.val) :
    ∃ σ ∈ I.solutionSet d, σ x₀ = a₀ := by
  classical
  let G := I.incidenceGraph
  have hcomp_ext (comp : G.ConnectedComponent) :
      ∃ σc : Fin I.numVars → Fin d,
        (.inl x₀ ∈ comp → σc x₀ = a₀) ∧
        (∀ x : Fin I.numVars, .inl x ∈ comp → σc x ∈ I.domSet d x.val) ∧
        (∀ k : Fin I.constraints.length, .inr k ∈ comp → I.constraints[k].scope ≠ [] →
          ∃ hscope : ∀ i : Fin I.constraints[k].scope.length,
            I.constraints[k].scope[i.val] < I.numVars,
            (fun i => σc ⟨I.constraints[k].scope[i.val], hscope i⟩) ∈
              I.constraints[k].relSet d) := by
    by_cases hvar : ∃ r : Fin I.numVars, .inl r ∈ comp
    · by_cases hx₀ : .inl x₀ ∈ comp
      · obtain ⟨σc, hσr, hσx, hσk⟩ := acyclic_component_extend hwf h1c hacyc comp x₀ hx₀ a₀ ha₀
        exact ⟨σc, fun _ => hσr, hσx, fun k hk _ => hσk k hk⟩
      · obtain ⟨r, hr⟩ := hvar
        obtain ⟨a, ha⟩ := isLocallyNonempty_domSet_nonempty hwf hne r
        obtain ⟨σc, _, hσx, hσk⟩ := acyclic_component_extend hwf h1c hacyc comp r hr a ha
        exact ⟨σc, fun h => absurd h hx₀, hσx, fun k hk _ => hσk k hk⟩
    · refine ⟨fun _ => a₀, fun h => absurd ⟨x₀, h⟩ hvar,
        fun x hx => absurd ⟨x, hx⟩ hvar, fun k hk hne_s => ?_⟩
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne_s
      have hv_lt : v < I.numVars := (hwf.2.2 _ (List.getElem_mem k.isLt)).1 v hv
      have hreach : G.Reachable (.inl ⟨v, hv_lt⟩) (.inr k) :=
        SimpleGraph.Adj.reachable (show G.Adj (.inl ⟨v, hv_lt⟩) (.inr k) from hv)
      exact absurd ⟨⟨v, hv_lt⟩, (SimpleGraph.ConnectedComponent.sound hreach).trans hk⟩ hvar
  choose σc hσc_x0 hσc_dom hσc_con using hcomp_ext
  let σ : Fin I.numVars → Fin d := fun x => σc (G.connectedComponentMk (.inl x)) x
  refine ⟨σ, ⟨fun x => hσc_dom _ x rfl, fun c hc => ?_⟩, hσc_x0 _ rfl⟩
  by_cases hscope_nil : c.scope = []
  · exact isLocallyNonempty_nullary_satisfied hwf hne hc hscope_nil σ
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    let comp := G.connectedComponentMk (.inr ⟨k, hk⟩)
    obtain ⟨hscope, hrel⟩ := hσc_con comp ⟨k, hk⟩ rfl hscope_nil
    refine ⟨hscope, ?_⟩
    have hfun : (fun i : Fin I.constraints[k].scope.length =>
          σ ⟨I.constraints[k].scope[i.val], hscope i⟩) =
        fun i : Fin I.constraints[k].scope.length =>
          σc comp ⟨I.constraints[k].scope[i.val], hscope i⟩ :=
      funext fun i => by
        have hce : G.connectedComponentMk (.inl ⟨I.constraints[k].scope[i.val], hscope i⟩) = comp :=
          SimpleGraph.ConnectedComponent.sound
            (SimpleGraph.Adj.reachable
              (show G.Adj (.inl ⟨I.constraints[k].scope[i.val], hscope i⟩) (.inr ⟨k, hk⟩) from
                List.getElem_mem i.isLt))
        exact congrArg (fun u => σc u ⟨I.constraints[k].scope[i.val], hscope i⟩) hce
    exact hfun ▸ hrel

namespace MultiSortedCSP

/-- **Acyclic 1-consistency specification:** every well-formed, locally nonempty, 1-consistent
multi-sorted CSP whose bipartite incidence graph is acyclic is satisfiable, globally 1-consistent
(every `(x₀, a₀)` with `a₀ ∈ I.domSet d x₀.val` extends to a global solution), and
cycle-consistent. -/
theorem acyclic_is1Consistent_spec (d : ℕ) (I : MultiSortedCSP)
    (hwf : I.WellFormed d) (h1c : I.Is1Consistent d)
    (hne : I.isLocallyNonempty = true) (hacyc : I.incidenceGraph.IsAcyclic) :
    (I.solutionSet d).Nonempty ∧
    (∀ (x₀ : Fin I.numVars) (a₀ : Fin d), a₀ ∈ I.domSet d x₀.val →
      ∃ σ ∈ I.solutionSet d, σ x₀ = a₀) ∧
    I.IsCycleConsistent d := by
  have hglob := acyclic_exists_solution_extending hwf h1c hne hacyc
  refine ⟨?_, hglob, h1c, ?_⟩
  · by_cases hpos : 0 < I.numVars
    · obtain ⟨a₀, ha₀⟩ := isLocallyNonempty_domSet_nonempty hwf hne ⟨0, hpos⟩
      obtain ⟨σ, hσ, -⟩ := hglob ⟨0, hpos⟩ a₀ ha₀
      exact ⟨σ, hσ⟩
    · let σ : Fin I.numVars → Fin d := fun x => (hpos (Nat.zero_lt_of_lt x.isLt)).elim
      refine ⟨σ, fun x => (hpos (Nat.zero_lt_of_lt x.isLt)).elim, fun c hc => ?_⟩
      have hnil : c.scope = [] :=
        List.eq_nil_iff_forall_not_mem.mpr fun v hv =>
          hpos (Nat.zero_lt_of_lt ((hwf.2.2 c hc).1 v hv))
      exact isLocallyNonempty_nullary_satisfied hwf hne hc hnil σ
  · intro x hx a ha p hp
    obtain ⟨σ, hσ, hσx⟩ := hglob ⟨x, hx⟩ a ha
    rw [← hσx]
    exact mem_pathRel_of_solution hσ hx hx hp

end MultiSortedCSP

/-! ### Section 3: Variable restriction and component decomposition -/

private theorem restrictVars_domSet_eq (d : ℕ) (I : MultiSortedCSP) (vars : List ℕ)
    (i : Fin (I.restrictVars vars).numVars) :
    (I.restrictVars vars).domSet d i.val = I.domSet d vars[i.val] := by
  simp only [MultiSortedCSP.domSet, MultiSortedCSP.restrictVars, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_eq_getElem (show i.val < vars.length from i.isLt),
    Option.map_some, Option.getD_some]

private theorem restrictVars_domSet_idxOf (d : ℕ) (I : MultiSortedCSP) (vars : List ℕ)
    {x : ℕ} (hx : x ∈ vars) :
    (I.restrictVars vars).domSet d (vars.idxOf x) = I.domSet d x := by
  have hi : vars.idxOf x < (I.restrictVars vars).numVars := List.idxOf_lt_length_iff.mpr hx
  rw [restrictVars_domSet_eq d I vars ⟨vars.idxOf x, hi⟩]
  exact congrArg (I.domSet d) (List.getElem_idxOf hi)

private theorem mem_restrictVars_constraints {I : MultiSortedCSP} {vars : List ℕ}
    {c : MultiConstraint} (hc : c ∈ I.constraints) (hsub : ∀ x ∈ c.scope, x ∈ vars) :
    ⟨c.scope.map vars.idxOf, c.tuples⟩ ∈ (I.restrictVars vars).constraints :=
  List.mem_map.mpr ⟨c, List.mem_filter.mpr
    ⟨hc, List.all_eq_true.mpr fun x hx => List.contains_iff_mem.mpr (hsub x hx)⟩, rfl⟩

private theorem mem_relSet_mk_iff {d : ℕ} {s₁ s₂ : List ℕ} {tuples : List (List ℕ)}
    (h : s₁.length = s₂.length) (t : Fin s₁.length → Fin d) :
    t ∈ (⟨s₁, tuples⟩ : MultiConstraint).relSet d ↔
      (fun i : Fin s₂.length => t (i.cast h.symm)) ∈
        (⟨s₂, tuples⟩ : MultiConstraint).relSet d := by
  have hof : List.ofFn (fun i : Fin s₂.length => (t (i.cast h.symm)).val) =
      List.ofFn (fun i => (t i).val) :=
    List.ext_getElem (by simp only [List.length_ofFn, h]) fun _ _ _ => by
      simp only [List.getElem_ofFn, Fin.cast_mk]
  simp only [MultiConstraint.relSet, Set.mem_ofPred_eq, hof]

private theorem restrictVars_wellFormed {d : ℕ} {I : MultiSortedCSP}
    (hwf : I.WellFormed d) (vars : List ℕ) (hvars : ∀ x ∈ vars, x < I.numVars) :
    (I.restrictVars vars).WellFormed d := by
  obtain ⟨hdomLen, hdomBd, hcs⟩ := hwf
  refine ⟨List.length_map .., ?_, ?_⟩
  · intro dom hdom v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hdom
    have hxlt : x < I.domains.length := hdomLen.symm ▸ hvars x hx
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hxlt, Option.getD_some] at hv
    exact hdomBd _ (List.getElem_mem hxlt) v hv
  · intro c' hc'
    obtain ⟨c, hcFilt, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨hc, hall⟩ := List.mem_filter.mp hcFilt
    rw [List.all_eq_true] at hall
    refine ⟨fun y hy => ?_, fun t ht => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact List.idxOf_lt_length_iff.mpr (List.contains_iff_mem.mp (hall x hx))
    · rw [List.length_map]
      exact (hcs c hc).2 t ht

private theorem restrictVars_isCovering (d : ℕ) (I : MultiSortedCSP) (vars : List ℕ)
    (hvars : ∀ x ∈ vars, x < I.numVars) :
    (I.restrictVars vars).IsCovering d I
      (fun i => ⟨vars[i.val], hvars _ (List.getElem_mem i.isLt)⟩) := by
  refine ⟨restrictVars_domSet_eq d I vars, fun c hc => ?_⟩
  obtain ⟨c', hcFilt, rfl⟩ := List.mem_map.mp hc
  obtain ⟨hc', hall⟩ := List.mem_filter.mp hcFilt
  rw [List.all_eq_true] at hall
  have hlen : c'.scope.length = (c'.scope.map vars.idxOf).length :=
    (List.length_map vars.idxOf).symm
  refine ⟨c', hc', hlen, fun i => ?_, fun t => mem_relSet_mk_iff hlen.symm t⟩
  have hi' : i.val < c'.scope.length := hlen.symm ▸ i.isLt
  have hmem : c'.scope[i.val]'hi' ∈ vars :=
    List.contains_iff_mem.mp (hall _ (List.getElem_mem hi'))
  refine ⟨by simpa only [MultiSortedCSP.restrictVars, List.getElem_map] using
      List.idxOf_lt_length_iff.mpr hmem,
    by simpa only [List.getElem_map] using List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)⟩

private theorem restrictVars_liftPath (d : ℕ) (I : MultiSortedCSP) (vars : List ℕ)
    (hclosed : ∀ c ∈ I.constraints, (∃ x ∈ c.scope, x ∈ vars) → ∀ x ∈ c.scope, x ∈ vars)
    {x y : ℕ} {p : List PathStep} (hp : I.IsPath x y p) (hx : x ∈ vars) :
    y ∈ vars ∧
    ∃ p', (I.restrictVars vars).IsPath (vars.idxOf x) (vars.idxOf y) p' ∧
      pathRel d p' = pathRel d p := by
  induction p generalizing x with
  | nil =>
    cases hp
    exact ⟨hx, [], rfl, rfl⟩
  | cons s ps ih =>
    rcases hp with ⟨z, ⟨hc, ⟨hi, hsrc⟩, ⟨hj, hdst⟩⟩, hps⟩
    have hscope_sub : ∀ w ∈ s.constraint.scope, w ∈ vars :=
      hclosed s.constraint hc ⟨x, hsrc ▸ List.getElem_mem hi, hx⟩
    have hz : z ∈ vars := hscope_sub z (hdst ▸ List.getElem_mem hj)
    obtain ⟨hy, ps', hps', hrel⟩ := ih hps hz
    let c' : MultiConstraint := ⟨s.constraint.scope.map vars.idxOf, s.constraint.tuples⟩
    let s' : PathStep := ⟨c', s.srcPos, s.dstPos⟩
    have hlen : c'.scope.length = s.constraint.scope.length := List.length_map _
    have hstep : (I.restrictVars vars).ValidStep s' (vars.idxOf x) (vars.idxOf z) :=
      ⟨mem_restrictVars_constraints hc hscope_sub,
        ⟨hlen.symm ▸ hi, by simp only [s', c', List.getElem_map, hsrc]⟩,
        ⟨hlen.symm ▸ hj, by simp only [s', c', List.getElem_map, hdst]⟩⟩
    have hstepRel : stepRel d s' = stepRel d s := by
      ext ⟨a, b⟩
      constructor
      · rintro ⟨_, _, t, ht, ha, hb⟩
        exact ⟨hi, hj, fun i => t (i.cast hlen.symm), (mem_relSet_mk_iff hlen t).mp ht, ha, hb⟩
      · rintro ⟨_, _, t, ht, ha, hb⟩
        exact ⟨hlen.symm ▸ hi, hlen.symm ▸ hj, fun i => t (i.cast hlen),
          (mem_relSet_mk_iff hlen.symm t).mp ht, ha, hb⟩
    refine ⟨hy, s' :: ps', ⟨vars.idxOf z, hstep, hps'⟩, ?_⟩
    simp only [pathRel, hstepRel, hrel]

private theorem restrictVars_linkedRel_eq (d : ℕ) (I : MultiSortedCSP) (vars : List ℕ)
    (hnd : vars.Nodup) (hvars : ∀ x ∈ vars, x < I.numVars)
    (hclosed : ∀ c ∈ I.constraints, (∃ x ∈ c.scope, x ∈ vars) → ∀ x ∈ c.scope, x ∈ vars)
    (i : Fin (I.restrictVars vars).numVars) :
    (I.restrictVars vars).linkedRel d i.val = I.linkedRel d vars[i.val] := by
  refine Set.Subset.antisymm
    ((MultiSortedCSP.isCovering_spec.{0} (restrictVars_isCovering d I vars hvars)).2.2.2.2.2 i) ?_
  rintro p ⟨hp1, hp2, path, hpath, hrel⟩
  obtain ⟨_, path', hpath', hpathRel⟩ :=
    restrictVars_liftPath d I vars hclosed hpath (List.getElem_mem i.isLt)
  have hidx : vars.idxOf vars[i.val] = i.val := hnd.idxOf_getElem i.val i.isLt
  rw [hidx] at hpath'
  have hdom := restrictVars_domSet_eq d I vars i
  exact ⟨hdom.symm ▸ hp1, hdom.symm ▸ hp2, path', hpath', hpathRel.symm ▸ hrel⟩

private theorem restrictVars_glue_solutions (d : ℕ) (I : MultiSortedCSP) (vars₁ vars₂ : List ℕ)
    (hnd₁ : vars₁.Nodup) (hnd₂ : vars₂.Nodup)
    (h₁ : ∀ x ∈ vars₁, x < I.numVars) (h₂ : ∀ x ∈ vars₂, x < I.numVars)
    (hpart : ∀ x < I.numVars, (x ∈ vars₁ ∧ x ∉ vars₂) ∨ (x ∉ vars₁ ∧ x ∈ vars₂))
    (hsep : ∀ c ∈ I.constraints, (∀ x ∈ c.scope, x ∈ vars₁) ∨ (∀ x ∈ c.scope, x ∈ vars₂))
    {σ₁ : Fin (I.restrictVars vars₁).numVars → Fin d}
    (hσ₁ : σ₁ ∈ (I.restrictVars vars₁).solutionSet d)
    {σ₂ : Fin (I.restrictVars vars₂).numVars → Fin d}
    (hσ₂ : σ₂ ∈ (I.restrictVars vars₂).solutionSet d) :
    ∃! σ : Fin I.numVars → Fin d,
      σ ∈ I.solutionSet d ∧
      σ ∘ (fun i : Fin (I.restrictVars vars₁).numVars =>
        ⟨vars₁[i.val], h₁ _ (List.getElem_mem i.isLt)⟩) = σ₁ ∧
      σ ∘ (fun i : Fin (I.restrictVars vars₂).numVars =>
        ⟨vars₂[i.val], h₂ _ (List.getElem_mem i.isLt)⟩) = σ₂ := by
  let φ₁ : Fin (I.restrictVars vars₁).numVars → Fin I.numVars :=
    fun i => ⟨vars₁[i.val], h₁ _ (List.getElem_mem i.isLt)⟩
  let φ₂ : Fin (I.restrictVars vars₂).numVars → Fin I.numVars :=
    fun i => ⟨vars₂[i.val], h₂ _ (List.getElem_mem i.isLt)⟩
  let σ : Fin I.numVars → Fin d := fun x =>
    if hx : x.val ∈ vars₁ then
      σ₁ ⟨vars₁.idxOf x.val, List.idxOf_lt_length_iff.mpr hx⟩
    else
      σ₂ ⟨vars₂.idxOf x.val, List.idxOf_lt_length_iff.mpr
        ((hpart x.val x.isLt).elim (fun h => absurd h.1 hx) (·.2))⟩
  have hcomp₁ : σ ∘ φ₁ = σ₁ := funext fun i => by
    have hmem : vars₁[i.val] ∈ vars₁ := List.getElem_mem i.isLt
    simp only [Function.comp_apply, σ, φ₁, hmem, ↓reduceDIte]
    exact congrArg σ₁ (Fin.ext (hnd₁.idxOf_getElem i.val i.isLt))
  have hcomp₂ : σ ∘ φ₂ = σ₂ := funext fun i => by
    have hmem : vars₂[i.val] ∈ vars₂ := List.getElem_mem i.isLt
    have hnot₁ : vars₂[i.val] ∉ vars₁ :=
      (hpart _ (h₂ _ hmem)).elim (fun h => absurd hmem h.2) (·.1)
    simp only [Function.comp_apply, σ, φ₂, hnot₁, ↓reduceDIte]
    exact congrArg σ₂ (Fin.ext (hnd₂.idxOf_getElem i.val i.isLt))
  have hside {vars : List ℕ} {hvars : ∀ x ∈ vars, x < I.numVars}
      {τ : Fin (I.restrictVars vars).numVars → Fin d}
      (hτ : τ ∈ (I.restrictVars vars).solutionSet d)
      (hcomp : ∀ i, σ ⟨vars[i.val], hvars _ (List.getElem_mem i.isLt)⟩ = τ i) :
      (∀ x : Fin I.numVars, x.val ∈ vars → σ x ∈ I.domSet d x.val) ∧
      (∀ c ∈ I.constraints, (∀ x ∈ c.scope, x ∈ vars) →
        ∃ hscope : ∀ i : Fin c.scope.length, c.scope[i.val] < I.numVars,
          (fun i : Fin c.scope.length => σ ⟨c.scope[i.val], hscope i⟩) ∈ c.relSet d) := by
    refine ⟨fun x hx => ?_, fun c hc hsub => ?_⟩
    · let i : Fin (I.restrictVars vars).numVars :=
        ⟨vars.idxOf x.val, List.idxOf_lt_length_iff.mpr hx⟩
      rw [(congrArg σ (Fin.ext (List.getElem_idxOf i.isLt).symm)).trans (hcomp i),
        ← restrictVars_domSet_idxOf d I vars hx]
      exact hτ.1 i
    · obtain ⟨hscope', ht'⟩ := hτ.2 _ (mem_restrictVars_constraints hc hsub)
      refine ⟨fun i => hvars _ (hsub _ (List.getElem_mem i.isLt)),
        (mem_relSet_mk_iff (List.length_map vars.idxOf).symm _).mpr ?_⟩
      convert ht' using 1
      funext j
      have hidx : vars[(c.scope.map vars.idxOf)[j.val]]'(hscope' j) =
          c.scope[(j.cast (List.length_map vars.idxOf)).val] := by
        simpa only [List.getElem_map, Fin.val_cast] using
          List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hsub _ (List.getElem_mem _)))
      exact (congrArg σ (Fin.ext hidx.symm)).trans (hcomp ⟨_, hscope' j⟩)
  have huniq {σ' : Fin I.numVars → Fin d} {vars : List ℕ}
      {φ : Fin (I.restrictVars vars).numVars → Fin I.numVars} (hφ : ∀ i, (φ i).val = vars[i.val])
      {τ : Fin (I.restrictVars vars).numVars → Fin d} (h₁' : σ' ∘ φ = τ) (h₂' : σ ∘ φ = τ)
      {x : Fin I.numVars} (hx : x.val ∈ vars) : σ' x = σ x := by
    let i : Fin (I.restrictVars vars).numVars := ⟨vars.idxOf x.val, List.idxOf_lt_length_iff.mpr hx⟩
    rw [← show φ i = x from Fin.ext ((hφ i).trans (List.getElem_idxOf i.isLt))]
    exact (congrFun h₁' i).trans (congrFun h₂' i).symm
  have hside₁ := hside hσ₁ (congrFun hcomp₁)
  have hside₂ := hside hσ₂ (congrFun hcomp₂)
  refine ⟨σ, ⟨⟨fun x => (hpart x.val x.isLt).elim (fun h => hside₁.1 x h.1)
        (fun h => hside₂.1 x h.2),
      fun c hc => (hsep c hc).elim (hside₁.2 c hc) (hside₂.2 c hc)⟩, hcomp₁, hcomp₂⟩,
    fun σ' hσ' => funext fun x => (hpart x.val x.isLt).elim
      (fun h => huniq (fun _ => rfl) hσ'.2.1 hcomp₁ h.1)
      (fun h => huniq (fun _ => rfl) hσ'.2.2 hcomp₂ h.2)⟩

private theorem restrictVars_is1Consistent_of_parts (d : ℕ) (I : MultiSortedCSP)
    (vars₁ vars₂ : List ℕ)
    (hsep : ∀ c ∈ I.constraints, (∀ x ∈ c.scope, x ∈ vars₁) ∨ (∀ x ∈ c.scope, x ∈ vars₂))
    (h1₁ : (I.restrictVars vars₁).Is1Consistent d)
    (h1₂ : (I.restrictVars vars₂).Is1Consistent d) :
    I.Is1Consistent d := by
  have hsingle {vars : List ℕ} {c : MultiConstraint} (hc : c ∈ I.constraints)
      (hsub : ∀ x ∈ c.scope, x ∈ vars) (h1 : (I.restrictVars vars).Is1Consistent d) :
      (∀ t ∈ c.relSet d,
        (∀ i : Fin c.scope.length, t i ∈ I.domSet d c.scope[i.val]) ∧
        (∀ i j : Fin c.scope.length, c.scope[i.val] = c.scope[j.val] → t i = t j)) ∧
      (∀ i : Fin c.scope.length, ∀ a ∈ I.domSet d c.scope[i.val],
        ∃ t ∈ c.relSet d, t i = a) := by
    let c' : MultiConstraint := ⟨c.scope.map vars.idxOf, c.tuples⟩
    have hc' : c' ∈ (I.restrictVars vars).constraints := mem_restrictVars_constraints hc hsub
    have hlen : c'.scope.length = c.scope.length := List.length_map ..
    have hdom (i : Fin c.scope.length) :
        (I.restrictVars vars).domSet d c'.scope[(i.cast hlen.symm).val] =
          I.domSet d c.scope[i.val] := by
      rw [show c'.scope[(i.cast hlen.symm).val] = vars.idxOf c.scope[i.val] from
        List.getElem_map ..]
      exact restrictVars_domSet_idxOf d I vars (hsub _ (List.getElem_mem i.isLt))
    refine ⟨fun t ht => ?_, fun i a ha => ?_⟩
    · obtain ⟨hdom', heq'⟩ := h1.1 c' hc' _ ((mem_relSet_mk_iff hlen.symm t).mp ht)
      refine ⟨fun i => hdom i ▸ hdom' (i.cast hlen.symm), fun i j hij =>
        heq' (i.cast hlen.symm) (j.cast hlen.symm)
          (by simp only [c', List.getElem_map, Fin.val_cast, hij])⟩
    · obtain ⟨t', ht', ht'i⟩ := h1.2 c' hc' (i.cast hlen.symm) a ((hdom i).symm ▸ ha)
      exact ⟨fun k => t' (k.cast hlen.symm), (mem_relSet_mk_iff hlen t').mp ht', ht'i⟩
  refine ⟨fun c hc => (hsep c hc).elim (fun h => (hsingle hc h h1₁).1)
      (fun h => (hsingle hc h h1₂).1),
    fun c hc => (hsep c hc).elim (fun h => (hsingle hc h h1₁).2)
      (fun h => (hsingle hc h h1₂).2)⟩

private theorem restrictVars_hasPolymorphism_of_parts (d : ℕ) (I : MultiSortedCSP)
    (vars₁ vars₂ : List ℕ)
    (hpart : ∀ x < I.numVars, (x ∈ vars₁ ∧ x ∉ vars₂) ∨ (x ∉ vars₁ ∧ x ∈ vars₂))
    (hsep : ∀ c ∈ I.constraints, (∀ x ∈ c.scope, x ∈ vars₁) ∨ (∀ x ∈ c.scope, x ∈ vars₂))
    {K : Type*} {f : (K → Fin d) → Fin d}
    (hp₁ : (I.restrictVars vars₁).HasPolymorphism d f)
    (hp₂ : (I.restrictVars vars₂).HasPolymorphism d f) :
    I.HasPolymorphism d f := by
  have hdom {vars : List ℕ} (hp : (I.restrictVars vars).HasPolymorphism d f)
      {x : ℕ} (hx : x ∈ vars) {a : K → Fin d} (ha : ∀ j, a j ∈ I.domSet d x) :
      f a ∈ I.domSet d x := by
    have heq := restrictVars_domSet_idxOf d I vars hx
    exact heq ▸ hp.1 _ (List.idxOf_lt_length_iff.mpr hx) a (fun j => heq.symm ▸ ha j)
  have hrel {vars : List ℕ} (hp : (I.restrictVars vars).HasPolymorphism d f)
      {c : MultiConstraint} (hc : c ∈ I.constraints) (hsub : ∀ x ∈ c.scope, x ∈ vars) :
      Cslib.Logic.IsPolymorphism f (c.relSet d) := by
    let c' : MultiConstraint := ⟨c.scope.map vars.idxOf, c.tuples⟩
    have hset : c.relSet d = {t | t ∘ Fin.cast (List.length_map vars.idxOf) ∈ c'.relSet d} :=
      Set.ext fun t => mem_relSet_mk_iff (List.length_map vars.idxOf).symm t
    exact hset ▸ (hp.2 c' (mem_restrictVars_constraints hc hsub)).substitute
      (Fin.cast (List.length_map vars.idxOf))
  refine ⟨fun x hx a ha => (hpart x hx).elim (fun h => hdom hp₁ h.1 ha)
      (fun h => hdom hp₂ h.2 ha),
    fun c hc => (hsep c hc).elim (hrel hp₁ hc) (hrel hp₂ hc)⟩

namespace MultiSortedCSP

/-- **Component-restriction decomposition specification:** restricting a well-formed instance `I`
to the two sides of a constraint-separating variable partition `(vars₁, vars₂)` produces two
well-formed covering subinstances whose solutions glue uniquely into solutions of `I`, and
decomposes satisfiability, 1-consistency, cycle-consistency, arbitrary-arity polymorphisms, and
closed-path linkedness exactly. -/
theorem restrictVars_component_spec (d : ℕ) (I : MultiSortedCSP)
    (hwf : I.WellFormed d) (vars₁ vars₂ : List ℕ)
    (hnd₁ : vars₁.Nodup) (hnd₂ : vars₂.Nodup)
    (h₁ : ∀ x ∈ vars₁, x < I.numVars) (h₂ : ∀ x ∈ vars₂, x < I.numVars)
    (hpart : ∀ x < I.numVars, (x ∈ vars₁ ∧ x ∉ vars₂) ∨ (x ∉ vars₁ ∧ x ∈ vars₂))
    (hsep : ∀ c ∈ I.constraints, (∀ x ∈ c.scope, x ∈ vars₁) ∨ (∀ x ∈ c.scope, x ∈ vars₂)) :
    let φ₁ : Fin (I.restrictVars vars₁).numVars → Fin I.numVars :=
      fun i => ⟨vars₁[i.val], h₁ _ (List.getElem_mem i.isLt)⟩
    let φ₂ : Fin (I.restrictVars vars₂).numVars → Fin I.numVars :=
      fun i => ⟨vars₂[i.val], h₂ _ (List.getElem_mem i.isLt)⟩
    (I.restrictVars vars₁).WellFormed d ∧
    (I.restrictVars vars₂).WellFormed d ∧
    (I.restrictVars vars₁).IsCovering d I φ₁ ∧
    (I.restrictVars vars₂).IsCovering d I φ₂ ∧
    (∀ σ₁ ∈ (I.restrictVars vars₁).solutionSet d,
      ∀ σ₂ ∈ (I.restrictVars vars₂).solutionSet d,
        ∃! σ : Fin I.numVars → Fin d,
          σ ∈ I.solutionSet d ∧ σ ∘ φ₁ = σ₁ ∧ σ ∘ φ₂ = σ₂) ∧
    ((I.solutionSet d).Nonempty ↔
      ((I.restrictVars vars₁).solutionSet d).Nonempty ∧
      ((I.restrictVars vars₂).solutionSet d).Nonempty) ∧
    (I.Is1Consistent d ↔
      (I.restrictVars vars₁).Is1Consistent d ∧ (I.restrictVars vars₂).Is1Consistent d) ∧
    (I.IsCycleConsistent d ↔
      (I.restrictVars vars₁).IsCycleConsistent d ∧ (I.restrictVars vars₂).IsCycleConsistent d) ∧
    (∀ {K : Type*} {f : (K → Fin d) → Fin d},
      I.HasPolymorphism d f ↔
        (I.restrictVars vars₁).HasPolymorphism d f ∧
        (I.restrictVars vars₂).HasPolymorphism d f) ∧
    (∀ i : Fin (I.restrictVars vars₁).numVars,
      (I.restrictVars vars₁).linkedRel d i.val = I.linkedRel d (φ₁ i).val) ∧
    (∀ i : Fin (I.restrictVars vars₂).numVars,
      (I.restrictVars vars₂).linkedRel d i.val = I.linkedRel d (φ₂ i).val) := by
  dsimp only
  have hcov₁ := restrictVars_isCovering d I vars₁ h₁
  have hcov₂ := restrictVars_isCovering d I vars₂ h₂
  have hspec₁ := MultiSortedCSP.isCovering_spec.{0} hcov₁
  have hspec₂ := MultiSortedCSP.isCovering_spec.{0} hcov₂
  have hclosed₁ : ∀ c ∈ I.constraints, (∃ x ∈ c.scope, x ∈ vars₁) → ∀ x ∈ c.scope, x ∈ vars₁ :=
    fun c hc ⟨x, hx, hx₁⟩ => (hsep c hc).elim id fun hs₂ =>
      absurd (hs₂ x hx) ((hpart x (h₁ x hx₁)).elim (·.2) fun h => absurd hx₁ h.1)
  have hclosed₂ : ∀ c ∈ I.constraints, (∃ x ∈ c.scope, x ∈ vars₂) → ∀ x ∈ c.scope, x ∈ vars₂ :=
    fun c hc ⟨x, hx, hx₂⟩ => (hsep c hc).elim (fun hs₁ =>
      absurd hx₂ ((hpart x (h₂ x hx₂)).elim (·.2) fun h => absurd (hs₁ x hx) h.1)) id
  have hcyc (vars : List ℕ)
      (hclosed : ∀ c ∈ I.constraints, (∃ x ∈ c.scope, x ∈ vars) → ∀ x ∈ c.scope, x ∈ vars)
      (hcc : (I.restrictVars vars).IsCycleConsistent d)
      {x : ℕ} (hx : x ∈ vars) {a : Fin d} (ha : a ∈ I.domSet d x)
      {p : List PathStep} (hp : I.IsPath x x p) : (a, a) ∈ pathRel d p := by
    obtain ⟨_, p', hp', hrel⟩ := restrictVars_liftPath d I vars hclosed hp hx
    exact hrel ▸ hcc.2 _ (List.idxOf_lt_length_iff.mpr hx) a
      (restrictVars_domSet_idxOf d I vars hx ▸ ha) p' hp'
  have hglue := fun σ₁ hσ₁ σ₂ hσ₂ =>
    restrictVars_glue_solutions d I vars₁ vars₂ hnd₁ hnd₂ h₁ h₂ hpart hsep
      (σ₁ := σ₁) hσ₁ (σ₂ := σ₂) hσ₂
  refine ⟨restrictVars_wellFormed hwf vars₁ h₁, restrictVars_wellFormed hwf vars₂ h₂,
    hcov₁, hcov₂, hglue, ?_, ?_, ?_, ?_,
    restrictVars_linkedRel_eq d I vars₁ hnd₁ h₁ hclosed₁,
    restrictVars_linkedRel_eq d I vars₂ hnd₂ h₂ hclosed₂⟩
  · refine ⟨fun ⟨σ, hσ⟩ => ⟨⟨_, hspec₁.1 σ hσ⟩, ⟨_, hspec₂.1 σ hσ⟩⟩, ?_⟩
    rintro ⟨⟨σ₁, hσ₁⟩, ⟨σ₂, hσ₂⟩⟩
    obtain ⟨σ, hσ, _⟩ := hglue σ₁ hσ₁ σ₂ hσ₂
    exact ⟨σ, hσ.1⟩
  · exact ⟨fun h1 => ⟨hspec₁.2.2.1 h1, hspec₂.2.2.1 h1⟩,
      fun ⟨h1₁, h1₂⟩ => restrictVars_is1Consistent_of_parts d I vars₁ vars₂ hsep h1₁ h1₂⟩
  · refine ⟨fun hcc => ⟨hspec₁.2.2.2.1 hcc, hspec₂.2.2.2.1 hcc⟩, fun ⟨hcc₁, hcc₂⟩ => ?_⟩
    refine ⟨restrictVars_is1Consistent_of_parts d I vars₁ vars₂ hsep hcc₁.1 hcc₂.1, ?_⟩
    intro x hx a ha p hp
    rcases hpart x hx with ⟨hx₁, _⟩ | ⟨_, hx₂⟩
    · exact hcyc vars₁ hclosed₁ hcc₁ hx₁ ha hp
    · exact hcyc vars₂ hclosed₂ hcc₂ hx₂ ha hp
  · exact fun {_ _} =>
      ⟨fun hp => ⟨(MultiSortedCSP.isCovering_spec hcov₁).2.2.2.2.1 hp,
          (MultiSortedCSP.isCovering_spec hcov₂).2.2.2.2.1 hp⟩,
        fun ⟨hp₁, hp₂⟩ =>
          restrictVars_hasPolymorphism_of_parts d I vars₁ vars₂ hpart hsep hp₁ hp₂⟩

end MultiSortedCSP

/-! ### Inline boundary witnesses -/

-- Witness 1: Tree (2-variable edge) 2-coloring is satisfiable and globally 1-consistent.
private example :
    let tree2Color : MultiSortedCSP :=
      ⟨2, [[0, 1], [0, 1]], [⟨[0, 1], [[0, 1], [1, 0]]⟩]⟩
    (tree2Color.solutionSet 2).Nonempty ∧
    (∀ (x₀ : Fin tree2Color.numVars) (a₀ : Fin 2), a₀ ∈ tree2Color.domSet 2 x₀.val →
      ∃ σ ∈ tree2Color.solutionSet 2, σ x₀ = a₀) := by
  intro tree2Color
  have hmem (a : Fin 2) :
      (fun x : Fin 2 => if x = 0 then a else ⟨1 - a.val, by omega⟩) ∈
        tree2Color.solutionSet 2 := by
    refine ⟨fun x => ?_, fun c hc => ?_⟩
    · fin_cases x <;> fin_cases a <;>
        simp [tree2Color, MultiSortedCSP.domSet]
    · simp only [tree2Color, List.mem_singleton] at hc
      subst hc
      refine ⟨fun i => by fin_cases i <;> decide, ?_⟩
      fin_cases a <;> simp [MultiConstraint.relSet]
  refine ⟨⟨_, hmem 0⟩, fun x₀ a₀ _ => ?_⟩
  fin_cases x₀
  · exact ⟨_, hmem a₀, by simp⟩
  · refine ⟨_, hmem ⟨1 - a₀.val, by omega⟩, ?_⟩
    fin_cases a₀ <;> decide

-- Witness 2: K₃ 2-coloring is cyclic (its incidence graph has a 6-cycle), failing acyclicity.
private example :
    let k3TwoColor : MultiSortedCSP :=
      ⟨3, [[0, 1], [0, 1], [0, 1]],
        [⟨[0, 1], [[0, 1], [1, 0]]⟩, ⟨[1, 2], [[0, 1], [1, 0]]⟩, ⟨[2, 0], [[0, 1], [1, 0]]⟩]⟩
    ¬ k3TwoColor.incidenceGraph.IsAcyclic := by
  intro k3TwoColor hacyc
  let v0 : Fin k3TwoColor.numVars ⊕ Fin k3TwoColor.constraints.length := .inl ⟨0, by decide⟩
  let c0 : Fin k3TwoColor.numVars ⊕ Fin k3TwoColor.constraints.length := .inr ⟨0, by decide⟩
  let v1 : Fin k3TwoColor.numVars ⊕ Fin k3TwoColor.constraints.length := .inl ⟨1, by decide⟩
  let c1 : Fin k3TwoColor.numVars ⊕ Fin k3TwoColor.constraints.length := .inr ⟨1, by decide⟩
  let v2 : Fin k3TwoColor.numVars ⊕ Fin k3TwoColor.constraints.length := .inl ⟨2, by decide⟩
  let c2 : Fin k3TwoColor.numVars ⊕ Fin k3TwoColor.constraints.length := .inr ⟨2, by decide⟩
  have h0 : k3TwoColor.incidenceGraph.Adj v0 c0 := by
    simp [k3TwoColor, v0, c0, MultiSortedCSP.incidenceGraph]
  have h1 : k3TwoColor.incidenceGraph.Adj c0 v1 := by
    simp [k3TwoColor, c0, v1, MultiSortedCSP.incidenceGraph]
  have h2 : k3TwoColor.incidenceGraph.Adj v1 c1 := by
    simp [k3TwoColor, v1, c1, MultiSortedCSP.incidenceGraph]
  have h3 : k3TwoColor.incidenceGraph.Adj c1 v2 := by
    simp [k3TwoColor, c1, v2, MultiSortedCSP.incidenceGraph]
  have h4 : k3TwoColor.incidenceGraph.Adj v2 c2 := by
    simp [k3TwoColor, v2, c2, MultiSortedCSP.incidenceGraph]
  have h5 : k3TwoColor.incidenceGraph.Adj c2 v0 := by
    simp [k3TwoColor, c2, v0, MultiSortedCSP.incidenceGraph]
  let w : k3TwoColor.incidenceGraph.Walk v0 v0 :=
    .cons h0 (.cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 .nil)))))
  refine hacyc w ?_
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨?_, by simp [w], ?_⟩
  · rw [SimpleGraph.Walk.isTrail_def]
    simp [w, v0, c0, v1, c1, v2, c2]
  · simp [w, v0, c0, v1, c1, v2, c2]

-- Witness 3: Covering map from the 2-variable edge into K₃ 2-coloring.
private example :
    let edgeInst : MultiSortedCSP :=
      ⟨2, [[0, 1], [0, 1]], [⟨[0, 1], [[0, 1], [1, 0]]⟩]⟩
    let k3TwoColor : MultiSortedCSP :=
      ⟨3, [[0, 1], [0, 1], [0, 1]],
        [⟨[0, 1], [[0, 1], [1, 0]]⟩, ⟨[1, 2], [[0, 1], [1, 0]]⟩, ⟨[2, 0], [[0, 1], [1, 0]]⟩]⟩
    edgeInst.IsCovering 2 k3TwoColor (fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
  intro edgeInst k3TwoColor
  refine ⟨fun x => ?_, fun c hc => ?_⟩
  · fin_cases x <;> rfl
  · simp only [edgeInst, List.mem_singleton] at hc
    subst hc
    refine ⟨⟨[0, 1], [[0, 1], [1, 0]]⟩, by simp [k3TwoColor], rfl, fun i => ?_, fun _ => Iff.rfl⟩
    fin_cases i
    · exact ⟨by decide, rfl⟩
    · exact ⟨by decide, rfl⟩

-- Witness 4: Disconnected 2-component split with a nullary constraint kept on both sides.
private example :
    let inst : MultiSortedCSP :=
      ⟨2, [[0], [1]], [⟨[], [[]]⟩, ⟨[0], [[0]]⟩, ⟨[1], [[1]]⟩]⟩
    (inst.restrictVars [0]).constraints = [⟨[], [[]]⟩, ⟨[0], [[0]]⟩] ∧
    (inst.restrictVars [1]).constraints = [⟨[], [[]]⟩, ⟨[0], [[1]]⟩] :=
  ⟨rfl, rfl⟩

-- Witness 5: Repeated-scope unary constraint `[0, 0]` has an acyclic incidence graph and is
-- satisfiable.
private example :
    let repInst : MultiSortedCSP :=
      ⟨1, [[0, 1]], [⟨[0, 0], [[0, 0], [1, 1]]⟩]⟩
    repInst.incidenceGraph.IsAcyclic ∧ (repInst.solutionSet 2).Nonempty := by
  intro repInst
  refine ⟨SimpleGraph.IsAcyclic.of_card_le_two ?_, ⟨fun _ => 0, fun x => ?_, fun c hc => ?_⟩⟩
  · rw [ENat.card_eq_coe_fintype_card]
    decide
  · fin_cases x
    simp [repInst, MultiSortedCSP.domSet]
  · simp only [repInst, List.mem_singleton] at hc
    subst hc
    refine ⟨fun i => by fin_cases i <;> decide, ?_⟩
    simp [MultiConstraint.relSet]

-- Witness 6: `numVars = 0` with empty vs nonempty nullary constraint (sat vs unsat boundary).
private example :
    let emptyNullary : MultiSortedCSP := ⟨0, [], [⟨[], []⟩]⟩
    let nonemptyNullary : MultiSortedCSP := ⟨0, [], [⟨[], [[]]⟩]⟩
    emptyNullary.isLocallyNonempty = false ∧
    emptyNullary.solutionSet 2 = ∅ ∧
    nonemptyNullary.isLocallyNonempty = true ∧
    (nonemptyNullary.solutionSet 2).Nonempty := by
  intro emptyNullary nonemptyNullary
  refine ⟨by decide, ?_, by decide, ⟨Fin.elim0, fun x => Fin.elim0 x, fun c hc => ?_⟩⟩
  · refine Set.eq_empty_iff_forall_notMem.mpr fun σ hσ => ?_
    obtain ⟨_, hrel⟩ := hσ.2 ⟨[], []⟩ (by simp [emptyNullary])
    exact List.not_mem_nil hrel
  · simp only [nonemptyNullary, List.mem_singleton] at hc
    subst hc
    exact ⟨fun i => Fin.elim0 i, by simp [MultiConstraint.relSet]⟩

end Cslib.Complexity.FinCSP

end
