/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.DomainAlg
public import CslibFrontier.Logics.Polymorphism.Absorption

import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.CycleConsistency
import CslibFrontier.Logics.Polymorphism.Parallelogram
import Mathlib.Tactic.FinCases

/-!
# Absorption-Preserving Cycle-Consistency Closure for Multi-Sorted CSPs

This internal support module proves that restricting a single variable `x₀` of a well-formed,
cycle-consistent, locally nonempty, `w`-invariant `MultiSortedCSP` to a nonempty binary
`t`-absorbing subdomain `B` and running `MultiSortedCSP.cycleConsistentClosure d` preserves
well-formedness, cycle-consistency, `t`-absorption on every variable domain, and local
nonemptiness of all domains and filtered constraints:

1. **Term evaluation and single-variable restriction** (`eval_domWNUAlg_val`,
   `eval_term_mem_of_isPolymorphism`, `isAbsorbingInBy_eval_val`, `restrictVarDom`,
   `restrictVarDom_spec`, `ConstraintsFilteredFrom`).
2. **Absorption-preserving closure rounds** (`filtered_tuple_eval_mem`, `filtered_path_lift_eval`,
   `closureRound_step_preserves_isAbsorbingInBy`, `closureRound_iter_preserves_isAbsorbingInBy`,
   `restrictVarDom_cycleConsistentClosure_spec`): general `k`-ary `t`-absorption is preserved across
   every iteration of `closureRound d`.
3. **Binary-absorption nonemptiness survival** (`filtered_constraint_nonempty`,
   `filtered_path_nonempty`, `closureRound_binAbs_dom_nonempty`,
   `closureRound_iter_binAbs_nonempty_cov`, `restrictVarDom_binAbs_closure_spec`): specializing to
   binary absorbing terms (`Fin 2`) and invoking `IdemAlg.helly_of_isAbsorbingInBy` and
   `IdemAlg.exists_diag_mem_of_isBinAbsorbing_refl`, every closure round retains nonempty domains
   and nonempty constraint relations.

## Main definitions

No public definitions; `restrictVarDom` and `ConstraintsFilteredFrom` are module-internal.

## Main results

* `Cslib.Complexity.FinCSP.restrictVarDom_binAbs_closure_spec`: combined cycle-consistency,
  `t`-absorption, domain-containment, constraint-coverage, and local-nonemptiness specification
  for the cycle-consistency closure of a single-variable binary-absorbing restriction.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
-/

namespace Cslib.Complexity.FinCSP

open Cslib.Logic Cslib.Logic.Polymorphism

/-! ### Section 1: Term evaluation and single-variable subdomain restriction -/

/-- Evaluating a formal `wnuSig m` term in `I.domWNUAlg` agrees in value with evaluating it in
`IdemAlg.wnuAlg m w hw_idem`. -/
theorem eval_domWNUAlg_val {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hpoly : I.HasPolymorphism d w) (x : Fin I.numVars) {k : ℕ}
    (t : (IdemAlg.wnuSig m).toLanguage.Term (Fin k)) (a : Fin k → I.domSet d x.val) :
    ((I.domWNUAlg d w hw_idem hpoly x).eval t a).val =
      (IdemAlg.wnuAlg m w hw_idem).eval t (fun j => (a j).val) :=
  IdemAlg.map_eval (A := I.domWNUAlg d w hw_idem hpoly x) (B := IdemAlg.wnuAlg m w hw_idem)
    Subtype.val (fun f _ => by rcases f with ⟨rfl⟩; rfl) t a

/-- Coordinatewise evaluation of any formal `wnuSig m` term preserves every `w`-invariant
relation. -/
theorem eval_term_mem_of_isPolymorphism {d m k r : ℕ} [NeZero m]
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    {R : Set (Fin r → Fin d)} (hpoly : IsPolymorphism w R)
    (t : (IdemAlg.wnuSig m).toLanguage.Term (Fin k))
    {us : Fin k → Fin r → Fin d} (hus : ∀ j, us j ∈ R) :
    (fun i : Fin r => (IdemAlg.wnuAlg m w hw_idem).eval t (fun j => us j i)) ∈ R := by
  have hsub : ((IdemAlg.wnuAlg m w hw_idem).pow r).IsSubalg R := by
    rintro _ ⟨rfl⟩ x hx; exact hpoly x hx
  have hmem := hsub.eval_mem t hus
  have heq : ((IdemAlg.wnuAlg m w hw_idem).pow r).eval t us =
      fun i : Fin r => (IdemAlg.wnuAlg m w hw_idem).eval t (fun j => us j i) :=
    funext fun i => IdemAlg.eval_pi (fun _ : Fin r => IdemAlg.wnuAlg m w hw_idem) t us i
  rwa [← heq]

/-- Value-level absorption evaluation for `IsAbsorbingInBy` on `I.domWNUAlg`. -/
theorem isAbsorbingInBy_eval_val {d m k : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {hpoly : I.HasPolymorphism d w} {x : Fin I.numVars} {B : Set (Fin d)}
    {t : (IdemAlg.wnuSig m).toLanguage.Term (Fin k)}
    (hB : (I.domWNUAlg d w hw_idem hpoly x).IsAbsorbingInBy t
      {a : I.domSet d x.val | a.val ∈ B} Set.univ)
    {a : Fin k → Fin d} (haD : ∀ i, a i ∈ I.domSet d x.val)
    (j : Fin k) (haB : ∀ i ≠ j, a i ∈ B) :
    (IdemAlg.wnuAlg m w hw_idem).eval t a ∈ B := by
  rw [← eval_domWNUAlg_val hw_idem hpoly x t (fun i => ⟨a i, haD i⟩)]
  exact hB.2.2.2 _ j (fun _ => Set.mem_univ _) haB

/-- Restrict variable `x₀`'s domain list in `I` to values lying in `B ⊆ Fin d`. -/
noncomputable def restrictVarDom (d : ℕ) (I : MultiSortedCSP)
    (x₀ : Fin I.numVars) (B : Set (Fin d)) : MultiSortedCSP :=
  { numVars := I.numVars
    domains := I.domains.zipIdx.map fun (dom, y) =>
      if y == x₀.val then
        dom.filter fun v =>
          @decide (∃ hv : v < d, (⟨v, hv⟩ : Fin d) ∈ B) (Classical.propDecidable _)
      else dom
    constraints := I.constraints }

/-- Domain-set characterization of `restrictVarDom`. -/
theorem restrictVarDom_domSet {d : ℕ} {I : MultiSortedCSP} (x₀ : Fin I.numVars)
    (B : Set (Fin d)) (y : ℕ) (a : Fin d) :
    a ∈ (restrictVarDom d I x₀ B).domSet d y ↔
      a ∈ I.domSet d y ∧ (y = x₀.val → a ∈ B) := by
  by_cases hy : y < I.domains.length
  · simp only [restrictVarDom, MultiSortedCSP.domSet, Set.mem_ofPred_eq,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx,
      List.getElem?_eq_getElem hy, Option.map_some, Option.getD_some, zero_add, beq_iff_eq]
    split_ifs with h
    · simp only [List.mem_filter, decide_eq_true_eq, a.isLt, exists_true_left, Fin.eta, h,
        forall_const]
    · simp only [h, false_implies, and_true]
  · have hy' : I.domains.length ≤ y := Nat.le_of_not_lt hy
    simp only [restrictVarDom, MultiSortedCSP.domSet, Set.mem_ofPred_eq,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx,
      List.getElem?_eq_none hy', Option.map_none, Option.getD_none, List.not_mem_nil, false_and]

/-- Well-formedness, polymorphism, and absorption specification of `restrictVarDom`. -/
theorem restrictVarDom_spec {d m k : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hpoly : I.HasPolymorphism d w)
    (x₀ : Fin I.numVars) {B : Set (Fin d)}
    (t : (IdemAlg.wnuSig m).toLanguage.Term (Fin k))
    (htabs : (I.domWNUAlg d w hw_idem hpoly x₀).IsAbsorbingInBy t
      {a : I.domSet d x₀.val | a.val ∈ B} Set.univ) :
    let R := restrictVarDom d I x₀ B
    R.WellFormed d ∧
    R.HasPolymorphism d w ∧
    (∀ y : Fin I.numVars,
      (I.domWNUAlg d w hw_idem hpoly y).IsAbsorbingInBy t
        {a : I.domSet d y.val | a.val ∈ R.domSet d y.val} Set.univ) := by
  have hBsub_alg (a : Fin m → Fin d) (haD : ∀ i, a i ∈ I.domSet d x₀.val)
      (haB : ∀ i, a i ∈ B) : w a ∈ B :=
    htabs.1 m (IdemAlg.wnuOp m) (fun i => ⟨a i, haD i⟩) haB
  refine ⟨⟨by simp only [restrictVarDom, List.length_map, List.length_zipIdx, hwf.1], ?_,
      hwf.2.2⟩, ⟨fun y hy a ha => ?_, hpoly.2⟩, fun y => ?_⟩
  · intro dom hdom v hv
    obtain ⟨⟨dom', _⟩, hdy, rfl⟩ := List.mem_map.mp hdom
    refine hwf.2.1 dom'
      (List.zipIdx_map_fst 0 I.domains ▸ List.mem_map_of_mem (f := Prod.fst) hdy) v ?_
    dsimp only at hv
    split_ifs at hv
    · exact List.mem_of_mem_filter hv
    · exact hv
  · have ha' := fun i => (restrictVarDom_domSet x₀ B y (a i)).mp (ha i)
    exact (restrictVarDom_domSet x₀ B y _).mpr
      ⟨hpoly.1 y hy a fun i => (ha' i).1, fun hyx =>
        hBsub_alg a (fun i => hyx ▸ (ha' i).1) fun i => (ha' i).2 hyx⟩
  · refine ⟨?_, IdemAlg.isSubalg_univ _, Set.subset_univ _, fun a j _ ha => ?_⟩
    · rintro _ ⟨rfl⟩ a ha
      refine (restrictVarDom_domSet x₀ B y.val _).mpr
        ⟨hpoly.1 y.val y.isLt _ fun i => (a i).property, fun hyx =>
          hBsub_alg (fun i => (a i).val) (fun i => hyx ▸ (a i).property) fun i =>
            ((restrictVarDom_domSet x₀ B y.val (a i).val).mp (ha i)).2 hyx⟩
    · refine (restrictVarDom_domSet x₀ B y.val _).mpr ⟨Subtype.property _, fun hyx => ?_⟩
      rw [eval_domWNUAlg_val]
      exact isAbsorbingInBy_eval_val htabs (fun i => hyx ▸ (a i).property) j fun i hij =>
        ((restrictVarDom_domSet x₀ B y.val (a i).val).mp (ha i hij)).2 hyx

/-- Two-sided filtering invariant: every constraint of `M` agrees with an equal-scope constraint of
`I` from above and retains every tuple whose coordinates lie in `M`'s current domains. -/
def ConstraintsFilteredFrom (d : ℕ) (M I : MultiSortedCSP) : Prop :=
  ∀ c ∈ M.constraints, ∃ c₀ ∈ I.constraints, ∃ hsc : c.scope = c₀.scope,
    (∀ u : Fin c.scope.length → Fin d,
      u ∈ c.relSet d → u ∘ Fin.cast (congrArg List.length hsc.symm) ∈ c₀.relSet d) ∧
    (∀ u : Fin c.scope.length → Fin d,
      u ∘ Fin.cast (congrArg List.length hsc.symm) ∈ c₀.relSet d →
      (∀ i : Fin c.scope.length, u i ∈ M.domSet d c.scope[i.val]) → u ∈ c.relSet d)

/-! ### Section 2: Absorption preservation across `closureRound` iterations -/

/-- Coordinatewise `t`-evaluation of one tuple from `c₀` and `k - 1` tuples from a filtered
constraint `c'` lands back in `c'` whenever every variable domain of `M` is `t`-absorbing in `I`. -/
theorem filtered_tuple_eval_mem {d m k : ℕ} [NeZero m]
    {I M : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {hpoly : I.HasPolymorphism d w} {hcc : I.IsCycleConsistent d}
    (hnum : M.numVars = I.numVars)
    (hsub : ∀ y : Fin I.numVars, M.domSet d y.val ⊆ I.domSet d y.val)
    {t : (IdemAlg.wnuSig m).toLanguage.Term (Fin k)}
    (htM : ∀ y : Fin I.numVars,
      (I.domWNUAlg d w hw_idem hpoly y).IsAbsorbingInBy t
        {a : I.domSet d y.val | a.val ∈ M.domSet d y.val} Set.univ)
    {c' c₀ : MultiConstraint} (hc'wf : c'.WellFormed d M.numVars) (hc₀ : c₀ ∈ I.constraints)
    (hsc : c'.scope = c₀.scope)
    (hup : ∀ u, u ∈ c'.relSet d → u ∘ Fin.cast (congrArg List.length hsc.symm) ∈ c₀.relSet d)
    (hdn : ∀ u, u ∘ Fin.cast (congrArg List.length hsc.symm) ∈ c₀.relSet d →
      (∀ i, u i ∈ M.domSet d c'.scope[i.val]) → u ∈ c'.relSet d)
    (us : Fin k → Fin c'.scope.length → Fin d) (j : Fin k)
    (h0 : us j ∘ Fin.cast (congrArg List.length hsc.symm) ∈ c₀.relSet d)
    (hM : ∀ r ≠ j, us r ∈ c'.relSet d ∧ ∀ i, us r i ∈ M.domSet d c'.scope[i.val]) :
    (fun i => (IdemAlg.wnuAlg m w hw_idem).eval t (fun r => us r i)) ∈ c'.relSet d := by
  refine hdn _ (eval_term_mem_of_isPolymorphism hw_idem (hpoly.2 c₀ hc₀) t fun r =>
    if hr : r = j then hr ▸ h0 else hup _ (hM r hr).1) fun i => ?_
  let z : Fin I.numVars := ⟨c'.scope[i.val], hnum ▸ hc'wf.1 _ (List.getElem_mem i.isLt)⟩
  exact isAbsorbingInBy_eval_val (htM z) (fun r => by
    by_cases hr : r = j
    · subst hr
      have hdom_i := (hcc.1.1 c₀ hc₀ _ h0).1 (i.cast (congrArg List.length hsc))
      have heq_u : (us r ∘ Fin.cast (congrArg List.length hsc.symm))
          (i.cast (congrArg List.length hsc)) = us r i :=
        congrArg (us r) (Fin.ext rfl)
      rw [heq_u] at hdom_i
      simpa only [z, hsc, Fin.val_cast] using hdom_i
    · exact hsub z ((hM r hr).2 i)) j fun r hr => (hM r hr).2 i

/-- Every valid path `q` over constraints filtered from `I` lifts to a single `I`-path `q₀` with
`pathRel d q ⊆ pathRel d q₀` such that, uniformly for every absorbing position `j : Fin k`,
`t`-evaluating one `q₀`-pair against `k - 1` `q`-pairs lands in `pathRel d q`. -/
theorem filtered_path_lift_eval {d m k : ℕ} [NeZero m]
    {I M : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hcc : I.IsCycleConsistent d) (hpoly : I.HasPolymorphism d w)
    (hnum : M.numVars = I.numVars)
    (hsub : ∀ y : Fin I.numVars, M.domSet d y.val ⊆ I.domSet d y.val)
    (t : (IdemAlg.wnuSig m).toLanguage.Term (Fin k))
    (htM : ∀ y : Fin I.numVars,
      (I.domWNUAlg d w hw_idem hpoly y).IsAbsorbingInBy t
        {a : I.domSet d y.val | a.val ∈ M.domSet d y.val} Set.univ)
    {cs₁ : List MultiConstraint}
    (hcwf₁ : ∀ c' ∈ cs₁, c'.WellFormed d M.numVars)
    (hfilt₁ : ConstraintsFilteredFrom d ⟨M.numVars, M.domains, cs₁⟩ I)
    (hmem_M : ∀ {c'}, c' ∈ cs₁ → ∀ {u}, u ∈ c'.relSet d →
      ∀ i : Fin c'.scope.length, u i ∈ M.domSet d c'.scope[i.val])
    {u v : ℕ} {q : List PathStep}
    (hq : ({ numVars := M.numVars, domains := M.domains, constraints := cs₁ } :
      MultiSortedCSP).IsPath u v q) :
    ∃ q₀ : List PathStep, I.IsPath u v q₀ ∧ pathRel d q ⊆ pathRel d q₀ ∧
      ∀ (j : Fin k) (xs ys : Fin k → Fin d),
        (∀ r ≠ j, (xs r, ys r) ∈ pathRel d q) →
        (xs j, ys j) ∈ pathRel d q₀ →
        ((IdemAlg.wnuAlg m w hw_idem).eval t xs,
          (IdemAlg.wnuAlg m w hw_idem).eval t ys) ∈ pathRel d q := by
  induction q generalizing u with
  | nil =>
    exact ⟨[], hq, fun _ h => h, fun j xs ys hne heq => by
      change (IdemAlg.wnuAlg m w hw_idem).eval t xs = (IdemAlg.wnuAlg m w hw_idem).eval t ys
      exact congrArg _ (funext fun r => if hr : r = j then hr ▸ heq else hne r hr)⟩
  | cons s qs ihq =>
    rcases hq with ⟨z, ⟨hc', ⟨hi, hsrc⟩, ⟨hj, hdst⟩⟩, hqs⟩
    obtain ⟨c₀, hc₀, hsc, hup, hdn⟩ := hfilt₁ s.constraint hc'
    obtain ⟨qs₀, hqs₀, hsub_qs, hcomb_qs⟩ := ihq hqs
    refine ⟨⟨c₀, s.srcPos, s.dstPos⟩ :: qs₀,
      ⟨z, ⟨hc₀, ⟨congrArg List.length hsc ▸ hi, by simpa only [← hsc] using hsrc⟩,
        ⟨congrArg List.length hsc ▸ hj, by simpa only [← hsc] using hdst⟩⟩, hqs₀⟩,
      fun ⟨a, b⟩ ⟨c, ⟨_, _, tu, htu, ha, hc⟩, hcb⟩ =>
        ⟨c, ⟨congrArg List.length hsc ▸ hi, congrArg List.length hsc ▸ hj,
          tu ∘ Fin.cast (congrArg List.length hsc.symm), hup tu htu, ha, hc⟩,
          hsub_qs hcb⟩,
      fun j xs ys hne heq => ?_⟩
    obtain ⟨wj, ⟨_, _, u₀, hu₀, hxj, hwj⟩, htj⟩ := heq
    have hex : ∀ r : Fin k, ∃ (wr : Fin d) (ur : Fin s.constraint.scope.length → Fin d),
        ur ⟨s.srcPos, hi⟩ = xs r ∧ ur ⟨s.dstPos, hj⟩ = wr ∧
        (r ≠ j → ur ∈ s.constraint.relSet d ∧
          (∀ l, ur l ∈ M.domSet d s.constraint.scope[l.val]) ∧ (wr, ys r) ∈ pathRel d qs) ∧
        (r = j → ur ∘ Fin.cast (congrArg List.length hsc.symm) ∈ c₀.relSet d ∧
          (wr, ys r) ∈ pathRel d qs₀) := fun r => by
      by_cases hr : r = j
      · subst hr
        exact ⟨wj, u₀ ∘ Fin.cast (congrArg List.length hsc), hxj, hwj,
          fun h => (h rfl).elim, fun _ =>
            ⟨by rwa [show (u₀ ∘ Fin.cast (congrArg List.length hsc)) ∘
              Fin.cast (congrArg List.length hsc.symm) = u₀ from
                funext fun _ => congrArg u₀ (Fin.ext rfl)], htj⟩⟩
      · obtain ⟨wr, ⟨_, _, ur, hur, hxr, hwr⟩, htr⟩ := hne r hr
        exact ⟨wr, ur, hxr, hwr, fun _ => ⟨hur, hmem_M hc' hur, htr⟩, fun h => (hr h).elim⟩
    choose ws us hus_s hus_d hus_ne hus_eq using hex
    exact ⟨_, ⟨hi, hj, _, filtered_tuple_eval_mem (hcc := hcc) hnum hsub htM
        (hcwf₁ _ hc') hc₀ hsc hup hdn us j (hus_eq j rfl).1
        (fun r hr => ⟨(hus_ne r hr).1, (hus_ne r hr).2.1⟩),
        congrArg _ (funext hus_s), congrArg _ (funext hus_d)⟩,
      hcomb_qs j ws ys (fun r hr => (hus_ne r hr).2.2) (hus_eq j rfl).2⟩

/-- Filtering a single constraint against `M.domains` preserves the two-sided filtering invariant
from a cycle-consistent instance `I`. -/
theorem filterConstraint_filteredFrom {d : ℕ} {I M : MultiSortedCSP}
    (hcc : I.IsCycleConsistent d) {c c₀ : MultiConstraint} (hcwf : c.WellFormed d M.numVars)
    (hc₀ : c₀ ∈ I.constraints) (hsc : c.scope = c₀.scope)
    (hup : ∀ u, u ∈ c.relSet d → u ∘ Fin.cast (congrArg List.length hsc.symm) ∈ c₀.relSet d)
    (hdn : ∀ u, u ∘ Fin.cast (congrArg List.length hsc.symm) ∈ c₀.relSet d →
      (∀ i, u i ∈ M.domSet d c.scope[i.val]) → u ∈ c.relSet d) :
    let c' := filterConstraint d M.domains c
    (∀ u, u ∈ c'.relSet d → u ∘ Fin.cast (congrArg List.length hsc.symm) ∈ c₀.relSet d) ∧
    (∀ u, u ∘ Fin.cast (congrArg List.length hsc.symm) ∈ c₀.relSet d →
      (∀ i, u i ∈ M.domSet d c.scope[i.val]) → u ∈ c'.relSet d) :=
  ⟨fun u hu => hup u (((filterConstraint_spec M.domains hcwf).2 u).mp hu).1,
   fun u hu0 huM => ((filterConstraint_spec M.domains hcwf).2 u).mpr
    ⟨hdn u hu0 huM, huM, fun i j hij =>
      (hcc.1.1 c₀ hc₀ _ hu0).2 (i.cast (congrArg List.length hsc))
        (j.cast (congrArg List.length hsc)) (by simpa only [← hsc, Fin.val_cast] using hij)⟩⟩

/-- Mapping `filterConstraint d M.domains` across all constraints preserves
`ConstraintsFilteredFrom`. -/
theorem ConstraintsFilteredFrom.map_filterConstraint {d : ℕ} {I M : MultiSortedCSP}
    (hcc : I.IsCycleConsistent d) (hwfM : M.WellFormed d) (hfilt : ConstraintsFilteredFrom d M I) :
    ConstraintsFilteredFrom d
      ⟨M.numVars, M.domains, M.constraints.map (filterConstraint d M.domains)⟩ I := by
  intro c' hc'
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
  obtain ⟨c₀, hc₀, hsc, hup, hdn⟩ := hfilt c hc
  exact ⟨c₀, hc₀, hsc, filterConstraint_filteredFrom hcc (hwfM.2.2 c hc) hc₀ hsc hup hdn⟩

/-- Every tuple surviving `filterConstraint d M.domains` takes all coordinates in `M.domSet`. -/
theorem mem_domSet_of_mem_map_filterConstraint {d : ℕ} {M : MultiSortedCSP} (hwfM : M.WellFormed d)
    {c' : MultiConstraint} (hc' : c' ∈ M.constraints.map (filterConstraint d M.domains))
    {u : Fin c'.scope.length → Fin d} (hu : u ∈ c'.relSet d) (i : Fin c'.scope.length) :
    u i ∈ M.domSet d c'.scope[i.val] := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
  exact (((filterConstraint_spec M.domains (hwfM.2.2 c hc)).2 u).mp hu).2.1 i

/-- If `k - 1` inputs of `t` extend to tuples of a filtered constraint `c'` at position `i`, then
so does `t` evaluated on all `k` inputs (using 1-consistency of `I` at the remaining position). -/
theorem filtered_constraint_eval_ext {d m k : ℕ} [NeZero m]
    {I M : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {hpoly : I.HasPolymorphism d w} {hcc : I.IsCycleConsistent d}
    (hwfM : M.WellFormed d) (hnum : M.numVars = I.numVars)
    (hsub : ∀ y : Fin I.numVars, M.domSet d y.val ⊆ I.domSet d y.val)
    {t : (IdemAlg.wnuSig m).toLanguage.Term (Fin k)}
    (htM : ∀ y : Fin I.numVars,
      (I.domWNUAlg d w hw_idem hpoly y).IsAbsorbingInBy t
        {a : I.domSet d y.val | a.val ∈ M.domSet d y.val} Set.univ)
    {c' c₀ : MultiConstraint} (hc' : c' ∈ M.constraints.map (filterConstraint d M.domains))
    (hc₀ : c₀ ∈ I.constraints) (hsc : c'.scope = c₀.scope)
    (hup : ∀ u, u ∈ c'.relSet d → u ∘ Fin.cast (congrArg List.length hsc.symm) ∈ c₀.relSet d)
    (hdn : ∀ u, u ∘ Fin.cast (congrArg List.length hsc.symm) ∈ c₀.relSet d →
      (∀ i, u i ∈ M.domSet d c'.scope[i.val]) → u ∈ c'.relSet d)
    {y : Fin I.numVars} {i : Fin c'.scope.length} (hi : c'.scope[i.val] = y.val)
    (x : Fin k → I.domSet d y.val) (j : Fin k)
    (hx : ∀ r ≠ j, ∃ u ∈ c'.relSet d, u i = (x r).val) :
    ∃ u ∈ c'.relSet d, u i = ((I.domWNUAlg d w hw_idem hpoly y).eval t x).val := by
  have hex : ∀ r : Fin k, ∃ u : Fin c'.scope.length → Fin d,
      u i = (x r).val ∧
      (r ≠ j → u ∈ c'.relSet d ∧ ∀ l, u l ∈ M.domSet d c'.scope[l.val]) ∧
      (r = j → u ∘ Fin.cast (congrArg List.length hsc.symm) ∈ c₀.relSet d) := fun r => by
    by_cases hr : r = j
    · subst hr
      obtain ⟨u₀, hu₀, hu₀i⟩ := hcc.1.2 c₀ hc₀ (i.cast (congrArg List.length hsc)) (x r).val
        (by simpa only [← hsc, Fin.val_cast, hi] using (x r).property)
      exact ⟨u₀ ∘ Fin.cast (congrArg List.length hsc), hu₀i, fun h => (h rfl).elim, fun _ => by
        rwa [show (u₀ ∘ Fin.cast (congrArg List.length hsc)) ∘
          Fin.cast (congrArg List.length hsc.symm) = u₀ from
            funext fun _ => congrArg u₀ (Fin.ext rfl)]⟩
    · obtain ⟨u, hu, hui⟩ := hx r hr
      exact ⟨u, hui, fun _ => ⟨hu, mem_domSet_of_mem_map_filterConstraint hwfM hc' hu⟩,
        fun h => (hr h).elim⟩
  choose us hus_i hus_ne hus_eq using hex
  exact ⟨_, filtered_tuple_eval_mem (hcc := hcc) hnum hsub htM
      ((closureRound_wellFormed hwfM).2.2 c' hc') hc₀ hsc hup hdn us j (hus_eq j rfl) hus_ne,
    (congrArg _ (funext hus_i)).trans (eval_domWNUAlg_val hw_idem hpoly y t x).symm⟩

/-- One step of `closureRound d` preserves `ConstraintsFilteredFrom` and `t`-absorption on every
variable domain. -/
theorem closureRound_step_preserves_isAbsorbingInBy {d m k : ℕ} [NeZero m]
    {I M : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hcc : I.IsCycleConsistent d) (hpoly : I.HasPolymorphism d w)
    (hwfM : M.WellFormed d) (hnum : M.numVars = I.numVars)
    (hsub : ∀ y : Fin I.numVars, M.domSet d y.val ⊆ I.domSet d y.val)
    (hfilt : ConstraintsFilteredFrom d M I)
    (t : (IdemAlg.wnuSig m).toLanguage.Term (Fin k))
    (htM : ∀ y : Fin I.numVars,
      (I.domWNUAlg d w hw_idem hpoly y).IsAbsorbingInBy t
        {a : I.domSet d y.val | a.val ∈ M.domSet d y.val} Set.univ)
    (hpolyM' : (closureRound d M).HasPolymorphism d w) :
    let M' := closureRound d M
    ConstraintsFilteredFrom d M' I ∧
    (∀ y : Fin I.numVars,
      (I.domWNUAlg d w hw_idem hpoly y).IsAbsorbingInBy t
        {a : I.domSet d y.val | a.val ∈ M'.domSet d y.val} Set.univ) := by
  let M₁ : MultiSortedCSP :=
    ⟨M.numVars, M.domains, M.constraints.map (filterConstraint d M.domains)⟩
  have hfilt₁ := hfilt.map_filterConstraint hcc hwfM
  have hcwf₁ := (closureRound_wellFormed hwfM).2.2
  refine ⟨fun c' hc' => let ⟨c₀, hc₀, hsc, hup, hdn⟩ := hfilt₁ c' hc'
      ⟨c₀, hc₀, hsc, hup, fun u hu0 huM =>
        hdn u hu0 fun i => closureRound_domSet_subset d M _ (huM i)⟩,
    fun y => ⟨by rintro _ ⟨rfl⟩ a ha; exact hpolyM'.1 y.val (hnum.symm ▸ y.isLt) _ ha,
      IdemAlg.isSubalg_univ _, Set.subset_univ _, fun a j _ ha => ?_⟩⟩
  have ha' (r : Fin k) (hr : r ≠ j) := mem_domSet_closureRound_iff.mp (ha r hr)
  refine mem_domSet_closureRound_iff.mpr ⟨by
      rw [eval_domWNUAlg_val]
      exact isAbsorbingInBy_eval_val (htM y) (fun r => (a r).property) j fun r hr => (ha' r hr).1,
    (arcConsistentAt_eq_true_iff hcwf₁ y.val _).mpr fun c' hc' i hi => by
      obtain ⟨c₀, hc₀, hsc, hup, hdn⟩ := hfilt₁ c' hc'
      exact filtered_constraint_eval_ext (hcc := hcc) hwfM hnum hsub htM hc' hc₀ hsc hup hdn hi a j
        fun r hr => (arcConsistentAt_eq_true_iff hcwf₁ y.val (a r).val).mp (ha' r hr).2.1 c' hc' i
          hi,
    (cycleConsistentAt_eq_true_iff d M₁ hcwf₁ y.val _).mpr fun p hp => by
      obtain ⟨p₀, hp₀, _, hcomb⟩ := filtered_path_lift_eval hw_idem hcc hpoly hnum hsub t htM
        hcwf₁ hfilt₁ (fun {_} hc' {_} hu => mem_domSet_of_mem_map_filterConstraint hwfM hc' hu) hp
      rw [eval_domWNUAlg_val]
      exact hcomb j (fun r => (a r).val) (fun r => (a r).val)
        (fun r hr =>
          (cycleConsistentAt_eq_true_iff d M₁ hcwf₁ y.val (a r).val).mp (ha' r hr).2.2 p hp)
        (hcc.2 y.val y.isLt (a j).val (a j).property p₀ hp₀)⟩

/-- Iterating `closureRound d` preserves well-formedness, `w`-invariance, `numVars`, domain
containment in `I`, `ConstraintsFilteredFrom`, and `t`-absorption on every variable domain. -/
theorem closureRound_iter_preserves_isAbsorbingInBy {d m k : ℕ} [NeZero m]
    {I M₀ : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hcc : I.IsCycleConsistent d) (hpoly : I.HasPolymorphism d w)
    (hwf₀ : M₀.WellFormed d) (hpoly₀ : M₀.HasPolymorphism d w) (hnum₀ : M₀.numVars = I.numVars)
    (hsub₀ : ∀ y : Fin I.numVars, M₀.domSet d y.val ⊆ I.domSet d y.val)
    (hfilt₀ : ConstraintsFilteredFrom d M₀ I)
    (t : (IdemAlg.wnuSig m).toLanguage.Term (Fin k))
    (ht₀ : ∀ y : Fin I.numVars,
      (I.domWNUAlg d w hw_idem hpoly y).IsAbsorbingInBy t
        {a : I.domSet d y.val | a.val ∈ M₀.domSet d y.val} Set.univ) (n : ℕ) :
    let M := (closureRound d)^[n] M₀
    M.WellFormed d ∧ M.HasPolymorphism d w ∧ M.numVars = I.numVars ∧
    (∀ y : Fin I.numVars, M.domSet d y.val ⊆ I.domSet d y.val) ∧
    ConstraintsFilteredFrom d M I ∧
    ∀ y : Fin I.numVars,
      (I.domWNUAlg d w hw_idem hpoly y).IsAbsorbingInBy t
        {a : I.domSet d y.val | a.val ∈ M.domSet d y.val} Set.univ := by
  induction n with
  | zero => exact ⟨hwf₀, hpoly₀, hnum₀, hsub₀, hfilt₀, ht₀⟩
  | succ n ih =>
    obtain ⟨hwfM, hpolyM, hnumM, hsubM, hfiltM, htM⟩ := ih
    rw [Function.iterate_succ_apply']
    have hpolyM' := closureRound_preserves_polymorphism hwfM hpolyM
    have ⟨hfilt', ht'⟩ := closureRound_step_preserves_isAbsorbingInBy hw_idem hcc hpoly
      hwfM hnumM hsubM hfiltM t htM hpolyM'
    exact ⟨closureRound_wellFormed hwfM, hpolyM', hnumM,
      fun y => (closureRound_domSet_subset d _ y.val).trans (hsubM y), hfilt', ht'⟩

/-- Specification of cycle-consistency closure after restricting `x₀` to a `t`-absorbing subdomain
`B`: establishes cycle-consistency, shrinks every domain within `I` (with `x₀` inside `B`), and
propagates `t`-absorption to every variable domain. -/
theorem restrictVarDom_cycleConsistentClosure_spec {d m k : ℕ} [NeZero m]
    {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hcc : I.IsCycleConsistent d) (hpoly : I.HasPolymorphism d w)
    (x₀ : Fin I.numVars) {B : Set (Fin d)}
    (t : (IdemAlg.wnuSig m).toLanguage.Term (Fin k))
    (htabs : (I.domWNUAlg d w hw_idem hpoly x₀).IsAbsorbingInBy t
      {a : I.domSet d x₀.val | a.val ∈ B} Set.univ) :
    let I_B := (restrictVarDom d I x₀ B).cycleConsistentClosure d
    I_B.IsCycleConsistent d ∧
    (∀ y : Fin I.numVars, I_B.domSet d y.val ⊆ I.domSet d y.val) ∧
    I_B.domSet d x₀.val ⊆ B ∧
    (∀ y : Fin I.numVars,
      (I.domWNUAlg d w hw_idem hpoly y).IsAbsorbingInBy t
        {a : I.domSet d y.val | a.val ∈ I_B.domSet d y.val} Set.univ) := by
  let R := restrictVarDom d I x₀ B
  obtain ⟨hwfR, hpolyR, htR⟩ := restrictVarDom_spec hw_idem hwf hpoly x₀ t htabs
  have hccB := (R.cycleConsistentClosure_spec d hwfR).2.1
  have hsubR (y : ℕ) : R.domSet d y ⊆ I.domSet d y :=
    fun a ha => ((restrictVarDom_domSet x₀ B y a).mp ha).1
  have hfiltR : ConstraintsFilteredFrom d R I :=
    fun c hc => ⟨c, hc, rfl, fun _ h => h, fun _ h _ => h⟩
  have htB := (closureRound_iter_preserves_isAbsorbingInBy hw_idem hcc hpoly
    hwfR hpolyR rfl (fun y => hsubR y.val) hfiltR t htR (R.numVars * d + 1)).2.2.2.2.2
  exact ⟨hccB, fun y => ((cycleConsistentClosure_monotone_spec d R).1 y.val).trans (hsubR y.val),
    fun a ha => ((restrictVarDom_domSet x₀ B x₀.val a).mp
      ((cycleConsistentClosure_monotone_spec d R).1 x₀.val ha)).2 rfl, htB⟩

/-! ### Section 3: Binary-absorption nonemptiness survival across closure rounds -/

/-- A constraint filtered from a locally nonempty cycle-consistent `w`-invariant instance `J`
onto nonempty binary `t`-absorbing subdomains `M` remains nonempty. -/
theorem filtered_constraint_nonempty {d m : ℕ} [NeZero m]
    {J M : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hcc : J.IsCycleConsistent d) (hpoly : J.HasPolymorphism d w)
    (hnumM : M.numVars = J.numVars)
    (hsubM : ∀ y : Fin J.numVars, M.domSet d y.val ⊆ J.domSet d y.val)
    (hneM : ∀ y : Fin J.numVars, (M.domSet d y.val).Nonempty)
    {t : (IdemAlg.wnuSig m).toLanguage.Term (Fin 2)}
    (htM : ∀ y : Fin J.numVars,
      (J.domWNUAlg d w hw_idem hpoly y).IsAbsorbingInBy t
        {a : J.domSet d y.val | a.val ∈ M.domSet d y.val} Set.univ)
    {c' c₀ : MultiConstraint} (hc'wf : c'.WellFormed d M.numVars)
    (hc₀ : c₀ ∈ J.constraints) (hc₀_ne : (c₀.relSet d).Nonempty)
    (hsc : c'.scope = c₀.scope)
    (hdn : ∀ u, u ∘ Fin.cast (congrArg List.length hsc.symm) ∈ c₀.relSet d →
      (∀ i, u i ∈ M.domSet d c'.scope[i.val]) → u ∈ c'.relSet d) :
    (c'.relSet d).Nonempty := by
  have hpref (k : ℕ) : ∃ u ∈ c₀.relSet d, ∀ i : Fin c'.scope.length, i.val < k →
      u (i.cast (congrArg List.length hsc)) ∈ M.domSet d c'.scope[i.val] := by
    induction k with
    | zero =>
      obtain ⟨u, hu⟩ := hc₀_ne
      exact ⟨u, hu, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ihk =>
      obtain ⟨u₁, hu₁, hlt⟩ := ihk
      by_cases hk : k < c'.scope.length
      · let xk : Fin J.numVars := ⟨c'.scope[k], hnumM ▸ hc'wf.1 _ (List.getElem_mem hk)⟩
        obtain ⟨a, ha⟩ := hneM xk
        let kc := (⟨k, hk⟩ : Fin c'.scope.length).cast (congrArg List.length hsc)
        have hsc_k : c₀.scope[kc.val] = xk.val := by simp only [xk, hsc, kc, Fin.val_cast]
        obtain ⟨u₂, hu₂, h2k⟩ := hcc.1.2 c₀ hc₀ kc a (hsc_k ▸ hsubM xk ha)
        refine ⟨fun l => (IdemAlg.wnuAlg m w hw_idem).eval t ![u₁ l, u₂ l],
          eval_term_mem_of_isPolymorphism hw_idem (hpoly.2 c₀ hc₀) t
            (fun | 0 => hu₁ | 1 => hu₂), fun i hi => ?_⟩
        let xi : Fin J.numVars := ⟨c'.scope[i.val], hnumM ▸ hc'wf.1 _ (List.getElem_mem i.isLt)⟩
        let ic := i.cast (congrArg List.length hsc)
        have hdom (r : Fin 2) : ![u₁ ic, u₂ ic] r ∈ J.domSet d xi.val := by
          fin_cases r
          · change u₁ ic ∈ J.domSet d xi.val
            simpa only [xi, hsc, ic, Fin.val_cast] using (hcc.1.1 c₀ hc₀ u₁ hu₁).1 ic
          · change u₂ ic ∈ J.domSet d xi.val
            simpa only [xi, hsc, ic, Fin.val_cast] using (hcc.1.1 c₀ hc₀ u₂ hu₂).1 ic
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | hEq
        · exact isAbsorbingInBy_eval_val (htM xi) hdom 1
            (fun | 0 => fun _ => hlt i hik | 1 => fun h => (h rfl).elim)
        · have hi_eq : i = ⟨k, hk⟩ := Fin.ext hEq
          subst hi_eq
          exact isAbsorbingInBy_eval_val (htM xk) hdom 0
            (fun | 0 => fun h => (h rfl).elim | 1 => fun _ => h2k.symm ▸ ha)
      · exact ⟨u₁, hu₁, fun i hi => hlt i (by omega)⟩
  obtain ⟨u₀, hu₀, hdom⟩ := hpref c'.scope.length
  exact ⟨u₀ ∘ Fin.cast (congrArg List.length hsc),
    hdn _ (by
      have hEq : (u₀ ∘ Fin.cast (congrArg List.length hsc)) ∘
          Fin.cast (congrArg List.length hsc.symm) = u₀ :=
        funext fun _ => congrArg u₀ (Fin.ext rfl)
      rwa [hEq]) fun i => hdom i i.isLt⟩

/-- Along any valid path `q` over nonempty constraints filtered from a cycle-consistent
`w`-invariant instance `J` onto nonempty binary `t`-absorbing subdomains `M`, `pathRel d q`
admits a pair `(a, b)` in `J.domSet d u × J.domSet d v`. -/
theorem filtered_path_nonempty {d m : ℕ} [NeZero m]
    {J M : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hcc : J.IsCycleConsistent d) (hpoly : J.HasPolymorphism d w)
    (hnumM : M.numVars = J.numVars)
    (hsubM : ∀ y : Fin J.numVars, M.domSet d y.val ⊆ J.domSet d y.val)
    (hneM : ∀ y : Fin J.numVars, (M.domSet d y.val).Nonempty)
    {t : (IdemAlg.wnuSig m).toLanguage.Term (Fin 2)}
    (htM : ∀ y : Fin J.numVars,
      (J.domWNUAlg d w hw_idem hpoly y).IsAbsorbingInBy t
        {a : J.domSet d y.val | a.val ∈ M.domSet d y.val} Set.univ)
    {cs₁ : List MultiConstraint}
    (hcwf₁ : ∀ c' ∈ cs₁, c'.WellFormed d M.numVars)
    (hfilt₁ : ConstraintsFilteredFrom d ⟨M.numVars, M.domains, cs₁⟩ J)
    (hmem_M : ∀ {c'}, c' ∈ cs₁ → ∀ {u}, u ∈ c'.relSet d →
      ∀ i : Fin c'.scope.length, u i ∈ M.domSet d c'.scope[i.val])
    (hcne₁ : ∀ {c'}, c' ∈ cs₁ → (c'.relSet d).Nonempty)
    {u v : ℕ} (hu : u < J.numVars) {q : List PathStep}
    (hq : ({ numVars := M.numVars, domains := M.domains, constraints := cs₁ } :
      MultiSortedCSP).IsPath u v q) :
    ∃ a b : Fin d, a ∈ J.domSet d u ∧ b ∈ J.domSet d v ∧ (a, b) ∈ pathRel d q := by
  let M₁ : MultiSortedCSP := ⟨M.numVars, M.domains, cs₁⟩
  induction q generalizing u with
  | nil =>
    obtain ⟨a, ha⟩ := hneM ⟨u, hu⟩
    exact ⟨a, a, hsubM _ ha, hq ▸ hsubM _ ha, rfl⟩
  | cons s qs ihq =>
    rcases hq with ⟨z, ⟨hc', ⟨hi, hsrc⟩, ⟨hj, hdst⟩⟩, hqs⟩
    obtain ⟨t₁, ht₁⟩ := hcne₁ hc'
    have hz : z < J.numVars := hnumM ▸ hdst ▸ (hcwf₁ _ hc').1 _ (List.getElem_mem hj)
    have ha₁ : t₁ ⟨s.srcPos, hi⟩ ∈ J.domSet d u :=
      hsubM ⟨u, hu⟩ (hsrc ▸ hmem_M hc' ht₁ ⟨s.srcPos, hi⟩)
    have hb₁ : t₁ ⟨s.dstPos, hj⟩ ∈ J.domSet d z :=
      hsubM ⟨z, hz⟩ (hdst ▸ hmem_M hc' ht₁ ⟨s.dstPos, hj⟩)
    obtain ⟨b₂, c₂, hb₂, hc₂, hq₂⟩ := ihq hz hqs
    obtain ⟨s₀, hs₀, _, hcomb_s⟩ := filtered_path_lift_eval hw_idem hcc hpoly hnumM hsubM t htM
      hcwf₁ hfilt₁ hmem_M (u := u) (v := z) (q := [s])
      ⟨z, ⟨hc', ⟨hi, hsrc⟩, ⟨hj, hdst⟩⟩, rfl⟩
    obtain ⟨qs₀, hqs₀, _, hcomb_qs⟩ := filtered_path_lift_eval hw_idem hcc hpoly hnumM hsubM t
      htM hcwf₁ hfilt₁ hmem_M hqs
    obtain ⟨a₀, ha₀⟩ := exists_mem_pathRel_of_is1Consistent hcc.1 hs₀.reverse hb₂
    obtain ⟨c₀, hc₀⟩ := exists_mem_pathRel_of_is1Consistent hcc.1 hqs₀ hb₁
    have hstep' := hcomb_s 0 ![a₀, t₁ ⟨s.srcPos, hi⟩] ![b₂, t₁ ⟨s.dstPos, hj⟩]
      (fun | 0 => fun h => (h rfl).elim
           | 1 => fun _ => ⟨t₁ ⟨s.dstPos, hj⟩, ⟨hi, hj, t₁, ht₁, rfl, rfl⟩, rfl⟩)
      (mem_pathRel_reverse_iff.mp ha₀)
    have htail' := hcomb_qs 1 ![b₂, t₁ ⟨s.dstPos, hj⟩] ![c₂, c₀]
      (fun | 0 => fun _ => hq₂ | 1 => fun h => (h rfl).elim) hc₀
    obtain ⟨wmid, hwstep, hwnil⟩ := hstep'
    change wmid = (IdemAlg.wnuAlg m w hw_idem).eval t ![b₂, t₁ ⟨s.dstPos, hj⟩] at hwnil
    rw [hwnil] at hwstep
    have heval_dom (x : Fin J.numVars) {a b : Fin d}
        (ha : a ∈ J.domSet d x.val) (hb : b ∈ J.domSet d x.val) :
        (IdemAlg.wnuAlg m w hw_idem).eval t ![a, b] ∈ J.domSet d x.val := by
      have h := eval_domWNUAlg_val hw_idem hpoly x t ![(⟨a, ha⟩ : J.domSet d x.val), ⟨b, hb⟩]
      have hEq : (fun j : Fin 2 =>
          (![(⟨a, ha⟩ : J.domSet d x.val), ⟨b, hb⟩] j).val) = ![a, b] :=
        funext fun | 0 | 1 => rfl
      rw [hEq] at h
      exact h ▸ Subtype.property _
    have hv_lt : v < J.numVars := by
      cases qs with
      | nil => exact hqs ▸ hz
      | cons s' qs' =>
        exact hnumM ▸ (M₁.isPath_endpoints_lt (fun c hc => (hcwf₁ c hc).1) hqs
          (List.cons_ne_nil s' qs')).2
    exact ⟨_, _, heval_dom ⟨u, hu⟩ (mem_domSet_of_mem_pathRel hcc.1 hs₀.reverse hb₂ ha₀) ha₁,
      heval_dom ⟨v, hv_lt⟩ hc₂ (mem_domSet_of_mem_pathRel hcc.1 hqs₀ hb₁ hc₀), _, hwstep, htail'⟩

/-- Single `closureRound` step preserves domain nonemptiness under nonempty binary `t`-absorbing
subdomains `M` filtered from `J`. -/
theorem closureRound_binAbs_dom_nonempty {d m : ℕ} [NeZero m]
    {J M : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hcc : J.IsCycleConsistent d) (hpoly : J.HasPolymorphism d w)
    (hwfM : M.WellFormed d) (hpolyM : M.HasPolymorphism d w) (hnumM : M.numVars = J.numVars)
    (hsubM : ∀ y : Fin J.numVars, M.domSet d y.val ⊆ J.domSet d y.val)
    (hneM : ∀ y : Fin J.numVars, (M.domSet d y.val).Nonempty)
    {t : (IdemAlg.wnuSig m).toLanguage.Term (Fin 2)}
    (htM : ∀ y : Fin J.numVars,
      (J.domWNUAlg d w hw_idem hpoly y).IsAbsorbingInBy t
        {a : J.domSet d y.val | a.val ∈ M.domSet d y.val} Set.univ)
    (hfilt₁ : ConstraintsFilteredFrom d
      ⟨M.numVars, M.domains, M.constraints.map (filterConstraint d M.domains)⟩ J)
    (hcne₁ : ∀ {c'}, c' ∈ M.constraints.map (filterConstraint d M.domains) →
      (c'.relSet d).Nonempty)
    (y : Fin J.numVars) :
    ((closureRound d M).domSet d y.val).Nonempty := by
  let M₁ : MultiSortedCSP :=
    ⟨M.numVars, M.domains, M.constraints.map (filterConstraint d M.domains)⟩
  have hcwf₁ := (closureRound_wellFormed hwfM).2.2
  have hpolyM₁ : M₁.HasPolymorphism d w :=
    ⟨hpolyM.1, fun c' hc' => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      exact isPolymorphism_filterConstraint (hpolyM.2 c hc) fun x hx =>
        hpolyM.1 x ((hwfM.2.2 c hc).1 x hx)⟩
  have hmem_M {c'} (hc' : c' ∈ M₁.constraints) {u} :=
    mem_domSet_of_mem_map_filterConstraint hwfM hc' (u := u)
  obtain ⟨a₀, ha₀⟩ := hneM y
  let A_y := J.domWNUAlg d w hw_idem hpoly y
  let hfin := Set.toFinite {S | S.Nonempty ∧ A_y.IsAbsorbingInBy t S Set.univ}
  obtain ⟨a, haF⟩ := IdemAlg.helly_of_isAbsorbingInBy (s := hfin.toFinset) id
    (fun _ hS => (hfin.mem_toFinset.mp hS).2) fun u hu hc => u.eq_empty_or_nonempty.elim
      (fun he => ⟨⟨a₀, hsubM y ha₀⟩, fun _ h => (Finset.notMem_empty _ (he ▸ h)).elim⟩)
      fun ⟨S, hSu⟩ => (hfin.mem_toFinset.mp (hu hSu)).1.imp fun _ hb _ hT =>
        Finset.card_le_one.mp hc _ hT _ hSu ▸ hb
  have haAll S hne hA := haF S (hfin.mem_toFinset.mpr ⟨hne, hA⟩)
  have haM : a.val ∈ M.domSet d y.val :=
    haAll {a : J.domSet d y.val | a.val ∈ M.domSet d y.val} ⟨⟨a₀, hsubM y ha₀⟩, ha₀⟩ (htM y)
  have harc : arcConsistentAt d M₁ y.val a.val = true := by
    refine (arcConsistentAt_eq_true_iff hcwf₁ y.val a).mpr fun c' hc' i hi => ?_
    obtain ⟨c₀, hc₀, hsc, hup, hdn⟩ := hfilt₁ c' hc'
    obtain ⟨u_ne, hu_ne⟩ := hcne₁ hc'
    exact haAll {b : J.domSet d y.val | ∃ u ∈ c'.relSet d, u i = b.val}
      ⟨⟨u_ne i, hsubM y (hi ▸ hmem_M hc' hu_ne i)⟩, u_ne, hu_ne, rfl⟩
      ⟨fun _ f x hx => by
        choose us hus hui using hx
        rcases f with ⟨rfl⟩
        exact ⟨fun l => w fun r => us r l, hpolyM₁.2 c' hc' _ hus, congrArg w (funext hui)⟩,
       IdemAlg.isSubalg_univ _, Set.subset_univ _, fun x j _ hx =>
        filtered_constraint_eval_ext (hcc := hcc) hwfM hnumM hsubM htM hc' hc₀ hsc hup hdn hi x j
          hx⟩
  have hcyc : cycleConsistentAt d M₁ y.val a.val = true := by
    refine (cycleConsistentAt_eq_true_iff d M₁ hcwf₁ y.val a).mpr fun p hp => ?_
    obtain ⟨p₀, hp₀, hsub_p, hcomb_p⟩ := filtered_path_lift_eval hw_idem hcc hpoly hnumM hsubM
      t htM hcwf₁ hfilt₁ hmem_M hp
    let P : SetRel (J.domSet d y.val) (J.domSet d y.val) := {q | (q.1.val, q.2.val) ∈ pathRel d p₀}
    let Q : SetRel (J.domSet d y.val) (J.domSet d y.val) := {q | (q.1.val, q.2.val) ∈ pathRel d p}
    have hpathSub {K : MultiSortedCSP} {q} (hK : K.HasPolymorphism d w)
        (hq : K.IsPath y.val y.val q) :
        (A_y.prod A_y).IsSubalg {r | (r.1.val, r.2.val) ∈ pathRel d q} := fun
      | _, ⟨rfl⟩, x, hx =>
        isPolymorphism_pathRel hK.2 hq (fun r => fun | 0 => (x r).1.val | 1 => (x r).2.val) hx
    have hQ : (A_y.prod A_y).IsAbsorbingInBy t Q P :=
      ⟨hpathSub hpolyM₁ hp, hpathSub hpoly hp₀, fun _ h => hsub_p h, fun x j hxP hxQ => by
        rw [IdemAlg.eval_prod]
        simpa only [Q, Set.mem_ofPred_eq, eval_domWNUAlg_val, Function.comp_apply] using
          hcomb_p j (fun r => (x r).1.val) (fun r => (x r).2.val) hxQ (hxP j)⟩
    obtain ⟨b₁, b₂, hb₁, hb₂, hrel⟩ := filtered_path_nonempty hw_idem hcc hpoly hnumM hsubM hneM
      htM hcwf₁ hfilt₁ hmem_M hcne₁ y.isLt hp
    exact haAll {b : J.domSet d y.val | (b.val, b.val) ∈ pathRel d p}
      (IdemAlg.exists_diag_mem_of_isBinAbsorbing_refl A_y
        (fun z => hcc.2 y.val y.isLt z.val z.property p₀ hp₀) hQ ⟨(⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩), hrel⟩)
      ⟨(hpathSub hpolyM₁ hp).preimage (fun b => (b, b)) fun _ _ => rfl,
       IdemAlg.isSubalg_univ _, Set.subset_univ _, fun x j _ hx => by
        simpa only [Set.mem_ofPred_eq, eval_domWNUAlg_val] using hcomb_p j (fun r => (x r).val)
          (fun r => (x r).val) hx (hcc.2 y.val y.isLt (x j).val (x j).property p₀ hp₀)⟩
  exact ⟨a.val, mem_domSet_closureRound_iff.mpr ⟨haM, harc, hcyc⟩⟩

/-- Iterating `closureRound d` after binary-absorbing restriction preserves domain nonemptiness,
two-sided `J`-to-`M` constraint coverage, and constraint nonemptiness. -/
theorem closureRound_iter_binAbs_nonempty_cov {d m : ℕ} [NeZero m] {J : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : J.WellFormed d) (hloc : J.isLocallyNonempty = true)
    (hcc : J.IsCycleConsistent d) (hpoly : J.HasPolymorphism d w)
    (x₀ : Fin J.numVars) {B : Set (J.domSet d x₀.val)} (hBne : B.Nonempty)
    (t : (IdemAlg.wnuSig m).toLanguage.Term (Fin 2))
    (hB'abs : (J.domWNUAlg d w hw_idem hpoly x₀).IsAbsorbingInBy t
      {a : J.domSet d x₀.val | a.val ∈ Subtype.val '' B} Set.univ) (n : ℕ) :
    let R := restrictVarDom d J x₀ (Subtype.val '' B)
    (∀ y : Fin J.numVars, (((closureRound d)^[n] R).domSet d y.val).Nonempty) ∧
    (∀ c₀ ∈ J.constraints, ∃ c' ∈ ((closureRound d)^[n] R).constraints,
      ∃ hsc : c'.scope = c₀.scope,
        (∀ u, u ∈ c'.relSet d → u ∘ Fin.cast (congrArg List.length hsc.symm) ∈ c₀.relSet d) ∧
        (∀ u, u ∘ Fin.cast (congrArg List.length hsc.symm) ∈ c₀.relSet d →
          (∀ i, u i ∈ ((closureRound d)^[n] R).domSet d c'.scope[i.val]) → u ∈ c'.relSet d)) ∧
    (∀ c' ∈ ((closureRound d)^[n] R).constraints, (c'.relSet d).Nonempty) := by
  let B' : Set (Fin d) := Subtype.val '' B
  let R := restrictVarDom d J x₀ B'
  obtain ⟨hwfR, hpolyR, htR⟩ := restrictVarDom_spec hw_idem hwf hpoly x₀ t hB'abs
  have hlocJ := (J.isLocallyNonempty_iff hwf).mp hloc
  have hsubR (y : Fin J.numVars) : R.domSet d y.val ⊆ J.domSet d y.val :=
    fun _ ha => ((restrictVarDom_domSet x₀ B' y.val _).mp ha).1
  have hfiltR : ConstraintsFilteredFrom d R J :=
    fun c hc => ⟨c, hc, rfl, fun _ h => h, fun _ h _ => h⟩
  induction n with
  | zero =>
    refine ⟨fun y => ?_, fun c₀ hc₀ => ⟨c₀, hc₀, rfl, fun _ h => h, fun _ h _ => h⟩,
      fun c' hc' => hlocJ.2 c' hc'⟩
    by_cases hy : y = x₀
    · subst y
      obtain ⟨b, hb⟩ := hBne
      exact ⟨b.val, (restrictVarDom_domSet x₀ B' x₀.val b.val).mpr
        ⟨b.property, fun _ => ⟨b, hb, rfl⟩⟩⟩
    · obtain ⟨a, ha⟩ := hlocJ.1 y
      exact ⟨a, (restrictVarDom_domSet x₀ B' y.val a).mpr ⟨ha, fun h => (hy (Fin.ext h)).elim⟩⟩
  | succ n ih =>
    obtain ⟨hneM, hcovM, _⟩ := ih
    let M := (closureRound d)^[n] R
    obtain ⟨hwfM, hpolyM, hnumM, hsubM, hfiltM, htM⟩ :=
      closureRound_iter_preserves_isAbsorbingInBy hw_idem hcc hpoly hwfR hpolyR rfl hsubR
        hfiltR t htR n
    have hfilt₁ := hfiltM.map_filterConstraint hcc hwfM
    have hcne₁ {c' : MultiConstraint}
        (hc' : c' ∈ M.constraints.map (filterConstraint d M.domains)) :
        (c'.relSet d).Nonempty := by
      obtain ⟨c₀, hc₀, hsc, _, hdn⟩ := hfilt₁ c' hc'
      exact filtered_constraint_nonempty hw_idem hcc hpoly hnumM hsubM hneM htM
        ((closureRound_wellFormed hwfM).2.2 c' hc') hc₀ (hlocJ.2 c₀ hc₀) hsc hdn
    simp only [Function.iterate_succ_apply']
    refine ⟨fun y => closureRound_binAbs_dom_nonempty hw_idem hcc hpoly hwfM hpolyM hnumM hsubM
        hneM htM hfilt₁ hcne₁ y,
      fun c₀ hc₀ => ?_, fun _ hc' => hcne₁ hc'⟩
    obtain ⟨c', hc', hsc, hup, hdn⟩ := hcovM c₀ hc₀
    obtain ⟨hup', hdn'⟩ := filterConstraint_filteredFrom hcc (hwfM.2.2 c' hc') hc₀ hsc hup hdn
    exact ⟨filterConstraint d M.domains c', List.mem_map_of_mem hc', hsc, hup',
      fun u hu0 huM' => hdn' u hu0 fun i => closureRound_domSet_subset d M _ (huM' i)⟩

/-! ### Public cross-module binary-absorption closure interface -/

public section

/-- Combined cycle-consistency closure witness for restricting `J` at `x₀` to a nonempty binary
`t`-absorbing subdomain `B`: returns a cycle-consistent instance `J_B` with the same variable
count whose domains are nonempty, contained in `J`'s domains (with `x₀` inside `Subtype.val '' B`),
and `t`-absorbing in `J`, and whose constraints are nonempty and match `J`'s filtered constraints
from both sides. -/
theorem restrictVarDom_binAbs_closure_spec {d m : ℕ} [NeZero m] {J : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : J.WellFormed d) (hloc : J.isLocallyNonempty = true)
    (hcc : J.IsCycleConsistent d) (hpoly : J.HasPolymorphism d w)
    (x₀ : Fin J.numVars) {B : Set (J.domSet d x₀.val)} (hBne : B.Nonempty)
    (t : (IdemAlg.wnuSig m).toLanguage.Term (Fin 2))
    (hB : (J.domWNUAlg d w hw_idem hpoly x₀).IsAbsorbingInBy t B Set.univ) :
    ∃ J_B : MultiSortedCSP,
      J_B.IsCycleConsistent d ∧
      J_B.numVars = J.numVars ∧
      (∀ y : Fin J.numVars, J_B.domSet d y.val ⊆ J.domSet d y.val) ∧
      J_B.domSet d x₀.val ⊆ Subtype.val '' B ∧
      (∀ y : Fin J.numVars,
        (J.domWNUAlg d w hw_idem hpoly y).IsAbsorbingInBy t
          {a : J.domSet d y.val | a.val ∈ J_B.domSet d y.val} Set.univ) ∧
      (∀ y : Fin J.numVars, (J_B.domSet d y.val).Nonempty) ∧
      (∀ c₀ ∈ J.constraints, ∃ c' ∈ J_B.constraints, ∃ hsc : c'.scope = c₀.scope,
        (∀ u, u ∈ c'.relSet d → u ∘ Fin.cast (congrArg List.length hsc.symm) ∈ c₀.relSet d) ∧
        (∀ u, u ∘ Fin.cast (congrArg List.length hsc.symm) ∈ c₀.relSet d →
          (∀ i, u i ∈ J_B.domSet d c'.scope[i.val]) → u ∈ c'.relSet d)) ∧
      (∀ c' ∈ J_B.constraints, (c'.relSet d).Nonempty) := by
  let B' : Set (Fin d) := Subtype.val '' B
  let R := restrictVarDom d J x₀ B'
  have hB'abs : (J.domWNUAlg d w hw_idem hpoly x₀).IsAbsorbingInBy t
      {a : J.domSet d x₀.val | a.val ∈ B'} Set.univ := by
    convert hB using 1
    ext a
    exact ⟨fun ⟨b, hb, hEq⟩ => Subtype.ext hEq ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩
  obtain ⟨hccB, hsubB, hx₀B, htB⟩ :=
    restrictVarDom_cycleConsistentClosure_spec hw_idem hwf hcc hpoly x₀ t hB'abs
  obtain ⟨hJB_ne, hJB_cov, hJB_cne⟩ :=
    closureRound_iter_binAbs_nonempty_cov hw_idem hwf hloc hcc hpoly x₀ hBne t hB'abs
      (R.numVars * d + 1)
  exact ⟨R.cycleConsistentClosure d, hccB, rfl, hsubB, hx₀B, htB, hJB_ne, hJB_cov, hJB_cne⟩

end

end Cslib.Complexity.FinCSP
