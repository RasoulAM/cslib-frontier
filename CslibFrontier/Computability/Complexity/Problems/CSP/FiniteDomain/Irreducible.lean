/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Crucial
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Covering
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.CycleConsistency
public import CslibFrontier.Logics.Polymorphism.Absorption

import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Irreducible.PathCovering
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# Irreducible multi-sorted finite-domain CSPs, shrunk-projection subinstances, and path coverings

This module formalizes algorithmic and semantic irreducibility, crucial-instance connectivity and
linkedness, and synchronized path-tail coverings with absorption propagation for multi-sorted
finite-domain CSP instances (`MultiSortedCSP`):

1. **Shrunk-projection subinstances** (`MultiSortedCSP.fixVar`, `MultiConstraint.projectTo`,
   `MultiSortedCSP.projectVars`, `MultiSortedCSP.shrunkVars`, `MultiSortedCSP.shrunkSubinstance`):
   fixing `x := a`, enforcing cycle-consistency closure, and projecting onto the strictly shrunk
   variables is computable in uniform multi-tape polynomial time
   (`computableInPolyTime_shrunkSubinstance`), preserves well-formedness, arity bounds, encoded
   length, solution projections, and arbitrary-arity idempotent polymorphisms, and strictly drops
   every retained variable's domain cardinality (`shrunkSubinstance_spec`).
2. **Algorithmic to semantic irreducibility** (`MultiSortedCSP.IsShrunkProjSAT`,
   `MultiSortedCSP.IsIrreducible`, `MultiSortedCSP.isIrreducible_of_isShrunkProjSAT`): whenever
   every nontrivial `(x, a)` produces a satisfiable shrunk-projection subinstance on a well-formed
   instance `I`, every well-formed, 1-consistent, locally nonempty, active-connected, unlinked
   constraint weakening `J` of `I` has a subdirect solution set on `J`'s domains.
3. **Connectivity and linkedness of crucial weakenings**
   (`MultiSortedCSP.crucial_connected_and_linked_of_isIrreducible`): every well-formed,
   1-consistent, locally nonempty crucial critical weakening `J` of an irreducible instance `I`
   (for either a subdomain target `U = {σ | σ x₀ ∈ B}` with `(I.solutionSet d).Nonempty` or
   `U = Set.univ`) has nonempty constraints, is active-connected, and is linked on every active
   variable (and at `x₀` in the subdomain-target case).
4. **Synchronized path-tail coverings with absorption propagation**
   (`MultiSortedCSP.exists_sync_pathCovering_of_linked`): on a well-formed, cycle-consistent
   instance `J` that is linked at `x₀`, any nonempty `B ⊆ J.domSet d x₀.val` admits a closed path
   `q` at `x₀` with nontrivial step positions (`srcPos ≠ dstPos`) covering `J.domSet d x₀.val`
   from `B`, propagating term absorption (`IdemAlg.IsAbsorbingInBy`) for every idempotent `m`-ary
   polymorphism `w` of `J` along every valid path `p₁` from `x₀`, and lifting to a well-formed,
   cycle-consistent covering `J'` preserving arbitrary-arity polymorphisms, with a fresh spine `v`
   from `root` to `incl x₀` and solution lifting into `σ' root ∈ B`.

## Scope and limitations

Independent formulation referencing [Barto and Kozik][BartoKozik2012] and
[Barto, Krokhin, and Willard][BartoKrokhinWillard2017] as background algebraic CSP context
(no uninspected paper section, theorem, or page locators are claimed). Covers shrunk-projection
subinstances, native `ComputableInPolyTime`, semantic irreducibility, crucial-weakening
connectivity and linkedness, and synchronized path-tail coverings with absorption propagation
(including non-vacuity and boundary witnesses for `Fin 3` unshrunk counterexamples, `Fin 2`
2-coloring edge vs. triangle `IsShrunkProjSAT` separation, proper-subset path coverings, `d = 0`,
empty domains, singleton domains, and isolated variables). Does not cover rectangularity bridges,
subdirect-algebra reduction steps, or the full finite-domain CSP dichotomy algorithm.

## Main definitions

* `Cslib.Complexity.FinCSP.MultiSortedCSP.fixVar`: restrict variable `x`'s domain list to `[a]`.
* `Cslib.Complexity.FinCSP.MultiConstraint.projectTo`: project a constraint onto scope variables
  occurring in `vars`, reindexed by `vars.idxOf`.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.projectVars`: project a `MultiSortedCSP` onto `vars`.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.shrunkVars`: ordered duplicate-free list of variables
  whose domain list strictly shrank in `I₁`.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.shrunkSubinstance`: executable shrunk-projection
  subinstance at `(x, a)`.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.IsShrunkProjSAT`: algorithmic irreducibility predicate.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.IsIrreducible`: semantic irreducibility predicate.

## Main results

* `Cslib.Complexity.FinCSP.MultiSortedCSP.computableInPolyTime_shrunkSubinstance`: uniform
  multi-tape polynomial-time computability of `shrunkSubinstance d`.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.shrunkSubinstance_spec`: well-formedness, strict
  domain-cardinality drop, arity bound, encoded-length non-increase, solution projection, and
  arbitrary-arity idempotent polymorphism preservation of `shrunkSubinstance d`.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.isIrreducible_of_isShrunkProjSAT`: algorithmic
  `IsShrunkProjSAT` implies semantic `IsIrreducible` on well-formed instances.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.crucial_connected_and_linked_of_isIrreducible`:
  nonemptiness, active-connectedness, and full linkedness of crucial weakenings of irreducible
  instances.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.exists_sync_pathCovering_of_linked`: synchronized
  nontrivial-step closed path with `IsAbsorbingInBy` propagation and path-tail covering lifting
  into `B`.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012] (background algebraic foundations).
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017] (background survey on algebraic CSPs).
-/

public section

namespace Cslib.Complexity.FinCSP

/-- Restrict variable `x`'s domain list in `I` to the singleton `[a]`. -/
@[expose] def MultiSortedCSP.fixVar (I : MultiSortedCSP) (x a : ℕ) : MultiSortedCSP :=
  { numVars := I.numVars
    domains := I.domains.zipIdx.map fun (dom, y) => if y == x then [a] else dom
    constraints := I.constraints }

/-- Project constraint `c` onto those scope positions whose variable occurs in `vars`,
reindexed by `vars.idxOf`. -/
@[expose] def MultiConstraint.projectTo (vars : List ℕ) (c : MultiConstraint) : MultiConstraint :=
  let keepPos : List ℕ :=
    (c.scope.zipIdx.filter fun (v, _) => vars.any (· == v)).map Prod.snd
  { scope := keepPos.map fun i => vars.idxOf (c.scope.getD i 0)
    tuples := c.tuples.map fun t => keepPos.map fun i => t.getD i 0 }

/-- Project `I` onto the variable list `vars`, retaining the projected image of every constraint. -/
@[expose] def MultiSortedCSP.projectVars (I : MultiSortedCSP) (vars : List ℕ) : MultiSortedCSP :=
  { numVars := vars.length
    domains := vars.map fun x => I.domains.getD x []
    constraints := I.constraints.map (MultiConstraint.projectTo vars) }

/-- Ordered duplicate-free list of variables `< I.numVars` whose domain list strictly shrank in
`I₁`. -/
@[expose] def MultiSortedCSP.shrunkVars (I I₁ : MultiSortedCSP) : List ℕ :=
  (List.range I.numVars).filter fun y =>
    (I.domains.getD y []).any fun b => !(I₁.domains.getD y []).any (· == b)

/-- Executable shrunk-projection subinstance at `(x, a)`: fix `x := a`, enforce cycle-consistency,
and project onto all variables whose domains strictly shrank. -/
@[expose] def MultiSortedCSP.shrunkSubinstance (d : ℕ) (I : MultiSortedCSP) (x a : ℕ) :
    MultiSortedCSP :=
  let I₁ := (I.fixVar x a).cycleConsistentClosure d
  I₁.projectVars (I.shrunkVars I₁)

/-- Algorithmic irreducibility (shrunk-projection SAT): every nontrivial variable `x` and domain
value `a ∈ I.domSet d x` yields a satisfiable strictly-smaller-domain `shrunkSubinstance`. -/
@[expose] def MultiSortedCSP.IsShrunkProjSAT (d : ℕ) (I : MultiSortedCSP) : Prop :=
  ∀ x < I.numVars, (I.domSet d x).Nontrivial →
    ∀ a : Fin d, a ∈ I.domSet d x →
      ((I.shrunkSubinstance d x a.val).solutionSet d).Nonempty

/-- Semantic irreducibility: every well-formed, 1-consistent, locally nonempty, active-connected,
unlinked constraint weakening `J` of `I` has a subdirect solution set on `J`'s domains. -/
@[expose] def MultiSortedCSP.IsIrreducible (d : ℕ) (I : MultiSortedCSP) : Prop :=
  ∀ J : MultiSortedCSP,
    J.WellFormed d →
    J.IsWeakeningOf d I →
    J.Is1Consistent d →
    J.isLocallyNonempty = true →
    (∀ c₁ ∈ J.constraints, ∀ x ∈ c₁.scope, ∀ c₂ ∈ J.constraints, ∀ y ∈ c₂.scope,
      ∃ p : List PathStep, J.IsPath x y p) →
    (∃ c ∈ J.constraints, ∃ x ∈ c.scope,
      ∃ a₁ ∈ J.domSet d x, ∃ a₂ ∈ J.domSet d x, (a₁, a₂) ∉ J.linkedRel d x) →
    ∀ x : Fin J.numVars, ∀ a ∈ J.domSet d x.val, ∃ σ ∈ J.solutionSet d, σ x = a

end Cslib.Complexity.FinCSP

end

namespace Cslib.Complexity.FinCSP

open Cslib.Logic Cslib.Logic.Polymorphism Turing.MultiTapeTM

/-! ### Internal proof-decomposition lemmas for polynomial-time `shrunkSubinstance` -/

/-- Uniform multi-tape polynomial-time computability of `MultiSortedCSP.fixVar`. -/
theorem computableInPolyTime_fixVar :
    ComputableInPolyTime
      (fun p : (MultiSortedCSP × ℕ) × ℕ => p.1.1.fixVar p.1.2 p.2)
      (encProd (encProd encMultiSortedCSP encUnary) encUnary)
      encMultiSortedCSP := by
  polytime [MultiSortedCSP.fixVar]

/-- Uniform multi-tape polynomial-time computability of `MultiSortedCSP.shrunkVars`. -/
theorem computableInPolyTime_shrunkVars :
    ComputableInPolyTime
      (fun p : MultiSortedCSP × MultiSortedCSP => p.1.shrunkVars p.2)
      (encProd encMultiSortedCSP encMultiSortedCSP)
      (encList encUnary) := by
  polytime [MultiSortedCSP.shrunkVars]

/-- Uniform multi-tape polynomial-time computability of `MultiConstraint.projectTo`. -/
theorem computableInPolyTime_projectTo :
    ComputableInPolyTime
      (fun p : List ℕ × MultiConstraint => p.2.projectTo p.1)
      (encProd (encList encUnary) encMultiConstraint)
      encMultiConstraint := by
  polytime [MultiConstraint.projectTo]

/-- Uniform multi-tape polynomial-time computability of `MultiSortedCSP.projectVars`. -/
theorem computableInPolyTime_projectVars :
    ComputableInPolyTime
      (fun p : MultiSortedCSP × List ℕ => p.1.projectVars p.2)
      (encProd encMultiSortedCSP (encList encUnary))
      encMultiSortedCSP := by
  have _ := computableInPolyTime_projectTo
  polytime [MultiSortedCSP.projectVars]

/-! ### Internal proof-decomposition lemmas for `shrunkSubinstance_spec` -/

/-- Structural and semantic specification of `MultiSortedCSP.fixVar`: well-formedness, domain
inclusion, singleton domain at `x`, exact solution-set restriction, and idempotent polymorphism
preservation. -/
theorem fixVar_spec {d : ℕ} {I : MultiSortedCSP} (hwf : I.WellFormed d)
    {x : ℕ} (hx : x < I.numVars) {a : Fin d} (ha : a ∈ I.domSet d x) :
    (I.fixVar x a.val).WellFormed d ∧
    (∀ y : ℕ, (I.fixVar x a.val).domSet d y ⊆ I.domSet d y) ∧
    (I.fixVar x a.val).domSet d x = {a} ∧
    (∀ σ : Fin I.numVars → Fin d,
      σ ∈ (I.fixVar x a.val).solutionSet d ↔ σ ∈ I.solutionSet d ∧ σ ⟨x, hx⟩ = a) ∧
    (∀ {K : Type*} {f : (K → Fin d) → Fin d},
      (∀ u : Fin d, f (fun _ => u) = u) → I.HasPolymorphism d f →
      (I.fixVar x a.val).HasPolymorphism d f) := by
  have hdom (y : ℕ) : (I.fixVar x a.val).domSet d y = if y = x then {a} else I.domSet d y := by
    by_cases hylt : y < I.domains.length
    · ext b
      simp only [MultiSortedCSP.domSet, MultiSortedCSP.fixVar, Set.mem_ofPred_eq,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx,
        List.getElem?_eq_getElem hylt, Option.map_some, Option.getD_some, zero_add, beq_iff_eq]
      split_ifs
      · simp only [Set.mem_singleton_iff, List.mem_singleton, Fin.ext_iff]
      · rfl
    · have hne : y ≠ x := fun h => hylt (h ▸ hwf.1.symm ▸ hx)
      ext b
      simp only [hne, ↓reduceIte, MultiSortedCSP.domSet, MultiSortedCSP.fixVar, Set.mem_ofPred_eq,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx,
        List.getElem?_eq_none (Nat.le_of_not_lt hylt), Option.map_none, Option.getD_none]
  have hdom_x : (I.fixVar x a.val).domSet d x = {a} := by simp only [hdom, ↓reduceIte]
  have hwf' : (I.fixVar x a.val).WellFormed d := by
    refine ⟨by simp only [MultiSortedCSP.fixVar, List.length_map, List.length_zipIdx, hwf.1],
      fun dom hdomMem v hv => ?_, hwf.2.2⟩
    obtain ⟨⟨dom', y⟩, hdy, rfl⟩ := List.mem_map.mp hdomMem
    by_cases hy : y = x
    · simp only [hy, beq_self_eq_true, ↓reduceIte, List.mem_singleton] at hv
      exact hv ▸ a.isLt
    · simp only [beq_iff_eq, hy, ↓reduceIte] at hv
      obtain ⟨hy', hEq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hdy)
      dsimp only at hEq
      exact hwf.2.1 dom' (hEq ▸ List.getElem_mem hy') v hv
  have hsub (y : ℕ) : (I.fixVar x a.val).domSet d y ⊆ I.domSet d y := by
    rw [hdom]
    split_ifs with hy
    · exact hy ▸ Set.singleton_subset_iff.mpr ha
    · exact Set.Subset.rfl
  refine ⟨hwf', hsub, hdom_x,
    fun σ => ⟨fun hσ => ⟨⟨fun y => hsub y.val (hσ.1 y), hσ.2⟩, ?_⟩,
      fun ⟨⟨hdomσ, hcs⟩, hσx⟩ => ⟨fun y => ?_, hcs⟩⟩,
    fun hidem hpoly => ⟨fun y hy g hg => ?_, hpoly.2⟩⟩
  · have hσx := hσ.1 ⟨x, hx⟩
    rwa [hdom_x] at hσx
  · rw [hdom]
    split_ifs with hy
    · exact Set.mem_singleton_iff.mpr ((congrArg σ (Fin.ext hy)).trans hσx)
    · exact hdomσ y
  · rw [hdom] at hg ⊢
    split_ifs at hg ⊢ with hyx
    · have hconst : g = fun _ => a := funext fun j => Set.mem_singleton_iff.mp (hg j)
      rw [hconst, hidem]
      exact Set.mem_singleton a
    · exact hpoly.1 y hy g hg

/-- Fixing `x` to an existing domain element `a ∈ I.domSet d x` does not increase the encoded
length under `encMultiSortedCSP`. -/
theorem length_encMultiSortedCSP_fixVar_le {d : ℕ} {I : MultiSortedCSP}
    {x : ℕ} {a : Fin d} (ha : a ∈ I.domSet d x) :
    (encMultiSortedCSP (I.fixVar x a.val)).length ≤ (encMultiSortedCSP I).length := by
  have hdom (doms : List (List ℕ)) (k : ℕ)
      (ha' : k ≤ x → a.val ∈ doms.getD (x - k) []) :
      (encList (encList encUnary)
        ((doms.zipIdx k).map fun p => if p.2 == x then [a.val] else p.1)).length ≤
      (encList (encList encUnary) doms).length := by
    induction doms generalizing k with
    | nil => exact le_rfl
    | cons dom ds ih =>
      have hhead :
          (encList encUnary (if k == x then [a.val] else dom)).length ≤
          (encList encUnary dom).length := by
        by_cases hkx : k = x
        · subst hkx
          simp only [beq_self_eq_true, ↓reduceIte]
          have hmem : a.val ∈ dom := by
            simpa only [Nat.sub_self, List.getD_cons_zero] using ha' le_rfl
          exact length_encList_sublist encUnary (List.singleton_sublist.mpr hmem)
        · simp only [beq_iff_eq, hkx, ↓reduceIte]
          exact le_rfl
      have htail := ih (k + 1) fun hk => by
        have hsub : x - k = (x - (k + 1)) + 1 := by omega
        have hmem := ha' (by omega)
        rw [hsub, List.getD_cons_succ] at hmem
        exact hmem
      simp only [List.zipIdx_cons, List.map_cons]
      enc_len
  have hd := hdom I.domains 0 fun _ => ha
  enc_len [encMultiSortedCSP_apply, MultiSortedCSP.fixVar]

/-- Monotonicity of `cycleConsistentClosure d`: domains shrink, and every input and output
constraint pairs with an equal-scope counterpart whose tuple list is a subset. -/
theorem cycleConsistentClosure_monotone_spec (d : ℕ) (K : MultiSortedCSP) :
    (∀ y : ℕ, (K.cycleConsistentClosure d).domSet d y ⊆ K.domSet d y) ∧
    (∀ c' ∈ (K.cycleConsistentClosure d).constraints,
      ∃ c ∈ K.constraints, c'.scope = c.scope ∧ ∀ l ∈ c'.tuples, l ∈ c.tuples) ∧
    (∀ c ∈ K.constraints,
      ∃ c' ∈ (K.cycleConsistentClosure d).constraints,
        c'.scope = c.scope ∧ ∀ l ∈ c'.tuples, l ∈ c.tuples) := by
  have hiter (n : ℕ) :
      (∀ y : ℕ, ((closureRound d)^[n] K).domSet d y ⊆ K.domSet d y) ∧
      (∀ c' ∈ ((closureRound d)^[n] K).constraints,
        ∃ c ∈ K.constraints, c'.scope = c.scope ∧ ∀ l ∈ c'.tuples, l ∈ c.tuples) ∧
      (∀ c ∈ K.constraints,
        ∃ c' ∈ ((closureRound d)^[n] K).constraints,
          c'.scope = c.scope ∧ ∀ l ∈ c'.tuples, l ∈ c.tuples) := by
    induction n with
    | zero =>
      exact ⟨fun _ => Set.Subset.rfl, fun c hc => ⟨c, hc, rfl, fun _ hl => hl⟩,
        fun c hc => ⟨c, hc, rfl, fun _ hl => hl⟩⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨fun y => (closureRound_domSet_subset d _ y).trans (ih.1 y), ?_, ?_⟩
      · intro c' hc'
        obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.mp hc'
        obtain ⟨c, hc, hsc, hsub⟩ := ih.2.1 c₁ hc₁
        exact ⟨c, hc, hsc, fun l hl => hsub l (List.mem_filter.mp hl).1⟩
      · intro c hc
        obtain ⟨c₁, hc₁, hsc, hsub⟩ := ih.2.2 c hc
        exact ⟨filterConstraint d ((closureRound d)^[n] K).domains c₁,
          List.mem_map_of_mem hc₁, hsc, fun l hl => hsub l (List.mem_filter.mp hl).1⟩
  exact hiter (K.numVars * d + 1)

/-- `cycleConsistentClosure d` does not increase the encoded length under `encMultiSortedCSP`. -/
theorem length_encMultiSortedCSP_cycleConsistentClosure_le (d : ℕ) (K : MultiSortedCSP) :
    (encMultiSortedCSP (K.cycleConsistentClosure d)).length ≤ (encMultiSortedCSP K).length := by
  have hiter (n : ℕ) :
      ((closureRound d)^[n] K).numVars = K.numVars ∧
      (encMultiSortedCSP ((closureRound d)^[n] K)).length ≤ (encMultiSortedCSP K).length := by
    induction n with
    | zero => exact ⟨rfl, le_rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨ih.1, (length_encMultiSortedCSP_closureRound_le d _).trans ih.2⟩
  obtain ⟨hnum, hlen⟩ := hiter (K.numVars * d + 1)
  have heq : K.cycleConsistentClosure d = (closureRound d)^[K.numVars * d + 1] K := by
    dsimp only [MultiSortedCSP.cycleConsistentClosure]
    cases h : (closureRound d)^[K.numVars * d + 1] K with
    | mk nv doms cs =>
      have hnv : nv = K.numVars := by simpa only [h] using hnum
      subst hnv
      rfl
  exact heq ▸ hlen

/-- Structural and membership characterization of `I.shrunkVars I₁`: duplicate-free, strictly
increasing sublist of `List.range I.numVars`, containing exactly those `y < I.numVars` with
`I₁.domSet d y ⊂ I.domSet d y`. -/
theorem mem_shrunkVars_spec {d : ℕ} {I I₁ : MultiSortedCSP}
    (hwfI : I.WellFormed d)
    (hsub : ∀ y : ℕ, I₁.domSet d y ⊆ I.domSet d y) :
    (I.shrunkVars I₁).Nodup ∧
    (I.shrunkVars I₁).Sublist (List.range I.numVars) ∧
    (I.shrunkVars I₁).Pairwise (· < ·) ∧
    ∀ y : ℕ, y ∈ I.shrunkVars I₁ ↔ y < I.numVars ∧ I₁.domSet d y ⊂ I.domSet d y := by
  refine ⟨List.nodup_range.filter _, List.filter_sublist,
    List.pairwise_lt_range.sublist List.filter_sublist, ?_⟩
  intro y
  rw [Set.ssubset_iff_of_subset (hsub y)]
  simp only [MultiSortedCSP.shrunkVars, List.mem_filter, List.mem_range, List.any_eq_true,
    Bool.not_eq_true', List.any_eq_false, beq_iff_eq, MultiSortedCSP.domSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hy, b, hbI, hbI₁⟩
    have hy' : y < I.domains.length := by
      rw [hwfI.1]
      exact hy
    have hbI' : b ∈ I.domains[y] := by
      rwa [List.getD_eq_getElem _ _ hy'] at hbI
    exact ⟨hy, ⟨b, hwfI.2.1 _ (List.getElem_mem hy') b hbI'⟩, hbI, fun h => hbI₁ b h rfl⟩
  · rintro ⟨hy, a, haI, haI₁⟩
    exact ⟨hy, a.val, haI, fun c hc hcb => haI₁ (hcb ▸ hc)⟩

/-- Structural, relational, and polymorphism specification of `MultiConstraint.projectTo S`. -/
theorem projectTo_spec {d n : ℕ} {c : MultiConstraint} (hc : c.WellFormed d n) (S : List ℕ) :
    (c.projectTo S).WellFormed d S.length ∧
    (c.projectTo S).scope.length ≤ c.scope.length ∧
    (∃ p : Fin (c.projectTo S).scope.length → Fin c.scope.length,
      (∀ k, c.scope[(p k).val] ∈ S ∧
        (c.projectTo S).scope[k.val] = S.idxOf c.scope[(p k).val]) ∧
      (∀ i : Fin c.scope.length, c.scope[i.val] ∈ S → ∃ k, p k = i) ∧
      (c.projectTo S).relSet d = {t' | ∃ t ∈ c.relSet d, t ∘ p = t'}) ∧
    (∀ {K : Type*} {f : (K → Fin d) → Fin d},
      IsPolymorphism f (c.relSet d) → IsPolymorphism f ((c.projectTo S).relSet d)) := by
  let keepPos : List ℕ := (c.scope.zipIdx.filter fun (v, _) => S.any (· == v)).map Prod.snd
  have hlen : (c.projectTo S).scope.length = keepPos.length := List.length_map _
  have hkeep_mem : ∀ i ∈ keepPos, ∃ hi : i < c.scope.length, c.scope[i]'hi ∈ S := by
    intro i hi
    obtain ⟨⟨v, j⟩, hfilt, rfl⟩ := List.mem_map.mp hi
    obtain ⟨hz, hS⟩ := List.mem_filter.mp hfilt
    obtain ⟨hlt, hv⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hz)
    obtain ⟨w, hw, heq⟩ := List.any_eq_true.mp hS
    exact ⟨hlt, hv ▸ beq_iff_eq.mp heq ▸ hw⟩
  let p : Fin (c.projectTo S).scope.length → Fin c.scope.length :=
    fun k => ⟨keepPos[k.val]'(hlen ▸ k.isLt), (hkeep_mem _ (List.getElem_mem (hlen ▸ k.isLt))).1⟩
  have hp_spec (k : Fin (c.projectTo S).scope.length) :
      c.scope[(p k).val] ∈ S ∧ (c.projectTo S).scope[k.val] = S.idxOf c.scope[(p k).val] := by
    refine ⟨(hkeep_mem _ (List.getElem_mem (hlen ▸ k.isLt))).2, ?_⟩
    have hget : (c.projectTo S).scope[k.val] = S.idxOf (c.scope.getD (p k).val 0) :=
      List.getElem_map _
    exact hget.trans (congrArg S.idxOf (List.getD_eq_getElem c.scope 0 (p k).isLt))
  have hmap_ofFn (t : Fin c.scope.length → Fin d) :
      keepPos.map (fun i => (List.ofFn (fun j => (t j).val)).getD i 0) =
        List.ofFn (fun k : Fin (c.projectTo S).scope.length => (t (p k)).val) :=
    List.ext_getElem (by rw [List.length_map, List.length_ofFn, hlen]) fun k hk _ => by
      have hk' : k < keepPos.length := by rwa [List.length_map] at hk
      simp only [List.getElem_map, List.getElem_ofFn, List.getD_ofFn_eq_dite, p,
        (p ⟨k, hlen.symm ▸ hk'⟩).isLt, ↓reduceDIte]
  have hrel : (c.projectTo S).relSet d = {t' | ∃ t ∈ c.relSet d, t ∘ p = t'} := by
    ext t'
    constructor
    · intro ht'
      obtain ⟨tl, htl, hmap⟩ := List.mem_map.mp ht'
      obtain ⟨t, ht, rfl⟩ := MultiConstraint.exists_relSet_of_mem_tuples hc htl
      exact ⟨t, ht, funext fun k =>
        Fin.ext (congrFun (List.ofFn_injective ((hmap_ofFn t).symm.trans hmap)) k)⟩
    · rintro ⟨t, ht, rfl⟩
      exact List.mem_map.mpr ⟨List.ofFn (fun i => (t i).val), ht, hmap_ofFn t⟩
  refine ⟨⟨fun x hx => ?_, fun t' ht' => ?_⟩, ?_, ⟨p, hp_spec, fun i hiS => ?_, hrel⟩,
    fun hf => hrel ▸ hf.project p⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [(hp_spec ⟨k, hk⟩).2]
    exact List.idxOf_lt_length_of_mem (hp_spec ⟨k, hk⟩).1
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
    refine ⟨by rw [List.length_map, hlen], fun v hv => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    have hit : i < t.length := (hc.2 t ht).1.symm ▸ (hkeep_mem i hi).1
    rw [List.getD_eq_getElem _ _ hit]
    exact (hc.2 t ht).2 _ (List.getElem_mem hit)
  · rw [hlen]
    exact (List.length_map _).trans_le
      ((List.length_filter_le _ _).trans (by simp only [List.length_zipIdx, le_refl]))
  · have hmem : i.val ∈ keepPos := List.mem_map.mpr ⟨(c.scope[i.val], i.val),
      List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.isLt),
        List.any_eq_true.mpr ⟨_, hiS, beq_self_eq_true _⟩⟩, rfl⟩
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨k, hlen.symm ▸ hk⟩, Fin.ext hkeq⟩

/-- Projecting a well-formed constraint onto a strictly increasing variable list `S` does not
increase its encoded length under `encMultiConstraint`. -/
theorem length_encMultiConstraint_projectTo_le {d n : ℕ} {c : MultiConstraint}
    (hc : c.WellFormed d n) {S : List ℕ} (hS : S.Pairwise (· < ·)) :
    (encMultiConstraint (c.projectTo S)).length ≤ (encMultiConstraint c).length := by
  let keepPos : List ℕ :=
    (c.scope.zipIdx.filter fun (v, _) => S.any (· == v)).map Prod.snd
  have hle_getElem (k : ℕ) (hk : k < S.length) : k ≤ S[k] := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hlt : S[k] < S[k + 1] :=
        List.pairwise_iff_getElem.mp hS k (k + 1) (by omega) hk (by omega)
      have := ih (by omega)
      omega
  have hscope_eq :
      (c.projectTo S).scope =
        ((c.scope.zipIdx.filter fun (v, _) => S.any (· == v)).map Prod.fst).map S.idxOf := by
    dsimp only [MultiConstraint.projectTo]
    simp only [List.map_map, Function.comp_def]
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp hp).1
    have hj' : j < c.scope.length := by simpa only [List.length_zipIdx] using hj
    simp only [List.getElem_zipIdx, zero_add, List.getD_eq_getElem _ _ hj']
  have hfst_sub :
      ((c.scope.zipIdx.filter fun (v, _) => S.any (· == v)).map Prod.fst).Sublist c.scope := by
    simpa only [List.zipIdx_map_fst] using
      (List.filter_sublist (l := c.scope.zipIdx)
        (p := fun (v, _) => S.any (· == v))).map Prod.fst
  have hkeep_sub : keepPos.Sublist (List.range c.scope.length) := by
    have h : c.scope.zipIdx.map Prod.snd = List.range c.scope.length :=
      List.ext_getElem
        (by simp only [List.length_map, List.length_zipIdx, List.length_range]) fun i hi _ => by
          simp only [List.getElem_map, List.getElem_zipIdx, zero_add, List.getElem_range]
    exact h ▸ List.filter_sublist.map Prod.snd
  have hscope_le :
      (encList encUnary (c.projectTo S).scope).length ≤ (encList encUnary c.scope).length := by
    rw [hscope_eq]
    refine (length_encList_map_le encUnary encUnary fun v hv => ?_).trans
      (length_encList_sublist encUnary hfst_sub)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    have hmemS : p.1 ∈ S := by
      simpa only [List.any_eq_true, beq_iff_eq, exists_eq_right] using (List.mem_filter.mp hp).2
    have hk : S.idxOf p.1 < S.length := List.idxOf_lt_length_of_mem hmemS
    simp only [encUnary_apply, List.length_replicate]
    simpa only [List.getElem_idxOf hk] using hle_getElem (S.idxOf p.1) hk
  have htuples_le :
      (encList (encList encUnary) (c.projectTo S).tuples).length ≤
        (encList (encList encUnary) c.tuples).length :=
    length_encList_map_le (encList encUnary) (encList encUnary) fun t ht => by
      have hsub := ((hc.2 t ht).1 ▸ hkeep_sub).map (fun i => t.getD i 0)
      rw [List.map_getD_range] at hsub
      exact length_encList_sublist encUnary hsub
  enc_len [encMultiConstraint_apply]

/-- Each variable `i < S.length` of `I₁.projectVars S` inherits its domain set from `S[i]` in
`I₁`. -/
theorem domSet_projectVars {d : ℕ} {I₁ : MultiSortedCSP} {S : List ℕ}
    (i : Fin (I₁.projectVars S).numVars) :
    (I₁.projectVars S).domSet d i.val = I₁.domSet d (S[i.val]'(i.isLt)) := by
  ext a
  simp only [MultiSortedCSP.domSet, MultiSortedCSP.projectVars, Set.mem_ofPred_eq,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
    Option.map_some, Option.getD_some]

/-- Structural, encoded-length, solution-projection, and polymorphism specification of
`MultiSortedCSP.projectVars` on a strictly increasing sublist `S` of `List.range I₁.numVars`. -/
theorem projectVars_spec {d : ℕ} {I₁ : MultiSortedCSP} (hwf₁ : I₁.WellFormed d)
    {S : List ℕ} (hsub : S.Sublist (List.range I₁.numVars)) (hpair : S.Pairwise (· < ·)) :
    (I₁.projectVars S).WellFormed d ∧
    (∀ i : Fin (I₁.projectVars S).numVars,
      (I₁.projectVars S).domSet d i.val = I₁.domSet d (S[i.val]'(i.isLt))) ∧
    (encMultiSortedCSP (I₁.projectVars S)).length ≤ (encMultiSortedCSP I₁).length ∧
    (∀ σ ∈ I₁.solutionSet d,
      (fun i : Fin (I₁.projectVars S).numVars =>
        σ ⟨S[i.val]'(i.isLt), List.mem_range.mp (hsub.subset (List.getElem_mem i.isLt))⟩) ∈
        (I₁.projectVars S).solutionSet d) ∧
    (∀ {K : Type*} {f : (K → Fin d) → Fin d},
      I₁.HasPolymorphism d f → (I₁.projectVars S).HasPolymorphism d f) := by
  have hS_lt : ∀ x ∈ S, x < I₁.numVars := fun x hx => List.mem_range.mp (hsub.subset hx)
  have hwf : (I₁.projectVars S).WellFormed d := by
    refine ⟨List.length_map _, fun dom hdom v hv => ?_, fun c' hc' => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hdom
      have hx' : x < I₁.domains.length := hwf₁.1.symm ▸ hS_lt x hx
      rw [List.getD_eq_getElem _ _ hx'] at hv
      exact hwf₁.2.1 _ (List.getElem_mem hx') v hv
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      exact (projectTo_spec.{0} (hwf₁.2.2 c hc) S).1
  have hlen : (encMultiSortedCSP (I₁.projectVars S)).length ≤ (encMultiSortedCSP I₁).length := by
    have hnv : S.length ≤ I₁.numVars := by simpa only [List.length_range] using hsub.length_le
    have hdoms :
        (encList (encList encUnary) (S.map fun x => I₁.domains.getD x [])).length ≤
          (encList (encList encUnary) I₁.domains).length := by
      have hmap_sub := (hwf₁.1.symm ▸ hsub).map (fun x => I₁.domains.getD x [])
      rw [List.map_getD_range] at hmap_sub
      exact length_encList_sublist (encList encUnary) hmap_sub
    have hcons :
        (encList encMultiConstraint (I₁.constraints.map (MultiConstraint.projectTo S))).length ≤
          (encList encMultiConstraint I₁.constraints).length :=
      length_encList_map_le encMultiConstraint encMultiConstraint fun c hc =>
        length_encMultiConstraint_projectTo_le (hwf₁.2.2 c hc) hpair
    enc_len [encMultiSortedCSP_apply, MultiSortedCSP.projectVars]
  refine ⟨hwf, domSet_projectVars, hlen, fun σ hσ => ?_, fun hpoly => ?_⟩
  · refine ⟨fun i => (domSet_projectVars i).symm ▸
        hσ.1 ⟨S[i.val]'(i.isLt), hS_lt _ (List.getElem_mem i.isLt)⟩,
      fun c' hc' => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨hsc, ht⟩ := hσ.2 c hc
    obtain ⟨hwf_p, _, ⟨p, hp_spec, _, hrel⟩, _⟩ := projectTo_spec.{0} (hwf₁.2.2 c hc) S
    refine ⟨fun k => hwf_p.1 _ (List.getElem_mem k.isLt),
      hrel ▸ ⟨fun j => σ ⟨c.scope[j.val], hsc j⟩, ht, funext fun k => congrArg σ (Fin.ext ?_)⟩⟩
    simp only [(hp_spec k).2, List.getElem_idxOf (List.idxOf_lt_length_of_mem (hp_spec k).1)]
  · refine ⟨fun i hi a ha => ?_, fun c' hc' => ?_⟩
    · rw [domSet_projectVars ⟨i, hi⟩] at ha ⊢
      exact hpoly.1 (S[i]'hi) (hS_lt _ (List.getElem_mem hi)) a ha
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      exact (projectTo_spec (hwf₁.2.2 c hc) S).2.2.2 (hpoly.2 c hc)

/-! ### Internal proof-decomposition lemmas for `isIrreducible_of_isShrunkProjSAT` -/

/-- Under 1-consistency, unlinkedness propagates along any valid constraint path, forcing
nontrivial target domains and strict `pathRel` images from every source domain element. -/
theorem unlinked_propagates_of_is1Consistent {d : ℕ} {J : MultiSortedCSP}
    (h1c : J.Is1Consistent d) {u v : ℕ} {p : List PathStep} (hp : J.IsPath u v p)
    (hunl : ∃ a₁ ∈ J.domSet d u, ∃ a₂ ∈ J.domSet d u, (a₁, a₂) ∉ J.linkedRel d u) :
    (∃ b₁ ∈ J.domSet d v, ∃ b₂ ∈ J.domSet d v, (b₁, b₂) ∉ J.linkedRel d v) ∧
    (J.domSet d v).Nontrivial ∧
    ∀ a₀ ∈ J.domSet d u, {b : Fin d | (a₀, b) ∈ pathRel d p} ⊂ J.domSet d v := by
  obtain ⟨a₁, ha₁, a₂, ha₂, hnotlink⟩ := hunl
  obtain ⟨b₁, hab₁⟩ := exists_mem_pathRel_of_is1Consistent h1c hp ha₁
  obtain ⟨b₂, hab₂⟩ := exists_mem_pathRel_of_is1Consistent h1c hp ha₂
  have hb₁ : b₁ ∈ J.domSet d v := mem_domSet_of_mem_pathRel h1c hp ha₁ hab₁
  have hb₂ : b₂ ∈ J.domSet d v := mem_domSet_of_mem_pathRel h1c hp ha₂ hab₂
  have hb_unl : (b₁, b₂) ∉ J.linkedRel d v := by
    rintro ⟨_, _, q, hq, hbq⟩
    refine hnotlink ⟨ha₁, ha₂, p ++ q ++ reversePath p, ?_, ?_⟩
    · exact MultiSortedCSP.isPath_append_iff.mpr
        ⟨v, MultiSortedCSP.isPath_append_iff.mpr ⟨v, hp, hq⟩, hp.reverse⟩
    · exact mem_pathRel_append_iff.mpr
        ⟨b₂, mem_pathRel_append_iff.mpr ⟨b₁, hab₁, hbq⟩, mem_pathRel_reverse_iff.mpr hab₂⟩
  have hb_ne : b₁ ≠ b₂ := by
    rintro rfl
    exact hb_unl ((linkedRel_equivalence d J v).refl ⟨b₁, hb₁⟩)
  refine ⟨⟨b₁, hb₁, b₂, hb₂, hb_unl⟩, ⟨b₁, hb₁, b₂, hb₂, hb_ne⟩, fun a₀ ha₀ => ?_⟩
  refine ⟨fun b hb => mem_domSet_of_mem_pathRel h1c hp ha₀ hb, fun hrev => hb_unl ?_⟩
  refine ⟨hb₁, hb₂, reversePath p ++ p,
    MultiSortedCSP.isPath_append_iff.mpr ⟨u, hp.reverse, hp⟩,
    mem_pathRel_append_iff.mpr
      ⟨a₀, mem_pathRel_reverse_iff.mpr (hrev hb₁), hrev hb₂⟩⟩

/-- Every variable reachable in a 1-consistent weakening `J` of `I` from an unlinked variable `x₀`
strictly shrinks in `(I.fixVar x₀ a₀.val).cycleConsistentClosure d` and thus lies in
`I.shrunkVars`. -/
theorem activeVars_subset_shrunkVars_of_unlinked {d : ℕ} {I J : MultiSortedCSP}
    (hwfI : I.WellFormed d) (hweak : J.IsWeakeningOf d I) (h1cJ : J.Is1Consistent d)
    {x₀ : ℕ} (hx₀ : x₀ < I.numVars) {a₀ : Fin d} (ha₀ : a₀ ∈ J.domSet d x₀)
    (hunl : ∃ a₁ ∈ J.domSet d x₀, ∃ a₂ ∈ J.domSet d x₀, (a₁, a₂) ∉ J.linkedRel d x₀)
    {y : ℕ} (hy : y < I.numVars) (hreach : ∃ p, J.IsPath x₀ y p) :
    y ∈ I.shrunkVars ((I.fixVar x₀ a₀.val).cycleConsistentClosure d) := by
  let K := I.fixVar x₀ a₀.val
  let I₁ := K.cycleConsistentClosure d
  have hweak_spec := MultiSortedCSP.isWeakeningOf_spec hweak
  have ha₀I : a₀ ∈ I.domSet d x₀ := hweak_spec.1 x₀ ▸ ha₀
  obtain ⟨hwfK, hsubK, hdomK_x₀, _, _⟩ := fixVar_spec.{0} hwfI hx₀ ha₀I
  obtain ⟨_, hcc₁, _⟩ := MultiSortedCSP.cycleConsistentClosure_spec d K hwfK
  obtain ⟨hsub₁, _, hcs_mono⟩ := cycleConsistentClosure_monotone_spec d K
  have hsubI (z : ℕ) : I₁.domSet d z ⊆ I.domSet d z := (hsub₁ z).trans (hsubK z)
  obtain ⟨p, hp⟩ := hreach
  have hstrict := (unlinked_propagates_of_is1Consistent h1cJ hp hunl).2.2 a₀ ha₀
  obtain ⟨b₀, hb₀J, hb₀_not⟩ := Set.exists_of_ssubset hstrict
  have hb₀I : b₀ ∈ I.domSet d y := hweak_spec.1 y ▸ hb₀J
  obtain ⟨p₀, hp₀, hrel₀⟩ := hweak_spec.2.2.1 hp
  have hstep : ∀ {c₁ c₂ : MultiConstraint} {i j u v : ℕ},
      c₁.scope = c₂.scope → (∀ l ∈ c₁.tuples, l ∈ c₂.tuples) →
      c₁ ∈ I₁.constraints →
      I.ValidStep ⟨c₂, i, j⟩ u v →
      I₁.ValidStep ⟨c₁, i, j⟩ u v ∧ stepRel d ⟨c₁, i, j⟩ ⊆ stepRel d ⟨c₂, i, j⟩ := by
    rintro ⟨sc₁, ts₁⟩ ⟨sc₂, ts₂⟩ i j u v heq hsub hc₁ ⟨_, hsrc, hdst⟩
    dsimp only at heq hsub hsrc hdst ⊢
    subst heq
    refine ⟨⟨hc₁, hsrc, hdst⟩, ?_⟩
    rintro ⟨a, b⟩ ⟨hi, hj, t, ht, hta, htb⟩
    exact ⟨hi, hj, t, hsub _ ht, hta, htb⟩
  have hlift₁ : ∀ {u v : ℕ} {q : List PathStep},
      I.IsPath u v q → ∃ q₁, I₁.IsPath u v q₁ ∧ pathRel d q₁ ⊆ pathRel d q := by
    intro u v q hq
    induction q generalizing u with
    | nil => exact ⟨[], hq, Set.Subset.rfl⟩
    | cons s qs ih =>
      obtain ⟨z, hs_valid, hqs⟩ := hq
      obtain ⟨c', hc', hsc, htp⟩ := hcs_mono s.constraint hs_valid.1
      obtain ⟨hvalid', hrel'⟩ := hstep hsc htp hc' hs_valid
      obtain ⟨q₁, hq₁, hsubq⟩ := ih hqs
      refine ⟨⟨c', s.srcPos, s.dstPos⟩ :: q₁, ⟨z, hvalid', hq₁⟩, ?_⟩
      rintro ⟨a, b⟩ ⟨w, haw, hwb⟩
      exact ⟨w, hrel' haw, hsubq hwb⟩
  obtain ⟨p₁, hp₁, hrel₁⟩ := hlift₁ hp₀
  have hb₀_not₁ : b₀ ∉ I₁.domSet d y := by
    intro hb₀₁
    obtain ⟨a, hba⟩ := exists_mem_pathRel_of_is1Consistent hcc₁.1 hp₁.reverse hb₀₁
    have ha₁ : a ∈ I₁.domSet d x₀ := mem_domSet_of_mem_pathRel hcc₁.1 hp₁.reverse hb₀₁ hba
    have ha_eq : a = a₀ := Set.mem_singleton_iff.mp (hdomK_x₀ ▸ hsub₁ x₀ ha₁)
    subst ha_eq
    exact hb₀_not (hrel₀ (hrel₁ (mem_pathRel_reverse_iff.mp hba)))
  exact ((mem_shrunkVars_spec hwfI hsubI).2.2.2 y).mpr
    ⟨hy, (Set.ssubset_iff_of_subset (hsubI y)).mpr ⟨b₀, hb₀I, hb₀_not₁⟩⟩

/-- Lifting a solution of `I.shrunkSubinstance d x₀ a₀.val` to a solution of a locally nonempty
weakening `J` of `I` whose active variables all lie in `S = I.shrunkVars I₁`, assigning target
variable `x` to `a` (provided `x` active implies `x.val = x₀ ∧ a = a₀`). -/
theorem lift_shrunkSubinstance_solution_to_weakening {d : ℕ} {I J : MultiSortedCSP}
    (hwfI : I.WellFormed d) (hwfJ : J.WellFormed d) (hweak : J.IsWeakeningOf d I)
    (hlocJ : J.isLocallyNonempty = true)
    {x₀ : ℕ} (hx₀ : x₀ < I.numVars) {a₀ : Fin d} (ha₀ : a₀ ∈ I.domSet d x₀)
    (hWsub : ∀ c ∈ J.constraints, ∀ y ∈ c.scope,
      y ∈ I.shrunkVars ((I.fixVar x₀ a₀.val).cycleConsistentClosure d))
    (hsat : ((I.shrunkSubinstance d x₀ a₀.val).solutionSet d).Nonempty)
    (x : Fin J.numVars) (a : Fin d) (ha : a ∈ J.domSet d x.val)
    (hmatch : (∃ c ∈ J.constraints, x.val ∈ c.scope) → x.val = x₀ ∧ a = a₀) :
    ∃ σ ∈ J.solutionSet d, σ x = a := by
  let K := I.fixVar x₀ a₀.val
  let I₁ := K.cycleConsistentClosure d
  let S := I.shrunkVars I₁
  obtain ⟨hwfK, hsubK, hdomK_x₀, _, _⟩ := fixVar_spec.{0} hwfI hx₀ ha₀
  obtain ⟨hwf₁, _, _⟩ := MultiSortedCSP.cycleConsistentClosure_spec d K hwfK
  obtain ⟨hsub₁, _, hcs_mono⟩ := cycleConsistentClosure_monotone_spec d K
  obtain ⟨τ, hτ⟩ := hsat
  have hdom_ne := ((MultiSortedCSP.isLocallyNonempty_iff hwfJ).mp hlocJ).1
  have hsubI (y : ℕ) : I₁.domSet d y ⊆ I.domSet d y := (hsub₁ y).trans (hsubK y)
  have hτ_mem {y : ℕ} (hyS : y ∈ S) :
      τ ⟨S.idxOf y, List.idxOf_lt_length_of_mem hyS⟩ ∈ I₁.domSet d y := by
    have hk_lt := List.idxOf_lt_length_of_mem hyS
    have hmem : τ ⟨S.idxOf y, hk_lt⟩ ∈ (I₁.projectVars S).domSet d (S.idxOf y) := hτ.1 _
    rw [domSet_projectVars ⟨S.idxOf y, hk_lt⟩] at hmem
    exact (congrArg (I₁.domSet d) (List.getElem_idxOf hk_lt)) ▸ hmem
  let σ : Fin J.numVars → Fin d := fun y =>
    if y = x then a
    else if hyS : y.val ∈ S then
      τ ⟨S.idxOf y.val, List.idxOf_lt_length_of_mem hyS⟩
    else (hdom_ne y).choose
  have hσ_eq {c : MultiConstraint} (hc : c ∈ J.constraints) {y : ℕ}
      (hy : y ∈ c.scope) (hylt : y < J.numVars) :
      σ ⟨y, hylt⟩ = τ ⟨S.idxOf y, List.idxOf_lt_length_of_mem (hWsub c hc y hy)⟩ := by
    by_cases h : (⟨y, hylt⟩ : Fin J.numVars) = x
    · obtain ⟨hx₀_eq, haa₀⟩ := hmatch ⟨c, hc, congrArg Fin.val h ▸ hy⟩
      have hτx₀ : τ ⟨S.idxOf y, List.idxOf_lt_length_of_mem (hWsub c hc y hy)⟩ = a₀ :=
        Set.mem_singleton_iff.mp
          (hdomK_x₀ ▸ hsub₁ x₀ (((congrArg Fin.val h).trans hx₀_eq) ▸ hτ_mem (hWsub c hc y hy)))
      simp only [σ, h, ↓reduceIte, haa₀, hτx₀]
    · simp only [σ, h, ↓reduceIte]
      exact dite_eq_left (hWsub c hc y hy)
  refine ⟨σ, ⟨fun y => ?_, fun c hc => ?_⟩, by simp only [σ, ↓reduceIte]⟩
  · by_cases h : y = x
    · simpa only [σ, h, ↓reduceIte] using ha
    · by_cases hyS : y.val ∈ S
      · simpa only [σ, h, ↓reduceIte, hyS, ↓reduceDIte, MultiSortedCSP.domSet, hweak.2.1] using
          hsubI y.val (hτ_mem hyS)
      · simpa only [σ, h, ↓reduceIte, hyS, ↓reduceDIte] using (hdom_ne y).choose_spec
  · have hsc : ∀ i : Fin c.scope.length, c.scope[i.val] < J.numVars :=
      fun i => (hwfJ.2.2 c hc).1 _ (List.getElem_mem i.isLt)
    obtain ⟨c₀, hc₀, idx, hidx_sc, hidx_rel⟩ := hweak.2.2 c hc
    obtain ⟨c₁, hc₁, hsc₁, hsub₁_t⟩ := hcs_mono c₀ hc₀
    rcases c₀ with ⟨sc₀, tp₀⟩; rcases c₁ with ⟨sc₁, tp₁⟩
    cases hsc₁
    obtain ⟨_, ht_p⟩ := hτ.2 _ (List.mem_map_of_mem hc₁)
    obtain ⟨_, _, ⟨p, hp_spec, hp_surj, hrel⟩, _⟩ := projectTo_spec.{0} (hwf₁.2.2 _ hc₁) S
    obtain ⟨t₁, ht₁, ht₁_eq⟩ := hrel ▸ ht_p
    refine ⟨hsc, (?_ : (fun i : Fin c.scope.length => σ ⟨c.scope[i.val], hsc i⟩) = t₁ ∘ idx) ▸
      hidx_rel t₁ (hsub₁_t _ ht₁)⟩
    funext i
    have hi_mem : c.scope[i.val] ∈ c.scope := List.getElem_mem i.isLt
    obtain ⟨k, hk⟩ := hp_surj (idx i) (hidx_sc i ▸ hWsub c hc _ hi_mem)
    rw [hσ_eq hc hi_mem (hsc i), Function.comp_apply, ← hk,
      ← Function.comp_apply (f := t₁) (g := p), ht₁_eq]
    have hidx : (MultiConstraint.projectTo S ⟨sc₀, tp₁⟩).scope[k.val] = S.idxOf c.scope[i.val] :=
      (hp_spec k).2.trans (by simp only [hk, hidx_sc i])
    exact congrArg τ (Fin.ext hidx.symm)

/-! ### Internal proof-decomposition lemmas for `crucial_connected_and_linked_of_isIrreducible` -/

/-- In a crucial instance `J` for `U`, dropping any single constraint `k` (via `R' = Set.univ`)
admits a domain-valid assignment `τ ∈ U` satisfying all remaining constraints `j ≠ k`. -/
theorem crucial_drop_constraint {d m : ℕ} [NeZero m] {J : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {hwfJ : J.WellFormed d} {hpolyJ : J.HasPolymorphism d w}
    {U : Set (Fin J.numVars → Fin d)}
    (hcruc : J.IsCrucialFor d w hw_idem hwfJ hpolyJ U)
    (k : Fin J.constraints.length) :
    ∃ τ ∈ U, (∀ y : Fin J.numVars, τ y ∈ J.domSet d y.val) ∧
      ∀ j : Fin J.constraints.length, j ≠ k →
        (fun i : Fin J.constraints[j].scope.length =>
          τ ⟨J.constraints[j].scope[i.val],
            (hwfJ.2.2 J.constraints[j] (List.getElem_mem j.isLt)).1 _
              (List.getElem_mem i.isLt)⟩) ∈ J.constraints[j].relSet d := by
  obtain ⟨_, hcrit, hdrop⟩ := hcruc.2 k
  obtain ⟨τ, hτU, hdom, hrest, _⟩ :=
    hdrop Set.univ (IdemAlg.isSubalg_univ _) (Set.ssubset_univ_iff.mpr hcrit.2.1.2.1)
  exact ⟨τ, hτU, hdom, hrest⟩

/-- Gluing two domain-valid assignments across a constraint-closed variable subset `W` yields a
global solution of `J`. -/
theorem glue_component_assignments {d : ℕ} {J : MultiSortedCSP} (hwfJ : J.WellFormed d)
    (W : Set ℕ)
    (hclosed : ∀ c ∈ J.constraints, (∃ u ∈ c.scope, u ∈ W) → ∀ v ∈ c.scope, v ∈ W)
    {τ₁ τ₂ : Fin J.numVars → Fin d}
    (hdom₁ : ∀ y : Fin J.numVars, τ₁ y ∈ J.domSet d y.val)
    (hdom₂ : ∀ y : Fin J.numVars, τ₂ y ∈ J.domSet d y.val)
    (hsat₁ : ∀ c ∈ J.constraints, (∀ v ∈ c.scope, v ∈ W) →
      ∃ hsc : ∀ i : Fin c.scope.length, c.scope[i.val] < J.numVars,
        (fun i => τ₁ ⟨c.scope[i.val], hsc i⟩) ∈ c.relSet d)
    (hsat₂ : ∀ c ∈ J.constraints, (∀ v ∈ c.scope, v ∉ W) →
      ∃ hsc : ∀ i : Fin c.scope.length, c.scope[i.val] < J.numVars,
        (fun i => τ₂ ⟨c.scope[i.val], hsc i⟩) ∈ c.relSet d) :
    ∃ σ ∈ J.solutionSet d,
      (∀ y : Fin J.numVars, y.val ∈ W → σ y = τ₁ y) ∧
      (∀ y : Fin J.numVars, y.val ∉ W → σ y = τ₂ y) := by
  classical
  let σ : Fin J.numVars → Fin d := fun y => if y.val ∈ W then τ₁ y else τ₂ y
  have hσ₁ : ∀ y : Fin J.numVars, y.val ∈ W → σ y = τ₁ y := fun y hy => ite_eq_left hy
  have hσ₂ : ∀ y : Fin J.numVars, y.val ∉ W → σ y = τ₂ y := fun y hy => ite_eq_right hy
  refine ⟨σ, ⟨fun y => ?_, fun c hc => ?_⟩, hσ₁, hσ₂⟩
  · by_cases hy : y.val ∈ W
    · rw [hσ₁ y hy]
      exact hdom₁ y
    · rw [hσ₂ y hy]
      exact hdom₂ y
  · have hsc : ∀ i : Fin c.scope.length, c.scope[i.val] < J.numVars :=
      fun i => (hwfJ.2.2 c hc).1 _ (List.getElem_mem i.isLt)
    by_cases hW : ∃ u ∈ c.scope, u ∈ W
    · have hall := hclosed c hc hW
      obtain ⟨_, hrel⟩ := hsat₁ c hc hall
      refine ⟨hsc, ?_⟩
      have heq : (fun i : Fin c.scope.length => σ ⟨c.scope[i.val], hsc i⟩) =
          fun i : Fin c.scope.length => τ₁ ⟨c.scope[i.val], hsc i⟩ :=
        funext fun i => hσ₁ ⟨c.scope[i.val], hsc i⟩ (hall _ (List.getElem_mem i.isLt))
      exact heq ▸ hrel
    · have hnone : ∀ v ∈ c.scope, v ∉ W := fun v hv hvW => hW ⟨v, hv, hvW⟩
      obtain ⟨_, hrel⟩ := hsat₂ c hc hnone
      refine ⟨hsc, ?_⟩
      have heq : (fun i : Fin c.scope.length => σ ⟨c.scope[i.val], hsc i⟩) =
          fun i : Fin c.scope.length => τ₂ ⟨c.scope[i.val], hsc i⟩ :=
        funext fun i => hσ₂ ⟨c.scope[i.val], hsc i⟩ (hnone _ (List.getElem_mem i.isLt))
      exact heq ▸ hrel

/-- A locally nonempty crucial instance for a nonempty subdomain target or `Set.univ` has at least
one constraint. -/
theorem crucial_constraints_ne_nil {d m : ℕ} [NeZero m] {J : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {hwfJ : J.WellFormed d} {hpolyJ : J.HasPolymorphism d w}
    (hlocJ : J.isLocallyNonempty = true)
    {U : Set (Fin J.numVars → Fin d)}
    (hcruc : J.IsCrucialFor d w hw_idem hwfJ hpolyJ U)
    (hU : (∃ (x₀ : Fin J.numVars) (B : Set (Fin d)),
            B.Nonempty ∧ B ⊆ J.domSet d x₀.val ∧ U = {σ | σ x₀ ∈ B}) ∨
          (U = Set.univ)) :
    J.constraints ≠ [] := by
  intro hnil
  have hdom := ((J.isLocallyNonempty_iff hwfJ).mp hlocJ).1
  have hmem : ∃ σ ∈ U, ∀ x : Fin J.numVars, σ x ∈ J.domSet d x.val := by
    rcases hU with ⟨x₀, B, ⟨b₀, hb₀⟩, hBsub, rfl⟩ | rfl
    · refine ⟨fun x => if x = x₀ then b₀ else (hdom x).choose, ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq, ite_true]
        exact hb₀
      · intro x
        dsimp only
        by_cases hx : x = x₀
        · subst hx
          rw [ite_eq_left rfl]
          exact hBsub hb₀
        · rw [ite_eq_right hx]
          exact (hdom x).choose_spec
    · exact ⟨fun x => (hdom x).choose, Set.mem_univ _, fun x => (hdom x).choose_spec⟩
  obtain ⟨σ, hσU, hσdom⟩ := hmem
  have hσsol : σ ∈ J.solutionSet d :=
    ⟨hσdom, fun c hc => (List.not_mem_nil (hnil ▸ hc)).elim⟩
  exact Set.eq_empty_iff_forall_notMem.mp hcruc.1 σ ⟨hσsol, hσU⟩

/-- Unified component-exhaustion lemma for crucial instances: if `W = {y | ∃ p, J.IsPath r y p}`
admits a domain-valid assignment `τ₂` satisfying all constraints outside `W`, and gluing any
`τ₁ ∈ U` on `W` with `τ₂` on `Wᶜ` stays in `U`, then every constraint variable is reachable from
`r`. -/
theorem crucial_reachable_all_constraints {d m : ℕ} [NeZero m] {J : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {hwfJ : J.WellFormed d} {hpolyJ : J.HasPolymorphism d w}
    {U : Set (Fin J.numVars → Fin d)}
    (hcruc : J.IsCrucialFor d w hw_idem hwfJ hpolyJ U)
    (r : ℕ)
    (hτ₂ : ∀ k : Fin J.constraints.length,
      (∀ v ∈ J.constraints[k].scope, ¬ ∃ p, J.IsPath r v p) →
      ∃ τ₂ : Fin J.numVars → Fin d,
        (∀ y : Fin J.numVars, τ₂ y ∈ J.domSet d y.val) ∧
        (∀ c ∈ J.constraints, (∀ v ∈ c.scope, ¬ ∃ p, J.IsPath r v p) →
          ∃ hsc : ∀ i : Fin c.scope.length, c.scope[i.val] < J.numVars,
            (fun i => τ₂ ⟨c.scope[i.val], hsc i⟩) ∈ c.relSet d))
    (hUglue : ∀ τ₁ ∈ U, ∀ σ : Fin J.numVars → Fin d,
      (∀ y : Fin J.numVars, (∃ p, J.IsPath r y.val p) → σ y = τ₁ y) → σ ∈ U) :
    ∀ c ∈ J.constraints, ∀ x ∈ c.scope, ∃ p : List PathStep, J.IsPath r x p := by
  let W : Set ℕ := {y | ∃ p, J.IsPath r y p}
  have hclosed : ∀ c ∈ J.constraints, (∃ u ∈ c.scope, u ∈ W) → ∀ v ∈ c.scope, v ∈ W := by
    rintro c hc ⟨u, hu, p, hp⟩ v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    exact ⟨p ++ [⟨c, i, j⟩], MultiSortedCSP.isPath_append_iff.mpr
      ⟨c.scope[i], hp, ⟨c.scope[j], ⟨hc, ⟨hi, rfl⟩, ⟨hj, rfl⟩⟩, rfl⟩⟩⟩
  by_contra h
  push Not at h
  obtain ⟨c₀, hc₀, x₀, hx₀, hx₀_not⟩ := h
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc₀
  have hnone_k : ∀ v ∈ J.constraints[k].scope, ¬ ∃ p, J.IsPath r v p := by
    intro v hv hvW
    obtain ⟨p, hp⟩ := hclosed J.constraints[k] (List.getElem_mem hk) ⟨v, hv, hvW⟩ x₀ hx₀
    exact hx₀_not p hp
  obtain ⟨τ₂, hdom₂, hsat₂⟩ := hτ₂ ⟨k, hk⟩ hnone_k
  obtain ⟨τ₁, hτ₁U, hdom₁, hsat₁_all⟩ := crucial_drop_constraint hcruc ⟨k, hk⟩
  have hsat₁ : ∀ c ∈ J.constraints, (∀ v ∈ c.scope, v ∈ W) →
      ∃ hsc : ∀ i : Fin c.scope.length, c.scope[i.val] < J.numVars,
        (fun i => τ₁ ⟨c.scope[i.val], hsc i⟩) ∈ c.relSet d := by
    intro c hc hall
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    have hjk : (⟨j, hj⟩ : Fin J.constraints.length) ≠ ⟨k, hk⟩ := by
      intro heq
      have hjk' : j = k := congrArg Fin.val heq
      subst hjk'
      obtain ⟨p, hp⟩ := hall x₀ hx₀
      exact hx₀_not p hp
    exact ⟨fun i => (hwfJ.2.2 J.constraints[j] (List.getElem_mem hj)).1 _ (List.getElem_mem i.isLt),
      hsat₁_all ⟨j, hj⟩ hjk⟩
  obtain ⟨σ, hσsol, hσ₁, _⟩ :=
    glue_component_assignments hwfJ W hclosed hdom₁ hdom₂ hsat₁ hsat₂
  have hσU : σ ∈ U := hUglue τ₁ hτ₁U σ hσ₁
  exact Set.eq_empty_iff_forall_notMem.mp hcruc.1 σ ⟨hσsol, hσU⟩

end Cslib.Complexity.FinCSP

/-! ### Public headline theorems -/

public section

namespace Cslib.Complexity.FinCSP

open Cslib.Logic.Polymorphism Turing.MultiTapeTM

/-- **Native polynomial-time shrunk-projection subinstance:** for every fixed domain size `d : ℕ`,
`MultiSortedCSP.shrunkSubinstance d` is computable in deterministic multi-tape polynomial time
under `encMultiSortedCSP` and unary indices. -/
theorem MultiSortedCSP.computableInPolyTime_shrunkSubinstance (d : ℕ) :
    ComputableInPolyTime
      (fun p : (MultiSortedCSP × ℕ) × ℕ => p.1.1.shrunkSubinstance d p.1.2 p.2)
      (encProd (encProd encMultiSortedCSP encUnary) encUnary)
      encMultiSortedCSP := by
  have _ := computableInPolyTime_fixVar
  have _ := computableInPolyTime_shrunkVars
  have _ := computableInPolyTime_projectVars
  polytime [MultiSortedCSP.shrunkSubinstance]

attribute [fun_prop] MultiSortedCSP.computableInPolyTime_shrunkSubinstance

/-- **Specification of `MultiSortedCSP.shrunkSubinstance`:** fixing `x := a`, closing under
cycle-consistency, and projecting onto strictly shrunk variables preserves well-formedness,
bounds every constraint arity by an input constraint's arity, never increases `encMultiSortedCSP`
length, strictly reduces every retained variable's domain cardinality, projects matching
solutions, and preserves every arbitrary-arity idempotent polymorphism. -/
theorem MultiSortedCSP.shrunkSubinstance_spec (d : ℕ) (I : MultiSortedCSP)
    (hwf : I.WellFormed d) {x : ℕ} (hx : x < I.numVars) {a : Fin d} (ha : a ∈ I.domSet d x) :
    let J := I.shrunkSubinstance d x a.val
    let I₁ := (I.fixVar x a.val).cycleConsistentClosure d
    let S := I.shrunkVars I₁
    J.WellFormed d ∧
    S.Nodup ∧
    (∀ y : ℕ, y ∈ S ↔ y < I.numVars ∧ I₁.domSet d y ⊂ I.domSet d y) ∧
    (∀ i : Fin J.numVars,
      (J.domSet d i.val).ncard < (I.domSet d (S[i.val]'(i.isLt))).ncard) ∧
    (∀ c' ∈ J.constraints, ∃ c ∈ I.constraints, c'.scope.length ≤ c.scope.length) ∧
    (encMultiSortedCSP J).length ≤ (encMultiSortedCSP I).length ∧
    (∀ σ ∈ I.solutionSet d, σ ⟨x, hx⟩ = a →
      (fun i : Fin J.numVars => σ ⟨S[i.val]'(i.isLt),
        ((List.mem_filter.mp (List.getElem_mem i.isLt)).1 |> List.mem_range.mp)⟩) ∈
        J.solutionSet d) ∧
    (∀ {K : Type*} {f : (K → Fin d) → Fin d},
      (∀ u : Fin d, f (fun _ => u) = u) → I.HasPolymorphism d f → J.HasPolymorphism d f) := by
  intro J I₁ S
  obtain ⟨hwfK, hsubK, _, hsolK, hpolyK⟩ := fixVar_spec hwf hx ha
  obtain ⟨hwf₁, _, hsol₁⟩ := MultiSortedCSP.cycleConsistentClosure_spec d (I.fixVar x a.val) hwfK
  obtain ⟨hsub₁, hcs₁, _⟩ := cycleConsistentClosure_monotone_spec d (I.fixVar x a.val)
  have hsubI (y : ℕ) : I₁.domSet d y ⊆ I.domSet d y := (hsub₁ y).trans (hsubK y)
  obtain ⟨hS_nodup, hS_sub, hS_pair, hS_mem⟩ := mem_shrunkVars_spec hwf hsubI
  obtain ⟨hwfJ, hdomJ, hlenJ, hsolJ, hpolyJ⟩ := projectVars_spec hwf₁ hS_sub hS_pair
  refine ⟨hwfJ, hS_nodup, hS_mem, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hdom_i : J.domSet d i.val = I₁.domSet d (S[i.val]'(i.isLt)) := hdomJ i
    rw [hdom_i]
    exact Set.ncard_lt_ncard ((hS_mem _).mp (List.getElem_mem i.isLt)).2 (Set.toFinite _)
  · intro c' hc'
    dsimp only [J, MultiSortedCSP.shrunkSubinstance, MultiSortedCSP.projectVars] at hc'
    obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨c, hc, hsc, _⟩ := hcs₁ c₁ hc₁
    exact ⟨c, hc, hsc ▸ (projectTo_spec.{0} (hwf₁.2.2 c₁ hc₁) S).2.1⟩
  · exact hlenJ.trans
      ((length_encMultiSortedCSP_cycleConsistentClosure_le d (I.fixVar x a.val)).trans
        (length_encMultiSortedCSP_fixVar_le ha))
  · intro σ hσ hσx
    exact hsolJ σ (hsol₁.symm ▸ (hsolK σ).mpr ⟨hσ, hσx⟩)
  · intro K f hidem hpoly
    exact hpolyJ (MultiSortedCSP.cycleConsistentClosure_preserves_polymorphism d
      (I.fixVar x a.val) hwfK (hpolyK hidem hpoly))

/-- **Algorithmic to semantic irreducibility:** on a well-formed instance `I`, satisfiability of
all nontrivial shrunk-projection subinstances (`IsShrunkProjSAT`) implies semantic irreducibility
(`IsIrreducible`). -/
theorem MultiSortedCSP.isIrreducible_of_isShrunkProjSAT {d : ℕ} {I : MultiSortedCSP}
    (hwf : I.WellFormed d) (hshrunk : I.IsShrunkProjSAT d) :
    I.IsIrreducible d := by
  intro J hwfJ hweak h1cJ hlocJ hconn hunl x a ha
  have hdom_eq := (MultiSortedCSP.isWeakeningOf_spec hweak).1
  obtain ⟨c₀, hc₀, x₀, hx₀_sc, hunl₀⟩ := hunl
  have hpick :
      ∃ (v : ℕ) (b : Fin d),
        v < I.numVars ∧
        b ∈ J.domSet d v ∧
        (∃ b₁ ∈ J.domSet d v, ∃ b₂ ∈ J.domSet d v, (b₁, b₂) ∉ J.linkedRel d v) ∧
        (∀ c ∈ J.constraints, ∀ y ∈ c.scope, ∃ p, J.IsPath v y p) ∧
        ((∃ c ∈ J.constraints, x.val ∈ c.scope) → x.val = v ∧ a = b) := by
    by_cases hx_act : ∃ c ∈ J.constraints, x.val ∈ c.scope
    · obtain ⟨c₁, hc₁, hx_sc⟩ := hx_act
      obtain ⟨p, hp⟩ := hconn c₀ hc₀ x₀ hx₀_sc c₁ hc₁ x.val hx_sc
      refine ⟨x.val, a, hweak.1 ▸ x.isLt, ha,
        (unlinked_propagates_of_is1Consistent h1cJ hp hunl₀).1,
        fun c hc y hy => hconn c₁ hc₁ x.val hx_sc c hc y hy,
        fun _ => ⟨rfl, rfl⟩⟩
    · obtain ⟨a₁, ha₁, a₂, ha₂, hnl⟩ := hunl₀
      have hx₀I : x₀ < I.numVars := hweak.1 ▸ (hwfJ.2.2 c₀ hc₀).1 x₀ hx₀_sc
      refine ⟨x₀, a₁, hx₀I, ha₁, ⟨a₁, ha₁, a₂, ha₂, hnl⟩,
        fun c hc y hy => hconn c₀ hc₀ x₀ hx₀_sc c hc y hy,
        fun h => (hx_act h).elim⟩
  obtain ⟨v, b, hv, hb, hunl_v, hreach, hmatch⟩ := hpick
  have hnt_v : (I.domSet d v).Nontrivial :=
    hdom_eq v ▸ (unlinked_propagates_of_is1Consistent h1cJ (p := []) rfl hunl_v).2.1
  have hbI : b ∈ I.domSet d v := hdom_eq v ▸ hb
  have hsat := hshrunk v hv hnt_v b hbI
  have hWsub : ∀ c ∈ J.constraints, ∀ y ∈ c.scope,
      y ∈ I.shrunkVars ((I.fixVar v b.val).cycleConsistentClosure d) := by
    intro c hc y hy
    have hyI : y < I.numVars := hweak.1 ▸ (hwfJ.2.2 c hc).1 y hy
    exact activeVars_subset_shrunkVars_of_unlinked hwf hweak h1cJ hv hb hunl_v hyI
      (hreach c hc y hy)
  exact lift_shrunkSubinstance_solution_to_weakening hwf hwfJ hweak hlocJ hv hbI hWsub hsat
    x a ha hmatch

/-- **Connectivity and linkedness of crucial weakenings:** every well-formed, 1-consistent,
locally nonempty crucial critical weakening `J` of an irreducible instance `I` (for a nonempty
subdomain target `U = {σ | σ x₀ ∈ B}` with `(I.solutionSet d).Nonempty`, or for `U = Set.univ`)
has nonempty constraints, is active-connected, and is linked on every active variable (and at `x₀`
in the subdomain-target case). -/
theorem MultiSortedCSP.crucial_connected_and_linked_of_isIrreducible
    {d m : ℕ} [NeZero m] {I J : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hirr : I.IsIrreducible d)
    (hwfJ : J.WellFormed d) (hweak : J.IsWeakeningOf d I)
    (h1cJ : J.Is1Consistent d) (hlocJ : J.isLocallyNonempty = true)
    (hpolyJ : J.HasPolymorphism d w)
    {U : Set (Fin J.numVars → Fin d)}
    (hcruc : J.IsCrucialFor d w hw_idem hwfJ hpolyJ U)
    (hU : (∃ (x₀ : Fin J.numVars) (B : Set (Fin d)),
            B.Nonempty ∧ B ⊆ J.domSet d x₀.val ∧
            U = {σ | σ x₀ ∈ B} ∧ (I.solutionSet d).Nonempty) ∨
          (U = Set.univ)) :
    J.constraints ≠ [] ∧
    (∀ c₁ ∈ J.constraints, ∀ x ∈ c₁.scope, ∀ c₂ ∈ J.constraints, ∀ y ∈ c₂.scope,
      ∃ p : List PathStep, J.IsPath x y p) ∧
    (∀ c ∈ J.constraints, ∀ x ∈ c.scope,
      ∀ a₁ ∈ J.domSet d x, ∀ a₂ ∈ J.domSet d x, (a₁, a₂) ∈ J.linkedRel d x) ∧
    (∀ (x₀ : Fin J.numVars) (B : Set (Fin d)),
      U = {σ | σ x₀ ∈ B} → (I.solutionSet d).Nonempty →
      (∀ c ∈ J.constraints, ∀ x ∈ c.scope, ∃ p : List PathStep, J.IsPath x₀.val x p) ∧
      ∀ a₁ ∈ J.domSet d x₀.val, ∀ a₂ ∈ J.domSet d x₀.val, (a₁, a₂) ∈ J.linkedRel d x₀.val) := by
  have hJne : J.constraints ≠ [] :=
    crucial_constraints_ne_nil hlocJ hcruc <|
      hU.imp (fun ⟨x₀, B, hBne, hBsub, hUeq, _⟩ => ⟨x₀, B, hBne, hBsub, hUeq⟩) id
  have hreach_sub : ∀ (x₀ : Fin J.numVars) (B : Set (Fin d)),
      U = {σ | σ x₀ ∈ B} → (I.solutionSet d).Nonempty →
      ∀ c ∈ J.constraints, ∀ x ∈ c.scope, ∃ p : List PathStep, J.IsPath x₀.val x p := by
    rintro x₀ B hUeq ⟨σI, hσI⟩
    have hσJ := (MultiSortedCSP.isWeakeningOf_spec hweak).2.1 σI hσI
    exact crucial_reachable_all_constraints hcruc x₀.val
      (fun _ _ => ⟨σI ∘ Fin.cast hweak.1, hσJ.1, fun c hc _ => hσJ.2 c hc⟩)
      fun τ₁ hτ₁ σ hσ => by
        simp only [hUeq, Set.mem_ofPred_eq] at hτ₁ ⊢
        rwa [hσ x₀ ⟨[], rfl⟩]
  have hconn : ∀ c₁ ∈ J.constraints, ∀ x ∈ c₁.scope, ∀ c₂ ∈ J.constraints, ∀ y ∈ c₂.scope,
      ∃ p : List PathStep, J.IsPath x y p := by
    intro c₁ hc₁ x hx c₂ hc₂ y hy
    rcases hU with ⟨x₀, B, _, _, hUeq, hIsat⟩ | hUeq
    · obtain ⟨p₁, hp₁⟩ := hreach_sub x₀ B hUeq hIsat c₁ hc₁ x hx
      obtain ⟨p₂, hp₂⟩ := hreach_sub x₀ B hUeq hIsat c₂ hc₂ y hy
      exact ⟨reversePath p₁ ++ p₂, MultiSortedCSP.isPath_append_iff.mpr ⟨x₀.val, hp₁.reverse, hp₂⟩⟩
    · obtain ⟨k₁, hk₁, rfl⟩ := List.mem_iff_getElem.mp hc₁
      obtain ⟨τ₂, _, hdom₂, hsat₂⟩ := crucial_drop_constraint hcruc ⟨k₁, hk₁⟩
      exact crucial_reachable_all_constraints hcruc x
        (fun _ _ => ⟨τ₂, hdom₂, fun c hc hnone => by
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
          exact ⟨fun i => (hwfJ.2.2 _ (List.getElem_mem hj)).1 _ (List.getElem_mem i.isLt),
            hsat₂ ⟨j, hj⟩ fun heq => hnone x ((Fin.mk.inj heq).symm ▸ hx) ⟨[], rfl⟩⟩⟩)
        (fun _ _ _ _ => hUeq.symm ▸ Set.mem_univ _) c₂ hc₂ y hy
  have hlink : ∀ c ∈ J.constraints, ∀ x ∈ c.scope,
      ∀ a₁ ∈ J.domSet d x, ∀ a₂ ∈ J.domSet d x, (a₁, a₂) ∈ J.linkedRel d x := by
    by_contra h
    push Not at h
    have hsub := hirr J hwfJ hweak h1cJ hlocJ hconn h
    obtain ⟨σ, hσsol, hσU⟩ : ∃ σ ∈ J.solutionSet d, σ ∈ U := by
      rcases hU with ⟨x₀, B, ⟨b₀, hb₀⟩, hBsub, hUeq, _⟩ | hUeq
      · obtain ⟨σ, hσsol, hσx₀⟩ := hsub x₀ b₀ (hBsub hb₀)
        exact ⟨σ, hσsol, hUeq.symm ▸ Set.mem_ofPred.mpr (hσx₀.symm ▸ hb₀)⟩
      · obtain ⟨c, hc, x, hx, a₁, ha₁, _, _⟩ := h
        obtain ⟨σ, hσsol, _⟩ := hsub ⟨x, (hwfJ.2.2 c hc).1 x hx⟩ a₁ ha₁
        exact ⟨σ, hσsol, hUeq.symm ▸ Set.mem_univ _⟩
    exact Set.eq_empty_iff_forall_notMem.mp hcruc.1 σ ⟨hσsol, hσU⟩
  refine ⟨hJne, hconn, hlink, fun x₀ B hUeq hIsat => ?_⟩
  have hreach := hreach_sub x₀ B hUeq hIsat
  refine ⟨hreach, fun a₁ ha₁ a₂ ha₂ => ?_⟩
  have h0lt : 0 < J.constraints.length := List.length_pos_of_ne_nil hJne
  have hsc_pos : 0 < J.constraints[0].scope.length := by
    obtain ⟨_, hcrit, _⟩ := hcruc.2 ⟨0, h0lt⟩
    obtain ⟨t, ht⟩ := ((J.isLocallyNonempty_iff hwfJ).mp hlocJ).2 _ (List.getElem_mem h0lt)
    exact Nat.lt_of_lt_of_le Nat.zero_lt_two <| by
      simpa only [Fintype.card_fin, Fin.getElem_fin] using
        hcrit.1.two_le_card hcrit.2.1.2.1 fun _ =>
          ⟨isEmptyElim, Set.mem_ofPred.mpr (Set.mem_of_eq_of_mem (funext isEmptyElim) ht)⟩
  obtain ⟨p, hp⟩ := hreach J.constraints[0] (List.getElem_mem h0lt)
    J.constraints[0].scope[0] (List.getElem_mem hsc_pos)
  cases p with
  | nil =>
    exact hlink _ (List.getElem_mem h0lt) x₀.val (hp ▸ List.getElem_mem hsc_pos) a₁ ha₁ a₂ ha₂
  | cons s _ =>
    rcases hp with ⟨_, ⟨hs_mem, ⟨hi, hsrc⟩, _⟩, _⟩
    exact hlink s.constraint hs_mem x₀.val (hsrc ▸ List.getElem_mem hi) a₁ ha₁ a₂ ha₂

/-- **Synchronized path-tail covering with absorption propagation:** on a well-formed,
cycle-consistent instance `J` that is linked at `x₀`, any nonempty subdomain subset
`B ⊆ J.domSet d x₀.val` admits a closed path `q` at `x₀` with nontrivial step positions covering
`J.domSet d x₀.val` from `B`, propagating `IdemAlg.IsAbsorbingInBy` for every idempotent `m`-ary
polymorphism `w` of `J` along every valid path `p₁` from `x₀`, and lifting to a well-formed,
cycle-consistent covering `J'` preserving arbitrary-arity polymorphisms, with a fresh spine `v`
from `root` to `incl x₀` and solution lifting into `σ' root ∈ B`. -/
theorem MultiSortedCSP.exists_sync_pathCovering_of_linked
    {d : ℕ} {J : MultiSortedCSP}
    (hwf : J.WellFormed d)
    (hcc : J.IsCycleConsistent d)
    (x₀ : Fin J.numVars)
    (hlink : ∀ a₁ ∈ J.domSet d x₀.val, ∀ a₂ ∈ J.domSet d x₀.val,
      (a₁, a₂) ∈ J.linkedRel d x₀.val)
    {B : Set (Fin d)} (hBne : B.Nonempty) (hBsub : B ⊆ J.domSet d x₀.val) :
    ∃ (q : List PathStep),
      J.IsPath x₀.val x₀.val q ∧
      (∀ s ∈ q, s.srcPos ≠ s.dstPos) ∧
      (∀ b ∈ J.domSet d x₀.val, ∃ a ∈ B, (a, b) ∈ pathRel d q) ∧
      (∀ {m : ℕ} [NeZero m] {w : (Fin m → Fin d) → Fin d}
        (hw_idem : ∀ a : Fin d, w (fun _ => a) = a) (hpoly : J.HasPolymorphism d w)
        {k : ℕ} (t : (IdemAlg.wnuSig m).toLanguage.Term (Fin k)),
        (J.domWNUAlg d w hw_idem hpoly x₀).IsAbsorbingInBy t
          {a : J.domSet d x₀.val | a.val ∈ B} Set.univ →
        ∀ (p₁ : List PathStep) (y : Fin J.numVars),
          J.IsPath x₀.val y.val p₁ →
          (J.domWNUAlg d w hw_idem hpoly y).IsAbsorbingInBy t
            {b : J.domSet d y.val | ∃ a ∈ B, (a, b.val) ∈ pathRel d p₁} Set.univ) ∧
      ∃ (J' : MultiSortedCSP) (φ : Fin J'.numVars → Fin J.numVars)
        (incl : Fin J.numVars → Fin J'.numVars) (root : Fin J'.numVars)
        (q' : List PathStep) (hq'len : q'.length = q.length)
        (v : Fin (q.length + 1) → Fin J'.numVars),
        J'.WellFormed d ∧
        J'.IsCovering d J φ ∧
        J'.IsCycleConsistent d ∧
        (∀ {K : Type*} {f : (K → Fin d) → Fin d},
          J.HasPolymorphism d f → J'.HasPolymorphism d f) ∧
        (∀ x : Fin J.numVars, φ (incl x) = x) ∧
        φ root = x₀ ∧
        Function.Injective v ∧
        v ⟨0, Nat.zero_lt_succ _⟩ = root ∧
        v ⟨q.length, Nat.lt_succ_self _⟩ = incl x₀ ∧
        (∀ k : Fin q.length,
          J'.ValidStep (q'[k.val]'(hq'len.symm ▸ k.isLt)) (v k.castSucc).val (v k.succ).val ∧
          stepRel d (q'[k.val]'(hq'len.symm ▸ k.isLt)) = stepRel d q[k.val] ∧
          (∀ x : Fin J.numVars, v k.castSucc ≠ incl x)) ∧
        J'.IsPath root.val (incl x₀).val q' ∧
        pathRel d q' = pathRel d q ∧
        (∀ σ ∈ J'.solutionSet d, (σ ∘ incl) ∈ J.solutionSet d) ∧
        (∀ σ ∈ J.solutionSet d, ∃ σ' ∈ J'.solutionSet d,
          σ' ∘ incl = σ ∧ σ' root ∈ B) := by
  obtain ⟨a₀, ha₀B⟩ := hBne
  have ha₀ : a₀ ∈ J.domSet d x₀.val := hBsub ha₀B
  classical
  let S : Finset (Fin d × Fin d) :=
    Finset.univ.filter fun p => p.1 = a₀ ∧ p.2 ∈ J.domSet d x₀.val
  obtain ⟨q₀, hq₀, hcov₀⟩ :=
    J.exists_sync_path_of_isCycleConsistent hcc x₀.isLt (p₀ := []) rfl S fun p hp => by
      rcases p with ⟨a₁, b⟩
      obtain ⟨ha₁, hb⟩ := (Finset.mem_filter.mp hp).2
      dsimp only at ha₁
      obtain ⟨_, _, path, hpath, hrel⟩ := hlink a₀ ha₀ b hb
      exact ⟨ha₁.symm ▸ ha₀, path, hpath, ha₁.symm ▸ hrel⟩
  let q := q₀.filter fun s => decide (s.srcPos ≠ s.dstPos)
  obtain ⟨hq, hneq, hsub⟩ := MultiSortedCSP.filter_nontrivPos_spec (d := d) hq₀
  have hcovB : ∀ b ∈ J.domSet d x₀.val, ∃ a ∈ B, (a, b) ∈ pathRel d q := fun b hb =>
    ⟨a₀, ha₀B, hsub (hcov₀ (a₀, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hb⟩))⟩
  have hdom_tup : ∀ c ∈ J.constraints, ∀ t ∈ c.relSet d,
      ∀ i : Fin c.scope.length, t i ∈ J.domSet d c.scope[i.val] :=
    fun c hc t ht => (hcc.1.1 c hc t ht).1
  obtain ⟨J', φ, incl, root, q', hq'len, v,
      hwf', hcov, hφ_incl, hφ_root, hv_inj, hv0, hvL, hv_steps,
      hpath', hpathRel', hpull, hlift⟩ :=
    MultiSortedCSP.exists_pathTailCovering hwf hdom_tup x₀ q hq hneq hcovB
  have hcov_spec := MultiSortedCSP.isCovering_spec hcov
  exact ⟨q, hq, hneq, hcovB,
    fun {m} _ {w} hw_idem hpoly {k} t htabs p₁ y hp₁ =>
      MultiSortedCSP.isAbsorbingInBy_pathRel_image hw_idem hcc.1 hpoly hp₁ htabs,
    J', φ, incl, root, q', hq'len, v,
    hwf', hcov, hcov_spec.2.2.2.1 hcc, hcov_spec.2.2.2.2.1,
    hφ_incl, hφ_root, hv_inj, hv0, hvL, hv_steps, hpath', hpathRel', hpull, hlift⟩

end Cslib.Complexity.FinCSP

end

/-! ### Inline non-vacuity and boundary witnesses -/

namespace Cslib.Complexity.FinCSP

open Cslib.Logic.Polymorphism

-- Witness 1: 3-element counterexample `I3` on `Fin 3` (well-formed, 1-consistent, linked on
-- variable 0, satisfiable via `(2, 2, 2)`, yet NOT `IsShrunkProjSAT 3` because fixing `x = 0` to
-- `0` makes `(I3.fixVar 0 0).cycleConsistentClosure 3` have empty domain at `0`).
private example :
    let R : List (List ℕ) := [[0, 1], [1, 0], [2, 2]]
    let Rlink : List (List ℕ) := [[0, 0], [0, 1], [1, 1], [1, 2], [2, 2]]
    let I3 : MultiSortedCSP :=
      ⟨3, [[0, 1, 2], [0, 1, 2], [0, 1, 2]],
        [⟨[0, 1], R⟩, ⟨[1, 2], R⟩, ⟨[2, 0], R⟩, ⟨[0, 1], Rlink⟩]⟩
    I3.WellFormed 3 ∧
    I3.Is1Consistent 3 ∧
    (∀ a₁ ∈ I3.domSet 3 0, ∀ a₂ ∈ I3.domSet 3 0, (a₁, a₂) ∈ I3.linkedRel 3 0) ∧
    (fun _ : Fin I3.numVars => (2 : Fin 3)) ∈ I3.solutionSet 3 ∧
    ¬ I3.IsShrunkProjSAT 3 := by
  intro R Rlink I3
  have hdom (x : ℕ) (hx : x < 3) (a : Fin 3) : a ∈ I3.domSet 3 x := by
    match x, hx with
    | 0, _ | 1, _ | 2, _ => fin_cases a <;> exact show _ ∈ [0, 1, 2] from by decide
  have hwf : I3.WellFormed 3 := by
    have h : (I3.domains.all (·.all (· < 3)) && I3.constraints.all (fun c =>
        c.scope.all (· < I3.numVars) &&
        c.tuples.all (fun t => t.length == c.scope.length && t.all (· < 3)))) = true := by decide
    refine ⟨rfl, ?_⟩
    simpa only [MultiConstraint.WellFormed, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq, beq_iff_eq] using h
  have h1c : I3.Is1Consistent 3 := by
    refine ⟨fun c hc _ _ => ?_, fun c hc i a _ => ?_⟩
    · simp only [I3, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;>
        exact ⟨fun i => by fin_cases i <;> exact hdom _ (by decide) _,
          fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all⟩
    · simp only [I3, List.mem_cons, List.not_mem_nil, or_false] at hc
      have hR (i : Fin 2) (a : Fin 3) :
          ∃ t : Fin 2 → Fin 3, List.ofFn (fun j => (t j).val) ∈ R ∧ t i = a :=
        ⟨fun j => if j = i then a else match a with | 0 => 1 | 1 => 0 | 2 => 2,
          by fin_cases i <;> fin_cases a <;> decide, by simp⟩
      rcases hc with rfl | rfl | rfl | rfl <;> first
        | exact hR i a
        | exact ⟨fun _ => a, by fin_cases a <;> exact show List.ofFn _ ∈ Rlink from by decide, rfl⟩
  have hlink : ∀ a₁ ∈ I3.domSet 3 0, ∀ a₂ ∈ I3.domSet 3 0, (a₁, a₂) ∈ I3.linkedRel 3 0 := by
    have hd := hdom 0 (by omega)
    let cl : MultiConstraint := ⟨[0, 1], Rlink⟩
    have hcl : cl ∈ I3.constraints :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hmk (a b : Fin 3) (h1 : [a.val, b.val] ∈ Rlink) (h2 : [b.val, b.val] ∈ Rlink) :
        (a, b) ∈ I3.linkedRel 3 0 :=
      ⟨hd a, hd b, [⟨cl, 0, 1⟩, ⟨cl, 1, 0⟩],
        ⟨1, ⟨hcl, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩⟩,
          0, ⟨hcl, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩⟩, rfl⟩,
        ⟨b, ⟨by decide, by decide, fun | 0 => a | 1 => b, h1, rfl, rfl⟩,
          ⟨b, ⟨by decide, by decide, fun _ => b, h2, rfl, rfl⟩, rfl⟩⟩⟩
    have heq := linkedRel_equivalence 3 I3 0
    have h0 (a : Fin 3) : ((0 : Fin 3), a) ∈ I3.linkedRel 3 0 := by
      fin_cases a
      · exact heq.refl ⟨0, hd 0⟩
      · exact hmk 0 1 (by decide) (by decide)
      · exact heq.trans (x := ⟨0, hd 0⟩) (y := ⟨1, hd 1⟩) (z := ⟨2, hd 2⟩)
          (hmk 0 1 (by decide) (by decide)) (hmk 1 2 (by decide) (by decide))
    exact fun a₁ ha₁ a₂ ha₂ => heq.trans (x := ⟨a₁, ha₁⟩) (y := ⟨0, hd 0⟩) (z := ⟨a₂, ha₂⟩)
      (heq.symm (x := ⟨0, hd 0⟩) (y := ⟨a₁, ha₁⟩) (h0 a₁)) (h0 a₂)
  refine ⟨hwf, h1c, hlink, ⟨fun x => hdom x.val x.isLt 2, fun c hc => ?_⟩, fun hshrunk => ?_⟩
  · simp only [I3, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      exact ⟨fun i => by fin_cases i <;> decide,
        by simp only [MultiConstraint.relSet, Set.mem_ofPred_eq]; decide⟩
  · obtain ⟨σ, hσ⟩ := hshrunk 0 (by decide)
      ⟨0, hdom 0 (by omega) 0, 1, hdom 0 (by omega) 1, by decide⟩ 0 (hdom 0 (by omega) 0)
    have hdom0 : (I3.shrunkSubinstance 3 0 0).domains = [[], [], []] := by decide
    have h0lt : 0 < (I3.shrunkSubinstance 3 0 0).numVars := by decide
    have hmem := hσ.1 ⟨0, h0lt⟩
    simp only [MultiSortedCSP.domSet, Set.mem_ofPred_eq, Fin.val_zero, hdom0,
      List.getD_cons_zero] at hmem
    exact List.not_mem_nil hmem

-- Witness 2: 2-coloring edge on `Fin 2` satisfies `IsShrunkProjSAT 2`, whereas the 2-coloring
-- triangle on `Fin 2` fails `IsShrunkProjSAT 2` (fixing `x = 0` to `0` collapses all domains).
private example :
    let k2Edge : MultiSortedCSP :=
      ⟨2, [[0, 1], [0, 1]], [⟨[0, 1], [[0, 1], [1, 0]]⟩]⟩
    let k3TwoColor : MultiSortedCSP :=
      ⟨3, [[0, 1], [0, 1], [0, 1]],
        [⟨[0, 1], [[0, 1], [1, 0]]⟩, ⟨[1, 2], [[0, 1], [1, 0]]⟩, ⟨[2, 0], [[0, 1], [1, 0]]⟩]⟩
    k2Edge.IsShrunkProjSAT 2 ∧ ¬ k3TwoColor.IsShrunkProjSAT 2 := by
  intro k2Edge k3TwoColor
  constructor
  · intro x hx _ a _
    have hsol (x : ℕ) (a : Fin 2) (σ : Fin (k2Edge.shrunkSubinstance 2 x a.val).numVars → Fin 2)
        (hdom : (List.finRange (k2Edge.shrunkSubinstance 2 x a.val).numVars).all (fun y =>
          ((k2Edge.shrunkSubinstance 2 x a.val).domains.getD y.val []).any (· == (σ y).val)) =
          true)
        (hcs : (k2Edge.shrunkSubinstance 2 x a.val).constraints.all (fun c =>
          c.scope.all (fun v => decide (v < (k2Edge.shrunkSubinstance 2 x a.val).numVars)) &&
          c.tuples.any (· == c.scope.map (fun v =>
            if h : v < (k2Edge.shrunkSubinstance 2 x a.val).numVars then (σ ⟨v, h⟩).val else 0))) =
          true) :
        ((k2Edge.shrunkSubinstance 2 x a.val).solutionSet 2).Nonempty := by
      refine ⟨σ, fun y => ?_, fun c hc => ?_⟩
      · have hy := List.all_eq_true.mp hdom y (List.mem_finRange y)
        simpa only [MultiSortedCSP.domSet, Set.mem_ofPred_eq, List.any_eq_true, beq_iff_eq,
          exists_eq_right] using hy
      · have h1 := List.all_eq_true.mp hcs c hc
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.any_eq_true,
          beq_iff_eq, exists_eq_right] at h1
        have hsc : ∀ i : Fin c.scope.length,
            c.scope[i.val] < (k2Edge.shrunkSubinstance 2 x a.val).numVars :=
          fun i => h1.1 _ (List.getElem_mem i.isLt)
        refine ⟨hsc, ?_⟩
        dsimp only [MultiConstraint.relSet, Set.mem_ofPred_eq]
        have heq : List.ofFn (fun i : Fin c.scope.length => (σ ⟨c.scope[i.val], hsc i⟩).val) =
            c.scope.map (fun v =>
              if h : v < (k2Edge.shrunkSubinstance 2 x a.val).numVars then (σ ⟨v, h⟩).val else 0) :=
          List.ext_getElem (by simp only [List.length_ofFn, List.length_map]) fun i hi _ => by
            have hi' : i < c.scope.length := by simpa only [List.length_ofFn] using hi
            simp only [List.getElem_ofFn, List.getElem_map, hsc ⟨i, hi'⟩, ↓reduceDIte]
        exact heq ▸ h1.2
    have hx' : x = 0 ∨ x = 1 := by dsimp only [k2Edge] at hx; omega
    rcases hx' with rfl | rfl <;> fin_cases a
    · exact hsol 0 0 (fun y => if y.val = 0 then 0 else 1) (by decide) (by decide)
    · exact hsol 0 1 (fun y => if y.val = 0 then 1 else 0) (by decide) (by decide)
    · exact hsol 1 0 (fun y => if y.val = 0 then 1 else 0) (by decide) (by decide)
    · exact hsol 1 1 (fun y => if y.val = 0 then 0 else 1) (by decide) (by decide)
  · intro hshrunk
    have hnt : (k3TwoColor.domSet 2 0).Nontrivial :=
      ⟨0, show 0 ∈ k3TwoColor.domains.getD 0 [] from by decide,
       1, show 1 ∈ k3TwoColor.domains.getD 0 [] from by decide, by decide⟩
    obtain ⟨σ, hσ⟩ := hshrunk 0 (by decide) hnt 0
      (show 0 ∈ k3TwoColor.domains.getD 0 [] from by decide)
    have hdom0 : (k3TwoColor.shrunkSubinstance 2 0 0).domains = [[], [], []] := by decide
    have h0lt : 0 < (k3TwoColor.shrunkSubinstance 2 0 0).numVars := by decide
    have hmem := hσ.1 ⟨0, h0lt⟩
    simp only [MultiSortedCSP.domSet, Set.mem_ofPred_eq, Fin.val_zero, hdom0,
      List.getD_cons_zero] at hmem
    exact List.not_mem_nil hmem

-- Witness 3: Non-vacuity of `exists_sync_pathCovering_of_linked` on proper `B = {0} ⊂ Fin 2`,
-- exhibiting a 2-step closed path `q` with `1 ≤ q.length` and `∀ s ∈ q, s.srcPos ≠ s.dstPos`
-- covering `J2.domSet 2 0 = {0, 1}` from `B = {0}`.
private example :
    let J2 : MultiSortedCSP :=
      ⟨2, [[0, 1], [0, 1]], [⟨[0, 1], [[0, 0], [0, 1], [1, 0], [1, 1]]⟩]⟩
    ∃ q : List PathStep,
      1 ≤ q.length ∧
      J2.IsPath 0 0 q ∧
      (∀ s ∈ q, s.srcPos ≠ s.dstPos) ∧
      (∀ b ∈ J2.domSet 2 0, ∃ a ∈ ({(0 : Fin 2)} : Set (Fin 2)), (a, b) ∈ pathRel 2 q) := by
  intro J2
  let c : MultiConstraint := ⟨[0, 1], [[0, 0], [0, 1], [1, 0], [1, 1]]⟩
  refine ⟨[⟨c, 0, 1⟩, ⟨c, 1, 0⟩], by decide,
    ⟨1, ⟨List.mem_singleton_self c, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩⟩,
      0, ⟨List.mem_singleton_self c, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩⟩, rfl⟩,
    by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
       rcases hs with rfl | rfl <;> decide,
    fun b _ => ⟨0, rfl, ?_⟩⟩
  fin_cases b
  · exact ⟨0, ⟨by decide, by decide, fun | 0 => 0 | 1 => 0,
        show List.ofFn _ ∈ c.tuples from by decide, rfl, rfl⟩,
      ⟨0, ⟨by decide, by decide, fun | 0 => 0 | 1 => 0,
        show List.ofFn _ ∈ c.tuples from by decide, rfl, rfl⟩, rfl⟩⟩
  · exact ⟨0, ⟨by decide, by decide, fun | 0 => 0 | 1 => 0,
        show List.ofFn _ ∈ c.tuples from by decide, rfl, rfl⟩,
      ⟨1, ⟨by decide, by decide, fun | 0 => 1 | 1 => 0,
        show List.ofFn _ ∈ c.tuples from by decide, rfl, rfl⟩, rfl⟩⟩

-- Witness 4: Boundary cases — `d = 0` / empty domains, singleton domain (`q = []`), and
-- isolated variable `2` in `isoInst`.
private example :
    let zeroDom : MultiSortedCSP := ⟨1, [[]], []⟩
    let singInst : MultiSortedCSP := ⟨1, [[0]], []⟩
    let isoInst : MultiSortedCSP :=
      ⟨3, [[0, 1], [0, 1], [0, 1]], [⟨[0, 1], [[0, 0], [1, 1]]⟩]⟩
    zeroDom.IsShrunkProjSAT 0 ∧
    singInst.IsShrunkProjSAT 2 ∧
    (∀ b ∈ singInst.domSet 2 0,
      ∃ a ∈ ({(0 : Fin 2)} : Set (Fin 2)), (a, b) ∈ pathRel 2 []) ∧
    isoInst.IsShrunkProjSAT 2 := by
  intro zeroDom singInst isoInst
  refine ⟨fun _ _ _ a _ => a.elim0, ?_, ?_, ?_⟩
  · intro x hx hnt _ _
    have hx0 : x = 0 := by dsimp only [singInst] at hx; omega
    subst hx0
    obtain ⟨a, ha, b, hb, hab⟩ := hnt
    fin_cases a <;> fin_cases b <;> simp_all [singInst, MultiSortedCSP.domSet]
  · intro b hb
    fin_cases b
    · exact ⟨0, rfl, rfl⟩
    · simp [singInst, MultiSortedCSP.domSet] at hb
  · intro x hx _ a _
    have hcheck (x : ℕ) (a : Fin 2)
        (hdom : (isoInst.shrunkSubinstance 2 x a.val).domains.all
          (fun dom => dom.any (· == a.val)) = true)
        (hdomlen : (isoInst.shrunkSubinstance 2 x a.val).domains.length =
          (isoInst.shrunkSubinstance 2 x a.val).numVars)
        (hcs : (isoInst.shrunkSubinstance 2 x a.val).constraints.all (fun c =>
          c.scope.all (fun v => decide (v < (isoInst.shrunkSubinstance 2 x a.val).numVars)) &&
          c.tuples.any (· == List.replicate c.scope.length a.val)) = true) :
        ((isoInst.shrunkSubinstance 2 x a.val).solutionSet 2).Nonempty := by
      refine ⟨fun _ => a, fun y => ?_, fun c hc => ?_⟩
      · have hy : y.val < (isoInst.shrunkSubinstance 2 x a.val).domains.length :=
          hdomlen.symm ▸ y.isLt
        rw [MultiSortedCSP.mem_domSet_iff_of_lt hy]
        have hmem := List.all_eq_true.mp hdom _ (List.getElem_mem hy)
        simpa only [List.any_eq_true, beq_iff_eq, exists_eq_right] using hmem
      · have h1 := List.all_eq_true.mp hcs c hc
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.any_eq_true,
          beq_iff_eq, exists_eq_right] at h1
        refine ⟨fun i => h1.1 _ (List.getElem_mem i.isLt), ?_⟩
        dsimp only [MultiConstraint.relSet, Set.mem_ofPred_eq]
        simpa only [List.ofFn_const] using h1.2
    have hx' : x = 0 ∨ x = 1 ∨ x = 2 := by dsimp only [isoInst] at hx; omega
    rcases hx' with rfl | rfl | rfl <;> fin_cases a <;>
      exact hcheck _ _ (by decide) (by decide) (by decide)

end Cslib.Complexity.FinCSP
