/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Irreducible

import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.ExpandedCovering.AcyclicCovering
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.ExpandedCovering.Closure
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Irreducible.PathCovering
import CslibFrontier.Logics.Polymorphism.Absorption.Binary
import Mathlib.Tactic.FinCases

/-!
# Expanded Coverings, Consistent Strategies, and Linked-Crucial Extraction for Multi-Sorted CSPs

This module establishes the weak-covering, linked-crucial extraction, binary-absorbing consistent
strategy, acyclic path-family covering, and multi-anchor synchronized path-covering primitives for
multi-sorted finite-domain CSP instances (`MultiSortedCSP`):

1. **Weak coverings and semantic irreducibility** (`ConstraintsImpliedBy`, `HasWeakCovering`,
   `MultiSortedCSP.IsIrreducible.of_hasWeakCovering`): a weak-covering morphism
   `φ : Fin J.numVars → Fin I.numVars` subsuming both `MultiSortedCSP.IsWeakeningOf` and
   `MultiSortedCSP.IsCovering` pulls back `MultiSortedCSP.IsIrreducible d` from any well-formed,
   cycle-consistent instance `I` with nonempty variable domains.
2. **Linked crucial extraction** (`exists_linked_crucial_of_disjoint_subdomain`): any satisfiable,
   well-formed, cycle-consistent, irreducible, `w`-invariant instance avoiding `{σ | σ x₀ ∈ B}`
   for nonempty `B ⊆ I.domSet d x₀.val` weakens to a nonempty, active-connected, linked,
   irreducible, cycle-consistent crucial critical instance.
3. **Subalgebra families and binary-absorbing consistent strategies** (`restrictAllDoms`,
   `IsSubalgFamily`, `IsConsistentStrategy`, `restrictVarDom_binAbs_consistentStrategy`):
   in a well-formed, locally nonempty, cycle-consistent instance with idempotent polymorphism
   `w`, restricting `x₀` to a nonempty binary `t`-absorbing subdomain and taking cycle-consistency
   closure yields a consistent strategy whose domains remain `t`-absorbing at every variable.
4. **Acyclic path-family coverings** (`exists_acyclic_covering_of_paths`): any finite family of
   valid paths starting at `x₀` in a well-formed, locally nonempty, 1-consistent instance lifts to
   a well-formed, locally nonempty, cycle-consistent covering with acyclic incidence graph and
   identical per-path `pathRel`.
5. **Multi-anchor synchronized path coverings** (`exists_multiSync_pathCovering_of_linked`):
   iteratively attaching path-tail coverings along `MultiSortedCSP.exists_pathTailCovering`
   at injective linked variables `xs : Fin r → Fin J.numVars` yields a well-formed,
   cycle-consistent, irreducible covering preserving the special-WNU polymorphism `w`, with
   injective roots, synchronizing paths from each `B i`, solution pullback, and simultaneous
   solution lifting into `∀ i, σ' (roots i) ∈ B i`.

## Main definitions

* `Cslib.Complexity.FinCSP.ConstraintsImpliedBy`: constraint implication along `φ`.
* `Cslib.Complexity.FinCSP.HasWeakCovering`: unified weak-covering morphism subsuming
  `IsWeakeningOf` and `IsCovering`.
* `Cslib.Complexity.FinCSP.restrictAllDoms`: simultaneous domain restriction with filtered
  constraints.
* `Cslib.Complexity.FinCSP.IsSubalgFamily`: family of nonempty `w`-invariant subdomains.
* `Cslib.Complexity.FinCSP.IsConsistentStrategy`: `IsSubalgFamily` whose `restrictAllDoms` is
  cycle-consistent and locally nonempty.

## Main results

* `Cslib.Complexity.FinCSP.MultiSortedCSP.IsIrreducible.of_hasWeakCovering`
* `Cslib.Complexity.FinCSP.exists_linked_crucial_of_disjoint_subdomain`
* `Cslib.Complexity.FinCSP.restrictVarDom_binAbs_consistentStrategy`
* `Cslib.Complexity.FinCSP.exists_acyclic_covering_of_paths`
* `Cslib.Complexity.FinCSP.exists_multiSync_pathCovering_of_linked`

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012] (background algebraic foundations).
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017] (background survey on algebraic CSPs).
* [S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*][BurrisSankappanavar1981]
  (background universal-algebra terminology).
-/

namespace Cslib.Complexity.FinCSP

open Cslib.Logic Cslib.Logic.Polymorphism

/-! ### Public definitions -/

public section

/-- Every constraint `c ∈ M.constraints` is implied on its scope by some `c₁ ∈ I₁.constraints` via
a scope index map `idx` compatible with `φ : Fin M.numVars → Fin I₁.numVars`. -/
@[expose] def ConstraintsImpliedBy (d : ℕ) (M I₁ : MultiSortedCSP)
    (φ : Fin M.numVars → Fin I₁.numVars) : Prop :=
  ∀ c ∈ M.constraints, ∃ c₁ ∈ I₁.constraints,
    ∃ idx : Fin c.scope.length → Fin c₁.scope.length,
      (∀ i : Fin c.scope.length, ∃ hy : c.scope[i.val] < M.numVars,
        (φ ⟨c.scope[i.val], hy⟩).val = c₁.scope[(idx i).val]) ∧
      ∀ t : Fin c₁.scope.length → Fin d, t ∈ c₁.relSet d → (t ∘ idx) ∈ c.relSet d

/-- Unified weak-covering morphism `φ : Fin J.numVars → Fin I.numVars` subsuming both
`MultiSortedCSP.IsWeakeningOf` and `MultiSortedCSP.IsCovering`. -/
@[expose] def HasWeakCovering (d : ℕ) (J I : MultiSortedCSP)
    (φ : Fin J.numVars → Fin I.numVars) : Prop :=
  (∀ y : Fin J.numVars, J.domSet d y.val = I.domSet d (φ y).val) ∧
  ConstraintsImpliedBy d J I φ

/-- Restricts every variable's domain list to `D x` and filters every constraint accordingly. -/
@[expose] noncomputable def restrictAllDoms (d : ℕ) (I : MultiSortedCSP)
    (D : Fin I.numVars → Set (Fin d)) : MultiSortedCSP :=
  let doms' := I.domains.zipIdx.map fun (dom, y) =>
    if hy : y < I.numVars then
      dom.filter fun v =>
        @decide (∃ hv : v < d, (⟨v, hv⟩ : Fin d) ∈ D ⟨y, hy⟩) (Classical.propDecidable _)
    else dom
  { numVars := I.numVars
    domains := doms'
    constraints := I.constraints.map (filterConstraint d doms') }

/-- A family of nonempty `w`-invariant subalgebra subdomains `D x ⊆ I.domSet d x.val`. -/
@[expose] def IsSubalgFamily {d m : ℕ} [NeZero m] (I : MultiSortedCSP)
    (w : (Fin m → Fin d) → Fin d) (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hpoly : I.HasPolymorphism d w) (D : Fin I.numVars → Set (Fin d)) : Prop :=
  ∀ x : Fin I.numVars,
    (D x).Nonempty ∧
    D x ⊆ I.domSet d x.val ∧
    (I.domWNUAlg d w hw_idem hpoly x).IsSubalg {a : I.domSet d x.val | a.val ∈ D x}

/-- A consistent strategy on `I` is a `w`-invariant subdomain family `D` whose simultaneous
restriction `restrictAllDoms d I D` is cycle-consistent and locally nonempty. -/
@[expose] def IsConsistentStrategy {d m : ℕ} [NeZero m] (I : MultiSortedCSP)
    (w : (Fin m → Fin d) → Fin d) (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hpoly : I.HasPolymorphism d w) (D : Fin I.numVars → Set (Fin d)) : Prop :=
  IsSubalgFamily I w hw_idem hpoly D ∧
  (restrictAllDoms d I D).IsCycleConsistent d ∧
  (restrictAllDoms d I D).isLocallyNonempty = true

end

/-! ### Internal helpers: weak coverings and irreducibility projection -/

/-- Every well-formed constraint weakening `J.IsWeakeningOf d I` induces `HasWeakCovering`. -/
theorem hasWeakCovering_of_isWeakeningOf {d : ℕ} {J I : MultiSortedCSP}
    (hwfJ : J.WellFormed d) (hweak : J.IsWeakeningOf d I) :
    HasWeakCovering d J I (Fin.cast hweak.1) :=
  ⟨fun y => by simp only [MultiSortedCSP.domSet, hweak.2.1, Fin.val_cast], fun c hc =>
    let ⟨c₀, hc₀, idx, hsc, hrel⟩ := hweak.2.2 c hc
    ⟨c₀, hc₀, idx, fun i =>
      ⟨(hwfJ.2.2 c hc).1 _ (List.getElem_mem i.isLt), (hsc i).symm⟩, hrel⟩⟩

/-- Every covering morphism `J.IsCovering d I φ` induces `HasWeakCovering`. -/
theorem hasWeakCovering_of_isCovering {d : ℕ} {J I : MultiSortedCSP}
    {φ : Fin J.numVars → Fin I.numVars} (hcov : J.IsCovering d I φ) :
    HasWeakCovering d J I φ :=
  ⟨hcov.1, fun c hc =>
    let ⟨c₀, hc₀, hlen, hsc, hrel⟩ := hcov.2 c hc
    ⟨c₀, hc₀, fun i => i.cast hlen.symm, hsc, fun _ ht => (hrel _).mpr ht⟩⟩

/-- Composition of weak-covering morphisms. -/
theorem hasWeakCovering_comp {d : ℕ} {K J I : MultiSortedCSP}
    {ψ : Fin K.numVars → Fin J.numVars} {φ : Fin J.numVars → Fin I.numVars}
    (hJI : HasWeakCovering d J I φ) (hKJ : HasWeakCovering d K J ψ) :
    HasWeakCovering d K I (φ ∘ ψ) :=
  ⟨fun y => (hKJ.1 y).trans (hJI.1 (ψ y)), fun c hc => by
    obtain ⟨c₁, hc₁, idx₁, hsc₁, hrel₁⟩ := hKJ.2 c hc
    obtain ⟨c₂, hc₂, idx₂, hsc₂, hrel₂⟩ := hJI.2 c₁ hc₁
    refine ⟨c₂, hc₂, idx₂ ∘ idx₁, fun i => ?_, fun t ht => hrel₁ _ (hrel₂ t ht)⟩
    obtain ⟨hy, hψy⟩ := hsc₁ i
    obtain ⟨hz, hφz⟩ := hsc₂ (idx₁ i)
    refine ⟨hy, ?_⟩
    have heq : ψ ⟨c.scope[i.val], hy⟩ = ⟨c₁.scope[(idx₁ i).val], hz⟩ := Fin.ext hψy
    exact (congrArg (fun v => (φ v).val) heq).trans hφz⟩

/-- Pushing a valid constraint path forward along `ConstraintsImpliedBy` preserves endpoints and
shrinks `pathRel`. -/
theorem constraintsImpliedBy_pushPath {d : ℕ} {M I₁ : MultiSortedCSP}
    {φ : Fin M.numVars → Fin I₁.numVars} (himp : ConstraintsImpliedBy d M I₁ φ)
    {u v : Fin M.numVars} {p : List PathStep} (hp : M.IsPath u.val v.val p) :
    ∃ p₁ : List PathStep, I₁.IsPath (φ u).val (φ v).val p₁ ∧ pathRel d p₁ ⊆ pathRel d p := by
  induction p generalizing u with
  | nil =>
    have huv : u = v := Fin.ext hp
    exact ⟨[], congrArg (fun w => (φ w).val) huv, fun _ h => h⟩
  | cons s qs ih =>
    rcases hp with ⟨z, ⟨hc, ⟨hi, hsrc⟩, ⟨hj, hdst⟩⟩, hqs⟩
    obtain ⟨c₁, hc₁, idx, hsc, hrel⟩ := himp s.constraint hc
    obtain ⟨hz, hφz⟩ := hsc ⟨s.dstPos, hj⟩
    obtain ⟨hu, hφu⟩ := hsc ⟨s.srcPos, hi⟩
    have hzu : z = s.constraint.scope[s.dstPos] := hdst.symm
    subst hzu
    obtain ⟨p₁, hp₁, hsub⟩ := ih (u := ⟨s.constraint.scope[s.dstPos], hz⟩) hqs
    have hsrc' : c₁.scope[(idx ⟨s.srcPos, hi⟩).val] = (φ u).val :=
      hφu.symm.trans (congrArg (fun w => (φ w).val) (Fin.ext hsrc))
    refine ⟨⟨c₁, (idx ⟨s.srcPos, hi⟩).val, (idx ⟨s.dstPos, hj⟩).val⟩ :: p₁,
      ⟨(φ ⟨s.constraint.scope[s.dstPos], hz⟩).val,
        ⟨hc₁, ⟨(idx ⟨s.srcPos, hi⟩).isLt, hsrc'⟩,
          ⟨(idx ⟨s.dstPos, hj⟩).isLt, hφz.symm⟩⟩, hp₁⟩, ?_⟩
    rintro ⟨a, b⟩ ⟨w, ⟨_, _, t₁, ht₁, hta, htw⟩, hwb⟩
    exact ⟨w, ⟨hi, hj, t₁ ∘ idx, hrel t₁ ht₁, hta, htw⟩, hsub hwb⟩

/-- Project a constraint `c` along `φ : Fin n → Fin I.numVars` and filter its tuples against
`I.domains` and repeated projected scope variables. -/
def projectConstraintAlong (d : ℕ) (I : MultiSortedCSP) {n : ℕ}
    (φ : Fin n → Fin I.numVars) (c : MultiConstraint) : MultiConstraint :=
  filterConstraint d I.domains
    ⟨c.scope.map fun v => if hv : v < n then (φ ⟨v, hv⟩).val else 0, c.tuples⟩

/-- Scope, well-formedness, implication, and 1-consistency specification of
`projectConstraintAlong`. -/
theorem projectConstraintAlong_spec {d : ℕ} {I K' : MultiSortedCSP}
    {φ : Fin K'.numVars → Fin I.numVars} (hwfK' : K'.WellFormed d)
    (hccI : I.IsCycleConsistent d) (hcov : HasWeakCovering d K' I φ)
    {c : MultiConstraint} (hc : c ∈ K'.constraints) :
    let c' := projectConstraintAlong d I φ c
    c'.scope.length = c.scope.length ∧
    (∀ i : Fin c'.scope.length,
      c'.scope[i.val] =
        (φ ⟨c.scope[i.val]'(by simpa only [c', projectConstraintAlong, filterConstraint,
          List.length_map] using i.isLt),
          (hwfK'.2.2 c hc).1 _ (List.getElem_mem (by simpa only [c', projectConstraintAlong,
            filterConstraint, List.length_map] using i.isLt))⟩).val) ∧
    c'.WellFormed d I.numVars ∧
    (∀ t : Fin c'.scope.length → Fin d,
      t ∈ c'.relSet d →
        t ∘ Fin.cast (by simp only [c', projectConstraintAlong, filterConstraint,
          List.length_map]) ∈ c.relSet d) ∧
    (∃ c₀ ∈ I.constraints, ∃ idx : Fin c'.scope.length → Fin c₀.scope.length,
      (∀ i : Fin c'.scope.length, c₀.scope[(idx i).val] = c'.scope[i.val]) ∧
      ∀ t : Fin c₀.scope.length → Fin d, t ∈ c₀.relSet d → (t ∘ idx) ∈ c'.relSet d) ∧
    (∀ t ∈ c'.relSet d,
      (∀ i : Fin c'.scope.length, t i ∈ I.domSet d c'.scope[i.val]) ∧
      (∀ i j : Fin c'.scope.length, c'.scope[i.val] = c'.scope[j.val] → t i = t j)) ∧
    (∀ i : Fin c'.scope.length, ∀ a ∈ I.domSet d c'.scope[i.val],
      ∃ t ∈ c'.relSet d, t i = a) := by
  let cRaw : MultiConstraint :=
    ⟨c.scope.map fun v => if hv : v < K'.numVars then (φ ⟨v, hv⟩).val else 0, c.tuples⟩
  have hlen : cRaw.scope.length = c.scope.length := List.length_map _
  have hsc_get (i : Fin cRaw.scope.length) :
      cRaw.scope[i.val] =
        (φ ⟨c.scope[i.val]'(hlen ▸ i.isLt),
          (hwfK'.2.2 c hc).1 _ (List.getElem_mem (hlen ▸ i.isLt))⟩).val := by
    have hlt : c.scope[i.val]'(hlen ▸ i.isLt) < K'.numVars :=
      (hwfK'.2.2 c hc).1 _ (List.getElem_mem (hlen ▸ i.isLt))
    simp only [cRaw, List.getElem_map, dite_eq_left hlt]
  have hwfRaw : cRaw.WellFormed d I.numVars := by
    refine ⟨fun x hx => ?_, fun t ht => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      rw [hsc_get ⟨i, hi⟩]
      exact Fin.isLt _
    · exact ⟨(hwfK'.2.2 c hc).2 t ht |>.1.trans hlen.symm, (hwfK'.2.2 c hc).2 t ht |>.2⟩
  have hfilt := filterConstraint_spec I.domains hwfRaw
  obtain ⟨c₀, hc₀, idx₀, hsc₀, hrel₀⟩ := hcov.2 c hc
  let idx : Fin (filterConstraint d I.domains cRaw).scope.length → Fin c₀.scope.length :=
    fun i => idx₀ (i.cast hlen)
  have hidx_sc (i : Fin (filterConstraint d I.domains cRaw).scope.length) :
      c₀.scope[(idx i).val] = (filterConstraint d I.domains cRaw).scope[i.val] := by
    obtain ⟨hy, hφy⟩ := hsc₀ (i.cast hlen)
    exact hφy.symm.trans (hsc_get i).symm
  have hcast_rel : ∀ t : Fin cRaw.scope.length → Fin d,
      t ∈ cRaw.relSet d ↔ t ∘ Fin.cast hlen.symm ∈ c.relSet d :=
    fun t => mem_relSet_mk_iff hlen t
  have hidx_rel : ∀ t : Fin c₀.scope.length → Fin d,
      t ∈ c₀.relSet d → (t ∘ idx) ∈ (filterConstraint d I.domains cRaw).relSet d := by
    intro t ht
    refine (hfilt.2 (t ∘ idx)).mpr ⟨(hcast_rel _).mpr ?_, fun i => ?_, fun i j hij => ?_⟩
    · have heq : (t ∘ idx) ∘ Fin.cast hlen.symm = t ∘ idx₀ :=
        funext fun k => congrArg t (congrArg idx₀ (Fin.ext rfl))
      exact heq ▸ hrel₀ t ht
    · exact hidx_sc i ▸ (hccI.1.1 c₀ hc₀ t ht).1 (idx i)
    · exact (hccI.1.1 c₀ hc₀ t ht).2 (idx i) (idx j)
        ((hidx_sc i).trans (hij.trans (hidx_sc j).symm))
  refine ⟨hlen, hsc_get, hfilt.1,
    fun t ht => (hcast_rel t).mp ((hfilt.2 t).mp ht).1,
    ⟨c₀, hc₀, idx, hidx_sc, hidx_rel⟩,
    fun t ht => ((hfilt.2 t).mp ht).2,
    fun i a ha => ?_⟩
  obtain ⟨t, ht, hti⟩ := hccI.1.2 c₀ hc₀ (idx i) a (hidx_sc i ▸ ha)
  exact ⟨t ∘ idx, hidx_rel t ht, hti⟩

/-- Lift a projected constraint path from the `φ`-image instance back to an active-connected `K'`
by bridging equal-`φ` fibers with `IsCycleConsistent` diagonal loops. -/
theorem projectInstanceAlong_liftPath {d : ℕ} {I K' : MultiSortedCSP}
    {φ : Fin K'.numVars → Fin I.numVars}
    (hwfK' : K'.WellFormed d) (h1cK' : K'.Is1Consistent d)
    (hccI : I.IsCycleConsistent d) (hcov : HasWeakCovering d K' I φ)
    (hconnK' : ∀ c₁ ∈ K'.constraints, ∀ x ∈ c₁.scope, ∀ c₂ ∈ K'.constraints, ∀ y ∈ c₂.scope,
      ∃ p : List PathStep, K'.IsPath x y p)
    {p : List PathStep} {u v : Fin K'.numVars}
    (hu : ∃ c ∈ K'.constraints, u.val ∈ c.scope) (hv : ∃ c ∈ K'.constraints, v.val ∈ c.scope)
    (hp : (⟨I.numVars, I.domains,
      K'.constraints.map (projectConstraintAlong d I φ)⟩ : MultiSortedCSP).IsPath
        (φ u).val (φ v).val p)
    {b₁ b₂ : Fin d} (hb₁ : b₁ ∈ K'.domSet d u.val) (hrel : (b₁, b₂) ∈ pathRel d p) :
    ∃ q : List PathStep, K'.IsPath u.val v.val q ∧ (b₁, b₂) ∈ pathRel d q := by
  have hbridge : ∀ (x y : Fin K'.numVars),
      (∃ c ∈ K'.constraints, x.val ∈ c.scope) → (∃ c ∈ K'.constraints, y.val ∈ c.scope) →
      (φ x).val = (φ y).val → ∀ a ∈ K'.domSet d x.val,
        ∃ q : List PathStep, K'.IsPath x.val y.val q ∧ (a, a) ∈ pathRel d q := by
    intro x y ⟨cx, hcx, hxs⟩ ⟨cy, hcy, hys⟩ hφeq a ha
    obtain ⟨q, hq⟩ := hconnK' cx hcx x.val hxs cy hcy y.val hys
    obtain ⟨qI, hqI, hqsub⟩ := constraintsImpliedBy_pushPath hcov.2 (u := x) (v := y) hq
    refine ⟨q, hq, hqsub ?_⟩
    exact hccI.2 (φ x).val (φ x).isLt a (hcov.1 x ▸ ha) qI (hφeq ▸ hqI)
  induction p generalizing u b₁ with
  | nil =>
    have hφeq : (φ u).val = (φ v).val := hp
    have hbeq : b₁ = b₂ := hrel
    subst hbeq
    exact hbridge u v hu hv hφeq b₁ hb₁
  | cons s ps ih =>
    rcases hp with ⟨z, ⟨hs_mem, ⟨hi, hsrc⟩, ⟨hj, hdst⟩⟩, hps⟩
    obtain ⟨w, ⟨_, _, t, ht, htb₁, htw⟩, hwb₂⟩ := hrel
    obtain ⟨c', hc', hcEq⟩ := List.mem_map.mp hs_mem
    have hspec := projectConstraintAlong_spec hwfK' hccI hcov hc'
    have hlen : s.constraint.scope.length = c'.scope.length := hcEq ▸ hspec.1
    have hi' : s.srcPos < c'.scope.length := hlen ▸ hi
    have hj' : s.dstPos < c'.scope.length := hlen ▸ hj
    let u' : Fin K'.numVars := ⟨c'.scope[s.srcPos], (hwfK'.2.2 c' hc').1 _ (List.getElem_mem hi')⟩
    let v' : Fin K'.numVars := ⟨c'.scope[s.dstPos], (hwfK'.2.2 c' hc').1 _ (List.getElem_mem hj')⟩
    have hφu' : (φ u).val = (φ u').val := by
      have hget := hspec.2.1 ⟨s.srcPos, hcEq.symm ▸ hi⟩
      rw [← hsrc]
      simpa only [hcEq] using hget
    have hφv' : (φ v').val = z := by
      have hget := hspec.2.1 ⟨s.dstPos, hcEq.symm ▸ hj⟩
      rw [← hdst]
      simpa only [hcEq] using hget.symm
    obtain ⟨q₀, hq₀, hq₀_rel⟩ :=
      hbridge u u' hu ⟨c', hc', List.getElem_mem hi'⟩ hφu' b₁ hb₁
    have hstep_valid : K'.ValidStep ⟨c', s.srcPos, s.dstPos⟩ u'.val v'.val :=
      ⟨hc', ⟨hi', rfl⟩, ⟨hj', rfl⟩⟩
    have hstep_rel : (b₁, w) ∈ stepRel d ⟨c', s.srcPos, s.dstPos⟩ := by
      rcases s with ⟨sc, sp, dp⟩
      dsimp only at hcEq hlen hi hj hi' hj' ht htb₁ htw hstep_valid ⊢
      subst hcEq
      exact ⟨hi', hj', t ∘ Fin.cast hlen.symm, hspec.2.2.2.1 t ht, htb₁, htw⟩
    have hb₁' : b₁ ∈ K'.domSet d u'.val := mem_domSet_of_mem_pathRel h1cK' hq₀ hb₁ hq₀_rel
    have hw_dom : w ∈ K'.domSet d v'.val :=
      mem_domSet_of_mem_pathRel h1cK' (p := [⟨c', s.srcPos, s.dstPos⟩])
        ⟨v'.val, hstep_valid, rfl⟩ hb₁' ⟨w, hstep_rel, rfl⟩
    obtain ⟨q₁, hq₁, hq₁_rel⟩ :=
      ih ⟨c', hc', List.getElem_mem hj'⟩ (hφv'.symm ▸ hps) hw_dom hwb₂
    refine ⟨q₀ ++ (⟨c', s.srcPos, s.dstPos⟩ :: q₁),
      MultiSortedCSP.isPath_append_iff.mpr ⟨u'.val, hq₀, ⟨v'.val, hstep_valid, hq₁⟩⟩,
      mem_pathRel_append_iff.mpr ⟨b₁, hq₀_rel, ⟨w, hstep_rel, hq₁_rel⟩⟩⟩

/-- Every satisfiable well-formed multi-sorted CSP instance is locally nonempty. -/
theorem isLocallyNonempty_of_solutionSet_nonempty {d : ℕ} {I : MultiSortedCSP}
    (hwf : I.WellFormed d) (hsol : (I.solutionSet d).Nonempty) :
    I.isLocallyNonempty = true :=
  let ⟨σ, hdom, hcs⟩ := hsol
  (I.isLocallyNonempty_iff hwf).mpr
    ⟨fun x => ⟨σ x, hdom x⟩, fun c hc => ⟨_, (hcs c hc).2⟩⟩

/-! ### Internal helpers: simultaneous domain restriction -/

/-- Well-formedness and domain-set specification of `restrictAllDoms`. -/
public theorem restrictAllDoms_spec {d : ℕ} {I : MultiSortedCSP} (hwf : I.WellFormed d)
    (D : Fin I.numVars → Set (Fin d)) :
    let R := restrictAllDoms d I D
    R.WellFormed d ∧
    ∀ y : Fin I.numVars, R.domSet d y.val = I.domSet d y.val ∩ D y := by
  refine ⟨⟨by simp only [restrictAllDoms, List.length_map, List.length_zipIdx, hwf.1],
      fun dom hdomMem v hv => ?_, fun c' hc' => ?_⟩, fun y => ?_⟩
  · obtain ⟨⟨dom', _⟩, hdy, rfl⟩ := List.mem_map.mp hdomMem
    refine hwf.2.1 dom'
      (List.zipIdx_map_fst 0 I.domains ▸ List.mem_map_of_mem (f := Prod.fst) hdy) v ?_
    dsimp only at hv
    split_ifs at hv
    · exact List.mem_of_mem_filter hv
    · exact hv
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    exact (filterConstraint_spec _ (hwf.2.2 c hc)).1
  · have hy : y.val < I.domains.length := hwf.1.symm ▸ y.isLt
    ext a
    simp only [restrictAllDoms, MultiSortedCSP.domSet, Set.mem_ofPred_eq, Set.mem_inter_iff,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx,
      List.getElem?_eq_getElem hy, Option.map_some, Option.getD_some, zero_add,
      y.isLt, ↓reduceDIte, List.mem_filter, decide_eq_true_eq, a.isLt, exists_true_left, Fin.eta]

/-- Transfers `IsCycleConsistent` and `isLocallyNonempty = true` from a cycle-consistent
instance `J_B` covering `J`'s constraints to `restrictAllDoms d J (fun y => J_B.domSet d y.val)`. -/
theorem restrictAllDoms_consistent_of_cov {d : ℕ} {J J_B : MultiSortedCSP}
    (hwf : J.WellFormed d) (hcc : J.IsCycleConsistent d) (hccB : J_B.IsCycleConsistent d)
    (hnumB : J_B.numVars = J.numVars)
    (hsubB : ∀ y : Fin J.numVars, J_B.domSet d y.val ⊆ J.domSet d y.val)
    (hJB_ne : ∀ y : Fin J.numVars, (J_B.domSet d y.val).Nonempty)
    (hJB_cne : ∀ c' ∈ J_B.constraints, (c'.relSet d).Nonempty)
    (hJB_cov : ∀ c₀ ∈ J.constraints, ∃ c' ∈ J_B.constraints, ∃ hsc : c'.scope = c₀.scope,
      (∀ u, u ∈ c'.relSet d → u ∘ Fin.cast (congrArg List.length hsc.symm) ∈ c₀.relSet d) ∧
      (∀ u, u ∘ Fin.cast (congrArg List.length hsc.symm) ∈ c₀.relSet d →
        (∀ i, u i ∈ J_B.domSet d c'.scope[i.val]) → u ∈ c'.relSet d)) :
    let K := restrictAllDoms d J (fun y => J_B.domSet d y.val)
    K.IsCycleConsistent d ∧ K.isLocallyNonempty = true := by
  let K := restrictAllDoms d J fun y => J_B.domSet d y.val
  obtain ⟨hwfK, hdomK⟩ := restrictAllDoms_spec hwf fun y => J_B.domSet d y.val
  have hdomK_eq (y : Fin J.numVars) : K.domSet d y.val = J_B.domSet d y.val := by
    rw [hdomK y, Set.inter_eq_right.mpr (hsubB y)]
  have hcov : K.IsCovering d J_B (Fin.cast hnumB.symm) := by
    refine ⟨hdomK_eq, fun c hc => ?_⟩
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    obtain ⟨c', hc', hsc, hup, hdn⟩ := hJB_cov c₀ hc₀
    cases c₀ with | mk sc₀ ts₀ =>
    cases c' with | mk sc' ts' =>
    dsimp only at hsc
    subst hsc
    refine ⟨⟨sc', ts'⟩, hc', rfl,
      fun i => ⟨(hwf.2.2 _ hc₀).1 _ (List.getElem_mem i.isLt), rfl⟩,
      fun u => ⟨fun hu => ?_, fun hu' => ?_⟩⟩
    · obtain ⟨hu0, hdu, _⟩ := ((filterConstraint_spec K.domains (hwf.2.2 _ hc₀)).2 u).mp hu
      exact hdn u hu0 fun i =>
        (hdomK_eq ⟨_, (hwf.2.2 _ hc₀).1 _ (List.getElem_mem i.isLt)⟩).subset (hdu i)
    · have hu0 := hup u hu'
      exact ((filterConstraint_spec K.domains (hwf.2.2 _ hc₀)).2 u).mpr
        ⟨hu0, fun i => (hdomK_eq ⟨_, (hwf.2.2 _ hc₀).1 _ (List.getElem_mem i.isLt)⟩).symm.subset
          ((hccB.1.1 _ hc' u hu').1 i), (hcc.1.1 _ hc₀ u hu0).2⟩
  refine ⟨(MultiSortedCSP.isCovering_spec.{0} hcov).2.2.2.1 hccB,
    (K.isLocallyNonempty_iff hwfK).mpr ⟨fun y => hdomK_eq y ▸ hJB_ne y, fun c hc => ?_⟩⟩
  obtain ⟨c', hc', hlen, _, hrel⟩ := hcov.2 c hc
  obtain ⟨t', ht'⟩ := hJB_cne c' hc'
  exact ⟨fun i => t' (i.cast hlen.symm), (hrel _).mpr ht'⟩

/-! ### Internal helpers: covering composition, special-WNU transport, and multi-anchor induction -/

/-- The identity map is a covering morphism on any well-formed `MultiSortedCSP`. -/
theorem isCovering_id {d : ℕ} {I : MultiSortedCSP} (hwf : I.WellFormed d) :
    I.IsCovering d I id :=
  ⟨fun _ => rfl, fun c hc =>
    ⟨c, hc, rfl, fun i => ⟨(hwf.2.2 c hc).1 _ (List.getElem_mem i.isLt), rfl⟩, fun _ => Iff.rfl⟩⟩

/-- Composition of `MultiSortedCSP.IsCovering` morphisms. -/
theorem isCovering_comp {d : ℕ} {K J I : MultiSortedCSP}
    {φ : Fin J.numVars → Fin I.numVars} {ψ : Fin K.numVars → Fin J.numVars}
    (hJI : J.IsCovering d I φ) (hKJ : K.IsCovering d J ψ) :
    K.IsCovering d I (φ ∘ ψ) :=
  ⟨fun z => (hKJ.1 z).trans (hJI.1 (ψ z)), fun c hc => by
    obtain ⟨c₁, hc₁, hlen₁, hmap₁, hrel₁⟩ := hKJ.2 c hc
    obtain ⟨c₂, hc₂, hlen₂, hmap₂, hrel₂⟩ := hJI.2 c₁ hc₁
    refine ⟨c₂, hc₂, hlen₂.trans hlen₁, fun i => ?_, fun t => (hrel₁ t).trans (hrel₂ _)⟩
    obtain ⟨hx, hψx⟩ := hmap₁ i
    obtain ⟨hy, hφy⟩ := hmap₂ (i.cast hlen₁.symm)
    refine ⟨hx, ?_⟩
    exact (congrArg (fun v => (φ v).val) (Fin.ext hψx)).trans hφy⟩

/-- Special-WNU identity on `domWNUAlg` pulls back along any covering morphism preserving `w`. -/
theorem isSpecialWNUTerm_domWNUAlg_of_isCovering {d m : ℕ} [NeZero m] {J J' : MultiSortedCSP}
    {φ : Fin J'.numVars → Fin J.numVars} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    {hpoly : J.HasPolymorphism d w} {hpoly' : J'.HasPolymorphism d w}
    (hcov : J'.IsCovering d J φ)
    (hspec : ∀ x : Fin J.numVars,
      (J.domWNUAlg d w hw_idem hpoly x).IsSpecialWNUTerm (IdemAlg.wnuTerm m))
    (z : Fin J'.numVars) :
    (J'.domWNUAlg d w hw_idem hpoly' z).IsSpecialWNUTerm (IdemAlg.wnuTerm m) := by
  have hdomEq := hcov.1 z
  have hsp := hspec (φ z)
  have heval (a b : J'.domSet d z.val) (i : Fin m) :
      ((J'.domWNUAlg d w hw_idem hpoly' z).eval (IdemAlg.wnuTerm m)
        (Function.update (fun _ => a) i b)).val =
      ((J.domWNUAlg d w hw_idem hpoly (φ z)).eval (IdemAlg.wnuTerm m)
        (Function.update (fun _ => ⟨a.val, hdomEq ▸ a.property⟩) i
          ⟨b.val, hdomEq ▸ b.property⟩)).val := by
    simp only [IdemAlg.eval_wnuTerm, MultiSortedCSP.domWNUAlg, IdemAlg.wnuAlg_op]
    exact congrArg w (funext fun j => by
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]
      · simp only [Function.update_of_ne hj])
  refine ⟨⟨hsp.1.1, fun a b i j => Subtype.ext ?_⟩, fun a b i => Subtype.ext ?_⟩
  · rw [heval, heval]
    exact congrArg Subtype.val (hsp.1.2 ⟨a.val, hdomEq ▸ a.property⟩
      ⟨b.val, hdomEq ▸ b.property⟩ i j)
  · have hmid : (⟨((J'.domWNUAlg d w hw_idem hpoly' z).eval (IdemAlg.wnuTerm m)
          (Function.update (fun _ => a) i b)).val,
        hdomEq ▸ ((J'.domWNUAlg d w hw_idem hpoly' z).eval (IdemAlg.wnuTerm m)
          (Function.update (fun _ => a) i b)).property⟩ : J.domSet d (φ z).val) =
        (J.domWNUAlg d w hw_idem hpoly (φ z)).eval (IdemAlg.wnuTerm m)
          (Function.update (fun _ => ⟨a.val, hdomEq ▸ a.property⟩) i
            ⟨b.val, hdomEq ▸ b.property⟩) := Subtype.ext (heval a b i)
    exact (heval a _ i).trans <|
      (congrArg (fun u => ((J.domWNUAlg d w hw_idem hpoly (φ z)).eval (IdemAlg.wnuTerm m)
        (Function.update (fun _ => ⟨a.val, hdomEq ▸ a.property⟩) i u)).val) hmid).trans <|
      (congrArg Subtype.val (hsp.2 ⟨a.val, hdomEq ▸ a.property⟩
        ⟨b.val, hdomEq ▸ b.property⟩ i)).trans (heval a b i).symm

/-- Iterative core for `exists_multiSync_pathCovering_of_linked`: attaches `r` synchronized
path-tail coverings at linked anchors `xs : Fin r → Fin J.numVars`, maintaining both `φ` and the
forward embedding `J.IsCovering d J' incl` so earlier paths and linkedness transport cleanly. -/
theorem exists_multiSync_pathCovering_core {d r : ℕ} {J : MultiSortedCSP}
    (hwf : J.WellFormed d) (hcc : J.IsCycleConsistent d)
    (xs : Fin r → Fin J.numVars)
    (hlink : ∀ i : Fin r, ∀ a₁ ∈ J.domSet d (xs i).val, ∀ a₂ ∈ J.domSet d (xs i).val,
      (a₁, a₂) ∈ J.linkedRel d (xs i).val)
    (B : Fin r → Set (Fin d))
    (hBne : ∀ i : Fin r, (B i).Nonempty)
    (hBsub : ∀ i : Fin r, B i ⊆ J.domSet d (xs i).val) :
    ∃ (J' : MultiSortedCSP) (φ : Fin J'.numVars → Fin J.numVars)
      (incl : Fin J.numVars → Fin J'.numVars)
      (roots : Fin r → Fin J'.numVars)
      (qs : Fin r → List PathStep),
      J'.WellFormed d ∧
      J'.IsCovering d J φ ∧
      J.IsCovering d J' incl ∧
      (∀ x : Fin J.numVars, φ (incl x) = x) ∧
      (∀ i : Fin r, φ (roots i) = xs i) ∧
      (∀ i : Fin r, J'.IsPath (roots i).val (incl (xs i)).val (qs i)) ∧
      (∀ i : Fin r, ∀ b ∈ J.domSet d (xs i).val, ∃ a ∈ B i, (a, b) ∈ pathRel d (qs i)) ∧
      (∀ σ ∈ J'.solutionSet d, (σ ∘ incl) ∈ J.solutionSet d) ∧
      (∀ σ ∈ J.solutionSet d, ∃ σ' ∈ J'.solutionSet d,
        σ' ∘ incl = σ ∧ ∀ i : Fin r, σ' (roots i) ∈ B i) := by
  induction r with
  | zero =>
    exact ⟨J, id, id, Fin.elim0, Fin.elim0, hwf, isCovering_id hwf, isCovering_id hwf,
      fun _ => rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun _ h => h, fun σ hσ => ⟨σ, hσ, rfl, fun i => Fin.elim0 i⟩⟩
  | succ k ih =>
    obtain ⟨J₀, φ₀, incl₀, roots₀, qs₀, hwf₀, hcov₀, hincl₀, hφi₀, hφr₀, hqs₀, hcovB₀,
      hpull₀, hlift₀⟩ := ih (xs ∘ Fin.castSucc) (fun i => hlink i.castSucc)
        (B ∘ Fin.castSucc) (fun i => hBne i.castSucc) (fun i => hBsub i.castSucc)
    have hcc₀ : J₀.IsCycleConsistent d := (MultiSortedCSP.isCovering_spec.{0} hcov₀).2.2.2.1 hcc
    let xL := xs (Fin.last k)
    let yL := incl₀ xL
    have hdomL : J₀.domSet d yL.val = J.domSet d xL.val := (hincl₀.1 xL).symm
    have hlinkL : ∀ a₁ ∈ J₀.domSet d yL.val, ∀ a₂ ∈ J₀.domSet d yL.val,
        (a₁, a₂) ∈ J₀.linkedRel d yL.val := fun a₁ ha₁ a₂ ha₂ =>
      (MultiSortedCSP.isCovering_spec.{0} hincl₀).2.2.2.2.2 xL
        (hlink (Fin.last k) a₁ (hdomL ▸ ha₁) a₂ (hdomL ▸ ha₂))
    obtain ⟨q, hq, hneq, hcovBL, _, _⟩ :=
      J₀.exists_sync_pathCovering_of_linked.{0} hwf₀ hcc₀ yL hlinkL
        (hBne (Fin.last k)) (hdomL.symm ▸ hBsub (Fin.last k))
    obtain ⟨J₁, φ₁, incl₁, rootL, qL', _, _, hwf₁, hcov₁, hincl₁, hφi₁, hφr₁, _, _, _, _,
      hpathL', hrelL', hpull₁, hlift₁⟩ := MultiSortedCSP.exists_pathTailCovering hwf₀
        (fun c hc t ht => (hcc₀.1.1 c hc t ht).1) yL q hq hneq hcovBL
    have hlift_q : ∀ i : Fin k, ∃ q' : List PathStep,
        J₁.IsPath (incl₁ (roots₀ i)).val (incl₁ (incl₀ (xs i.castSucc))).val q' ∧
        pathRel d q' = pathRel d (qs₀ i) := fun i =>
      (MultiSortedCSP.isCovering_spec.{0} hincl₁).2.1 (hqs₀ i)
    choose qs₁ hqs₁ hrel₁ using hlift_q
    refine ⟨J₁, φ₀ ∘ φ₁, incl₁ ∘ incl₀, Fin.snoc (incl₁ ∘ roots₀) rootL,
      Fin.snoc qs₁ qL', hwf₁, isCovering_comp hcov₀ hcov₁, isCovering_comp hincl₁ hincl₀,
      fun x => by simp only [Function.comp_apply, hφi₁, hφi₀],
      fun i => Fin.lastCases
        (by simp only [Fin.snoc_last, Function.comp_apply, hφr₁, yL, hφi₀, xL])
        (fun j => by simp only [Fin.snoc_castSucc, Function.comp_apply, hφi₁, hφr₀]) i,
      fun i => Fin.lastCases
        (by simpa only [Fin.snoc_last, Function.comp_apply, yL, xL] using hpathL')
        (fun j => by simpa only [Fin.snoc_castSucc, Function.comp_apply] using hqs₁ j) i,
      fun i => Fin.lastCases
        (fun b hb => by simpa only [Fin.snoc_last, hrelL'] using hcovBL b (hdomL.symm ▸ hb))
        (fun j b hb => by simp only [Fin.snoc_castSucc, hrel₁ j]; exact hcovB₀ j b hb) i,
      fun σ hσ => hpull₀ (σ ∘ incl₁) (hpull₁ σ hσ),
      fun σ hσ => ?_⟩
    obtain ⟨σ₀, hσ₀, hσ₀_eq, hσ₀_B⟩ := hlift₀ σ hσ
    obtain ⟨σ₁, hσ₁, hσ₁_eq, hσ₁_B⟩ := hlift₁ σ₀ hσ₀
    refine ⟨σ₁, hσ₁, funext fun x => (congrFun hσ₁_eq (incl₀ x)).trans (congrFun hσ₀_eq x),
      fun i => Fin.lastCases (by simpa only [Fin.snoc_last] using hσ₁_B)
        (fun j => by
          rw [Fin.snoc_castSucc, Function.comp_apply,
            show σ₁ (incl₁ (roots₀ j)) = σ₀ (roots₀ j) from congrFun hσ₁_eq (roots₀ j)]
          exact hσ₀_B j) i⟩

/-! ### Public headline theorems -/

public section

/-- **Semantic irreducibility pulls back along weak coverings:** if `I` is well-formed,
cycle-consistent, semantically irreducible, and has nonempty variable domains, then any `J`
admitting a weak covering `HasWeakCovering d J I φ` is also semantically irreducible. -/
theorem MultiSortedCSP.IsIrreducible.of_hasWeakCovering {d : ℕ} {I J : MultiSortedCSP}
    {φ : Fin J.numVars → Fin I.numVars}
    (hwfI : I.WellFormed d) (hdomI : ∀ y : Fin I.numVars, (I.domSet d y.val).Nonempty)
    (hccI : I.IsCycleConsistent d) (hirrI : I.IsIrreducible d)
    (hcov : HasWeakCovering d J I φ) :
    J.IsIrreducible d := by
  intro K' hwfK' hweak h1cK' hlocK' hconnK' hunlK' x a ha
  let φ' : Fin K'.numVars → Fin I.numVars := φ ∘ Fin.cast hweak.1
  have hcov' := hasWeakCovering_comp hcov (hasWeakCovering_of_isWeakeningOf hwfK' hweak)
  let K : MultiSortedCSP :=
    ⟨I.numVars, I.domains, K'.constraints.map (projectConstraintAlong d I φ')⟩
  have hsp {c} (hc : c ∈ K'.constraints) := projectConstraintAlong_spec hwfK' hccI hcov' hc
  have hwfK : K.WellFormed d :=
    ⟨hwfI.1, hwfI.2.1, List.forall_mem_map.mpr fun _ hc => (hsp hc).2.2.1⟩
  have hweakK : K.IsWeakeningOf d I :=
    ⟨rfl, rfl, List.forall_mem_map.mpr fun _ hc => (hsp hc).2.2.2.2.1⟩
  have h1cK : K.Is1Consistent d :=
    ⟨List.forall_mem_map.mpr fun _ hc => (hsp hc).2.2.2.2.2.1,
     List.forall_mem_map.mpr fun _ hc => (hsp hc).2.2.2.2.2.2⟩
  have hlocK : K.isLocallyNonempty = true :=
    (K.isLocallyNonempty_iff hwfK).mpr ⟨hdomI, fun c' hc' => by
      rcases List.mem_map.mp hc' with ⟨⟨_ | _, ts⟩, hc, rfl⟩
      · obtain ⟨t, ht⟩ := ((K'.isLocallyNonempty_iff hwfK').mp hlocK').2 ⟨[], ts⟩ hc
        refine ⟨t, List.mem_filter.mpr ⟨ht, ?_⟩⟩
        simp only [List.map_nil, List.length_nil, List.range_zero, List.all_nil, Bool.and_self]
      · have h0 := Nat.lt_of_lt_of_eq (Nat.zero_lt_succ _) (hsp hc).1.symm
        obtain ⟨b, hb⟩ := hdomI ⟨_, (hwfK.2.2 _ hc').1 _ (List.getElem_mem h0)⟩
        exact (h1cK.2 _ hc' ⟨0, h0⟩ b hb).imp fun _ h => h.1⟩
  have himpK : ConstraintsImpliedBy d K' K φ' := fun c hc =>
    ⟨_, List.mem_map_of_mem hc, Fin.cast (hsp hc).1.symm, fun i =>
      ⟨(hwfK'.2.2 c hc).1 _ (List.getElem_mem i.isLt),
        ((hsp hc).2.1 (i.cast (hsp hc).1.symm)).symm⟩, (hsp hc).2.2.2.1⟩
  have hlift {c' u} (hc' : c' ∈ K.constraints) (hu : u ∈ c'.scope) :
      ∃ u' : Fin K'.numVars, (∃ c ∈ K'.constraints, u'.val ∈ c.scope) ∧ (φ' u').val = u := by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    have hi' := (hsp hc).1 ▸ hi
    exact ⟨⟨c.scope[i], (hwfK'.2.2 c hc).1 _ (List.getElem_mem hi')⟩,
      ⟨c, hc, List.getElem_mem hi'⟩, ((hsp hc).2.1 ⟨i, hi⟩).symm⟩
  have hconnK : ∀ c₁ ∈ K.constraints, ∀ u ∈ c₁.scope, ∀ c₂ ∈ K.constraints, ∀ v ∈ c₂.scope,
      ∃ q : List PathStep, K.IsPath u v q := fun _ hc₁ _ hu _ hc₂ _ hv =>
    let ⟨_, ⟨_, hc₁', hu'⟩, heq₁⟩ := hlift hc₁ hu
    let ⟨_, ⟨_, hc₂', hv'⟩, heq₂⟩ := hlift hc₂ hv
    let ⟨_, hp⟩ := hconnK' _ hc₁' _ hu' _ hc₂' _ hv'
    heq₁ ▸ heq₂ ▸ (constraintsImpliedBy_pushPath himpK hp).imp fun _ h => h.1
  have hunlK : ∃ c ∈ K.constraints, ∃ u ∈ c.scope,
      ∃ a₁ ∈ K.domSet d u, ∃ a₂ ∈ K.domSet d u, (a₁, a₂) ∉ K.linkedRel d u := by
    obtain ⟨c₀, hc₀, _, hx₀, a₁, ha₁, a₂, ha₂, hnl⟩ := hunlK'
    obtain ⟨i₀, hi₀, rfl⟩ := List.mem_iff_getElem.mp hx₀
    let x₀' : Fin K'.numVars := ⟨c₀.scope[i₀], (hwfK'.2.2 c₀ hc₀).1 _ (List.getElem_mem hi₀)⟩
    have hi₀' : i₀ < (projectConstraintAlong d I φ' c₀).scope.length := (hsp hc₀).1.symm ▸ hi₀
    refine ⟨_, List.mem_map_of_mem hc₀, (φ' x₀').val,
      (hsp hc₀).2.1 ⟨i₀, hi₀'⟩ ▸ List.getElem_mem hi₀',
      a₁, hcov'.1 x₀' ▸ ha₁, a₂, hcov'.1 x₀' ▸ ha₂, fun ⟨_, _, p, hp, hrel⟩ =>
        let ⟨q, hq, hqrel⟩ := projectInstanceAlong_liftPath hwfK' h1cK' hccI hcov' hconnK'
          ⟨c₀, hc₀, List.getElem_mem hi₀⟩ ⟨c₀, hc₀, List.getElem_mem hi₀⟩ hp ha₁ hrel
        hnl ⟨ha₁, ha₂, q, hq, hqrel⟩⟩
  obtain ⟨σ, hσ, hσx⟩ := hirrI K hwfK hweakK h1cK hlocK hconnK hunlK (φ' x) a (hcov'.1 x ▸ ha)
  refine ⟨σ ∘ φ', ⟨fun y => (hcov'.1 y).symm ▸ hσ.1 (φ' y), fun c hc => ?_⟩, hσx⟩
  obtain ⟨c₁, hc₁, idx, hidx, hrel⟩ := himpK c hc
  exact ⟨fun i => (hidx i).1, by
    convert hrel _ (hσ.2 c₁ hc₁).2 using 1
    exact funext fun i => congrArg σ (Fin.ext (hidx i).2)⟩

/-- Reduction to a well-formed, cycle-consistent, semantically irreducible, active-connected,
linked crucial critical weakening `J = ⟨I.numVars, I.domains, cs⟩` whenever a satisfiable
instance `I` has no solution with `σ x₀ ∈ B`. -/
theorem exists_linked_crucial_of_disjoint_subdomain {d m : ℕ} [NeZero m]
    {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hcc : I.IsCycleConsistent d) (hirr : I.IsIrreducible d)
    (hpoly : I.HasPolymorphism d w)
    (hsol : (I.solutionSet d).Nonempty)
    (x₀ : Fin I.numVars) {B : Set (Fin d)} (hBne : B.Nonempty) (hBsub : B ⊆ I.domSet d x₀.val)
    (hdisj : I.solutionSet d ∩ {σ | σ x₀ ∈ B} = ∅) :
    ∃ cs : List MultiConstraint,
      let J : MultiSortedCSP := ⟨I.numVars, I.domains, cs⟩
      ∃ (hwfJ : J.WellFormed d) (hpolyJ : J.HasPolymorphism d w),
        J.IsWeakeningOf d I ∧
        J.IsCycleConsistent d ∧
        J.IsIrreducible d ∧
        J.isLocallyNonempty = true ∧
        (J.solutionSet d).Nonempty ∧
        cs ≠ [] ∧
        J.IsCrucialFor d w hw_idem hwfJ hpolyJ {σ | σ x₀ ∈ B} ∧
        (∀ c₁ ∈ J.constraints, ∀ x ∈ c₁.scope, ∀ c₂ ∈ J.constraints, ∀ y ∈ c₂.scope,
          ∃ p : List PathStep, J.IsPath x y p) ∧
        (∀ c ∈ J.constraints, ∀ x ∈ c.scope,
          ∀ a₁ ∈ J.domSet d x, ∀ a₂ ∈ J.domSet d x, (a₁, a₂) ∈ J.linkedRel d x) ∧
        (∀ a₁ ∈ J.domSet d x₀.val, ∀ a₂ ∈ J.domSet d x₀.val,
          (a₁, a₂) ∈ J.linkedRel d x₀.val) := by
  have hloc := isLocallyNonempty_of_solutionSet_nonempty hwf hsol
  obtain ⟨cs, hwfJ, hpolyJ, hweak, h1cJ, hccJ_fn, hlocJ_fn, hcruc⟩ :=
    I.exists_crucial_weakening w hw_idem hwf hcc.1 hpoly {σ | σ x₀ ∈ B} hdisj
  let J : MultiSortedCSP := ⟨I.numVars, I.domains, cs⟩
  have hlocJ := (hlocJ_fn hloc).1
  have hirrJ : J.IsIrreducible d :=
    MultiSortedCSP.IsIrreducible.of_hasWeakCovering hwf ((I.isLocallyNonempty_iff hwf).mp hloc).1
      hcc hirr (hasWeakCovering_of_isWeakeningOf hwfJ hweak)
  obtain ⟨hne, hconn, hlinkA, hlink0_fn⟩ :=
    MultiSortedCSP.crucial_connected_and_linked_of_isIrreducible hw_idem hirr hwfJ hweak h1cJ
      hlocJ hpolyJ hcruc (Or.inl ⟨x₀, B, hBne, hBsub, rfl, hsol⟩)
  exact ⟨cs, hwfJ, hpolyJ, hweak, hccJ_fn hcc, hirrJ, hlocJ,
    let ⟨σ, hσ⟩ := hsol; ⟨σ ∘ Fin.cast hweak.1, (MultiSortedCSP.isWeakeningOf_spec hweak).2.1 σ hσ⟩,
    hne, hcruc, hconn, hlinkA, (hlink0_fn x₀ B rfl hsol).2⟩

/-- Restricting a cycle-consistent, locally nonempty `w`-invariant instance `J` at variable `x₀`
to a nonempty binary absorbing subdomain `B` and taking cycle-consistency closure stays locally
nonempty, yielding an `IsConsistentStrategy` `D` with `D x₀ ⊆ B` and every `D x` `t`-absorbing in
`J.domSet d x`. -/
theorem restrictVarDom_binAbs_consistentStrategy {d m : ℕ} [NeZero m] {J : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : J.WellFormed d) (hloc : J.isLocallyNonempty = true)
    (hcc : J.IsCycleConsistent d) (hpoly : J.HasPolymorphism d w)
    (x₀ : Fin J.numVars) {B : Set (J.domSet d x₀.val)} (hBne : B.Nonempty)
    (t : (IdemAlg.wnuSig m).toLanguage.Term (Fin 2))
    (hB : (J.domWNUAlg d w hw_idem hpoly x₀).IsAbsorbingInBy t B Set.univ) :
    ∃ D : Fin J.numVars → Set (Fin d),
      IsConsistentStrategy J w hw_idem hpoly D ∧
      D x₀ ⊆ Subtype.val '' B ∧
      ∀ y : Fin J.numVars,
        (J.domWNUAlg d w hw_idem hpoly y).IsAbsorbingInBy t
          {a : J.domSet d y.val | a.val ∈ D y} Set.univ := by
  obtain ⟨J_B, hccB, hnumB, hsubB, hx₀B, htB, hJB_ne, hJB_cov, hJB_cne⟩ :=
    restrictVarDom_binAbs_closure_spec hw_idem hwf hloc hcc hpoly x₀ hBne t hB
  obtain ⟨hccK, hlocK⟩ :=
    restrictAllDoms_consistent_of_cov hwf hcc hccB hnumB hsubB hJB_ne hJB_cne hJB_cov
  exact ⟨fun y => J_B.domSet d y.val,
    ⟨fun y => ⟨hJB_ne y, hsubB y, (htB y).1⟩, hccK, hlocK⟩, hx₀B, htB⟩

/-- Every finite family of valid constraint paths starting at `x₀` in a well-formed, locally
nonempty, 1-consistent instance `J` lifts to a well-formed, locally nonempty, cycle-consistent
covering `(T, φ)` with acyclic incidence graph and identical per-path `pathRel`. -/
theorem exists_acyclic_covering_of_paths {d r : ℕ} {J : MultiSortedCSP}
    (hwf : J.WellFormed d) (hloc : J.isLocallyNonempty = true)
    (h1c : J.Is1Consistent d)
    (x₀ : Fin J.numVars) (ys : Fin r → Fin J.numVars)
    (ps : Fin r → List PathStep)
    (hps : ∀ i : Fin r, J.IsPath x₀.val (ys i).val (ps i)) :
    ∃ (T : MultiSortedCSP) (φ : Fin T.numVars → Fin J.numVars)
      (u₀ : Fin T.numVars) (vs : Fin r → Fin T.numVars)
      (ps' : Fin r → List PathStep),
      T.WellFormed d ∧
      T.isLocallyNonempty = true ∧
      T.incidenceGraph.IsAcyclic ∧
      T.IsCovering d J φ ∧
      T.IsCycleConsistent d ∧
      φ u₀ = x₀ ∧
      (∀ i : Fin r, φ (vs i) = ys i) ∧
      (∀ i : Fin r, T.IsPath u₀.val (vs i).val (ps' i)) ∧
      (∀ i : Fin r, pathRel d (ps' i) = pathRel d (ps i)) := by
  obtain ⟨T, φ, u₀, vs, ps', hwfT, hlocT, hacyc, hcov, hu₀, hvs, hpaths, hrels⟩ :=
    exists_acyclic_covering_of_paths_core hwf hloc x₀ ys ps hps
  have h1cT : T.Is1Consistent d := (MultiSortedCSP.isCovering_spec.{0} hcov).2.2.1 h1c
  have hccT : T.IsCycleConsistent d :=
    (MultiSortedCSP.acyclic_is1Consistent_spec d T hwfT h1cT hlocT hacyc).2.2
  exact ⟨T, φ, u₀, vs, ps', hwfT, hlocT, hacyc, hcov, hccT, hu₀, hvs, hpaths, hrels⟩

/-- Iteratively attaching path-tail coverings at injective linked variables `xs` yields a
well-formed, cycle-consistent, semantically irreducible covering `(J', φ)` preserving the
special-WNU polymorphism `w`, with injective anchor roots, synchronizing paths covering each
`J.domSet d (xs i).val` from `B i`, solution pullback along `incl`, and simultaneous solution
lifting into `∀ i, σ' (roots i) ∈ B i`. -/
theorem exists_multiSync_pathCovering_of_linked
    {d m r : ℕ} [NeZero m] {J : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : J.WellFormed d)
    (hcc : J.IsCycleConsistent d) (hirr : J.IsIrreducible d)
    (hpoly : J.HasPolymorphism d w)
    (hspec : ∀ x : Fin J.numVars,
      (J.domWNUAlg d w hw_idem hpoly x).IsSpecialWNUTerm (IdemAlg.wnuTerm m))
    (xs : Fin r → Fin J.numVars) (hxs : Function.Injective xs)
    (hlink : ∀ i : Fin r, ∀ a₁ ∈ J.domSet d (xs i).val, ∀ a₂ ∈ J.domSet d (xs i).val,
      (a₁, a₂) ∈ J.linkedRel d (xs i).val)
    (B : Fin r → Set (Fin d))
    (hBne : ∀ i : Fin r, (B i).Nonempty)
    (hBsub : ∀ i : Fin r, B i ⊆ J.domSet d (xs i).val) :
    ∃ (J' : MultiSortedCSP) (φ : Fin J'.numVars → Fin J.numVars)
      (incl : Fin J.numVars → Fin J'.numVars)
      (roots : Fin r → Fin J'.numVars)
      (qs : Fin r → List PathStep),
      J'.WellFormed d ∧
      J'.IsCovering d J φ ∧
      J'.IsCycleConsistent d ∧
      J'.IsIrreducible d ∧
      ∃ (hpoly' : J'.HasPolymorphism d w),
        (∀ z : Fin J'.numVars,
          (J'.domWNUAlg d w hw_idem hpoly' z).IsSpecialWNUTerm (IdemAlg.wnuTerm m)) ∧
        (∀ x : Fin J.numVars, φ (incl x) = x) ∧
        (∀ i : Fin r, φ (roots i) = xs i) ∧
        Function.Injective roots ∧
        (∀ i : Fin r, J'.IsPath (roots i).val (incl (xs i)).val (qs i)) ∧
        (∀ i : Fin r, ∀ b ∈ J.domSet d (xs i).val, ∃ a ∈ B i, (a, b) ∈ pathRel d (qs i)) ∧
        (∀ σ ∈ J'.solutionSet d, (σ ∘ incl) ∈ J.solutionSet d) ∧
        (∀ σ ∈ J.solutionSet d, ∃ σ' ∈ J'.solutionSet d,
          σ' ∘ incl = σ ∧ ∀ i : Fin r, σ' (roots i) ∈ B i) := by
  obtain ⟨J', φ, incl, roots, qs, hwf', hcov, hincl, hφi, hφr, hqs, hcovB, hpull, hlift⟩ :=
    exists_multiSync_pathCovering_core hwf hcc xs hlink B hBne hBsub
  have hcc' : J'.IsCycleConsistent d := (MultiSortedCSP.isCovering_spec.{0} hcov).2.2.2.1 hcc
  have hirr' : J'.IsIrreducible d := by
    by_cases hdom : ∀ y : Fin J.numVars, (J.domSet d y.val).Nonempty
    · exact MultiSortedCSP.IsIrreducible.of_hasWeakCovering hwf hdom hcc hirr
        (hasWeakCovering_of_isCovering hcov)
    · intro K' hwfK' hweak _ hlocK'
      obtain ⟨y, hy⟩ := Classical.not_forall.mp hdom
      obtain ⟨a, ha⟩ := ((K'.isLocallyNonempty_iff hwfK').mp hlocK').1 ((incl y).cast hweak.1.symm)
      exact (hy ⟨a, (hincl.1 y).symm ▸ by
        simpa only [MultiSortedCSP.domSet, hweak.2.1, Fin.val_cast] using ha⟩).elim
  have hpoly' : J'.HasPolymorphism d w := (MultiSortedCSP.isCovering_spec hcov).2.2.2.2.1 hpoly
  have hspec' := isSpecialWNUTerm_domWNUAlg_of_isCovering hw_idem (hpoly' := hpoly') hcov hspec
  have hroots_inj : Function.Injective roots := fun i j hij =>
    hxs ((hφr i).symm.trans ((congrArg φ hij).trans (hφr j)))
  exact ⟨J', φ, incl, roots, qs, hwf', hcov, hcc', hirr', hpoly', hspec',
    hφi, hφr, hroots_inj, hqs, hcovB, hpull, hlift⟩

end

/-! ### Non-vacuity and boundary witnesses -/

/-- Decidable check witness helper for `MultiSortedCSP.WellFormed`. -/
private theorem witness_wellFormed {d : ℕ} {I : MultiSortedCSP}
    (hlen : I.domains.length = I.numVars)
    (h : (I.domains.all (·.all (· < d)) && I.constraints.all (fun c =>
      c.scope.all (· < I.numVars) &&
      c.tuples.all (fun t => t.length == c.scope.length && t.all (· < d)))) = true) :
    I.WellFormed d :=
  ⟨hlen, by simpa only [MultiConstraint.WellFormed, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, beq_iff_eq] using h⟩

/-- Shared witness helper: a full-domain instance with duplicate-free scopes whose constraints all
contain every equal-entry pair is cycle-consistent. -/
private theorem witness_isCycleConsistent {d : ℕ} {I : MultiSortedCSP} (hwf : I.WellFormed d)
    (hdom : ∀ x < I.numVars, ∀ a : Fin d, a ∈ I.domSet d x)
    (hnodup : ∀ c ∈ I.constraints, c.scope.Nodup)
    (hdiag : ∀ c ∈ I.constraints, ∀ i j : Fin c.scope.length, ∀ a : Fin d,
      ∃ t ∈ c.relSet d, t i = a ∧ t j = a) :
    I.IsCycleConsistent d :=
  ⟨⟨fun c hc _ _ => ⟨fun i => hdom _ ((hwf.2.2 c hc).1 _ (List.getElem_mem i.isLt)) _,
      fun i j hij => congrArg _ (Fin.ext ((List.Nodup.getElem_inj_iff (hnodup c hc)).mp hij))⟩,
    fun c hc i a _ => let ⟨t, ht, hti, _⟩ := hdiag c hc i i a; ⟨t, ht, hti⟩⟩,
   fun _ _ a _ p hp => by
    have hpath : ∀ {u v : ℕ} {q : List PathStep}, I.IsPath u v q → (a, a) ∈ pathRel d q := by
      intro u v q hq
      induction q generalizing u with
      | nil => exact rfl
      | cons s _ ih =>
        rcases hq with ⟨_, ⟨hc, ⟨hi, _⟩, ⟨hj, _⟩⟩, hps⟩
        obtain ⟨t, ht, hti, htj⟩ := hdiag s.constraint hc ⟨s.srcPos, hi⟩ ⟨s.dstPos, hj⟩ a
        exact ⟨a, ⟨hi, hj, t, ht, hti, htj⟩, ih hps⟩
    exact hpath hp⟩

/-- Shared witness helper: if every constraint of a locally nonempty 1-consistent instance uses only
a single variable `u`, any value `a` lying in all domains yields a constant solution. -/
private theorem witness_const_solution {d : ℕ} {K : MultiSortedCSP} (hwfK : K.WellFormed d)
    (h1cK : K.Is1Consistent d) (hlocK : K.isLocallyNonempty = true) (u : ℕ) (a : Fin d)
    (hdom : ∀ y : Fin K.numVars, a ∈ K.domSet d y.val)
    (hall : ∀ c ∈ K.constraints, ∀ i : Fin c.scope.length, c.scope[i.val] = u) :
    (fun _ : Fin K.numVars => a) ∈ K.solutionSet d := by
  refine ⟨hdom, fun c hc => ⟨fun i => (hwfK.2.2 c hc).1 _ (List.getElem_mem i.isLt), ?_⟩⟩
  rcases Nat.eq_zero_or_pos c.scope.length with hlen | hi0
  · obtain ⟨t, ht⟩ := ((K.isLocallyNonempty_iff hwfK).mp hlocK).2 c hc
    convert ht using 1
    exact funext fun i => (Nat.not_lt_zero i.val (hlen ▸ i.isLt)).elim
  · obtain ⟨t, ht, ht0⟩ := h1cK.2 c hc ⟨0, hi0⟩ a
      (hdom ⟨c.scope[0], (hwfK.2.2 c hc).1 _ (List.getElem_mem hi0)⟩)
    convert ht using 1
    exact funext fun i => ht0.symm.trans ((h1cK.1 c hc t ht).2 ⟨0, hi0⟩ i
      ((hall c hc ⟨0, hi0⟩).trans (hall c hc i).symm))

-- Witness (a): `exists_acyclic_covering_of_paths` at `r = 0` and on a self-loop step
-- (`srcPos = dstPos = 0`) over `d = 2`.
private example :
    let c : MultiConstraint := ⟨[0], [[0], [1]]⟩
    let J : MultiSortedCSP := ⟨1, [[0, 1]], [c]⟩
    (∃ (T : MultiSortedCSP) (φ : Fin T.numVars → Fin J.numVars),
      T.incidenceGraph.IsAcyclic ∧ T.IsCovering 2 J φ ∧ T.IsCycleConsistent 2) ∧
    (∃ (T : MultiSortedCSP) (φ : Fin T.numVars → Fin J.numVars)
      (u₀ v : Fin T.numVars) (p' : List PathStep),
      T.incidenceGraph.IsAcyclic ∧ T.IsCovering 2 J φ ∧ T.IsCycleConsistent 2 ∧
      φ u₀ = 0 ∧ φ v = 0 ∧ T.IsPath u₀.val v.val p' ∧ pathRel 2 p' = pathRel 2 [⟨c, 0, 0⟩]) := by
  intro c J
  have hwf : J.WellFormed 2 := witness_wellFormed rfl (by decide)
  have h1c : J.Is1Consistent 2 := (witness_isCycleConsistent hwf
    (fun x hx a => by
      match x, hx with | 0, _ => fin_cases a <;> exact show _ ∈ [0, 1] from by decide)
    (fun _ hc => List.mem_singleton.mp hc ▸ List.nodup_singleton 0)
    (fun _ hc _ _ a => List.mem_singleton.mp hc ▸ ⟨fun _ => a,
      by fin_cases a <;> exact show List.ofFn _ ∈ c.tuples from by decide, rfl, rfl⟩)).1
  obtain ⟨T₀, φ₀, _, _, _, _, _, ha₀, hc₀, hcc₀, _⟩ :=
    exists_acyclic_covering_of_paths (r := 0) hwf (by decide) h1c 0 Fin.elim0 Fin.elim0
      (fun i => i.elim0)
  obtain ⟨T₁, φ₁, u₀, vs, ps', _, _, ha₁, hc₁, hcc₁, hu₀, hvs, hp₁, hrel₁⟩ :=
    exists_acyclic_covering_of_paths (r := 1) hwf (by decide) h1c 0 (fun _ => 0)
      (fun _ => [⟨c, 0, 0⟩])
      (fun _ => ⟨0, ⟨List.mem_singleton_self c, ⟨Nat.zero_lt_one, rfl⟩, ⟨Nat.zero_lt_one, rfl⟩⟩,
        rfl⟩)
  exact ⟨⟨T₀, φ₀, ha₀, hc₀, hcc₀⟩,
    ⟨T₁, φ₁, u₀, vs 0, ps' 0, ha₁, hc₁, hcc₁, hu₀, hvs 0, hp₁ 0, hrel₁ 0⟩⟩

-- Witness (b): Non-injective `HasWeakCovering` folding 2 variables onto 1 and
-- `MultiSortedCSP.IsIrreducible.of_hasWeakCovering`.
private example :
    let I : MultiSortedCSP := ⟨1, [[0, 1]], [⟨[0], [[0], [1]]⟩]⟩
    let J : MultiSortedCSP := ⟨2, [[0, 1], [0, 1]], [⟨[0, 1], [[0, 0], [1, 1]]⟩]⟩
    let φ : Fin J.numVars → Fin I.numVars := fun _ => 0
    HasWeakCovering 2 J I φ ∧ ¬ Function.Injective φ ∧ J.IsIrreducible 2 := by
  intro I J φ
  have hcov : HasWeakCovering 2 J I φ :=
    ⟨fun y => by fin_cases y <;> rfl,
     fun c hc => List.mem_singleton.mp hc ▸
      ⟨⟨[0], [[0], [1]]⟩, List.mem_singleton_self _, fun _ => 0,
        fun i => by fin_cases i <;> exact ⟨by decide, rfl⟩, fun t _ => by
        cases h : t 0 with
        | mk v hv =>
          match v, hv with
          | 0, _ | 1, _ =>
            simp only [MultiConstraint.relSet, Set.mem_ofPred_eq, List.ofFn_succ, List.ofFn_zero,
              Function.comp_apply, Fin.isValue, h, List.mem_cons, or_true, true_or]⟩⟩
  have hwfI : I.WellFormed 2 := witness_wellFormed rfl (by decide)
  have hccI : I.IsCycleConsistent 2 := witness_isCycleConsistent hwfI
    (fun x hx a => by
      match x, hx with | 0, _ => fin_cases a <;> exact show _ ∈ [0, 1] from by decide)
    (fun _ hc => List.mem_singleton.mp hc ▸ List.nodup_singleton 0)
    (fun _ hc _ _ a => List.mem_singleton.mp hc ▸ ⟨fun _ => a,
      by fin_cases a <;> exact show List.ofFn _ ∈ [[0], [1]] from by decide, rfl, rfl⟩)
  have hirrI : I.IsIrreducible 2 := fun K hwfK hwk h1cK hlocK _ _ x a ha => by
    have hK1 : K.numVars = 1 := hwk.1
    have hlt1 (v : ℕ) (hv : v < K.numVars) : v = 0 := Nat.lt_one_iff.mp (hK1 ▸ hv)
    exact ⟨fun _ => a, witness_const_solution hwfK h1cK hlocK 0 a
      (fun y => (Fin.ext ((hlt1 y.val y.isLt).trans (hlt1 x.val x.isLt).symm)) ▸ ha)
      (fun c hc i => hlt1 _ ((hwfK.2.2 c hc).1 _ (List.getElem_mem i.isLt))), rfl⟩
  exact ⟨hcov, fun h => absurd (h (a₁ := 0) (a₂ := 1) rfl) (by decide),
    MultiSortedCSP.IsIrreducible.of_hasWeakCovering hwfI
      (fun y => ⟨0, by fin_cases y; exact show 0 ∈ [0, 1] from by decide⟩) hccI hirrI hcov⟩

-- Witness (b'): `MultiSortedCSP.IsIrreducible.of_hasWeakCovering` at `d = 0, numVars = 0`.
private example : (⟨0, [], []⟩ : MultiSortedCSP).IsIrreducible 0 := by
  let I₀ : MultiSortedCSP := ⟨0, [], []⟩
  exact MultiSortedCSP.IsIrreducible.of_hasWeakCovering (I := I₀) (φ := Fin.elim0)
    ⟨rfl, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
    (fun y => y.elim0)
    ⟨⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩,
      fun _ hx => absurd hx (Nat.not_lt_zero _)⟩
    (fun _ _ _ _ _ _ _ _ a => a.elim0)
    ⟨fun y => y.elim0, fun _ h => absurd h List.not_mem_nil⟩

-- Witness (c): `restrictVarDom_binAbs_consistentStrategy` on `Fin 2` `min` with proper `B = {0}`.
private example :
    let ceq : MultiConstraint := ⟨[0, 1], [[0, 0], [1, 1]]⟩
    let J : MultiSortedCSP := ⟨2, [[0, 1], [0, 1]], [ceq]⟩
    let w : (Fin 2 → Fin 2) → Fin 2 := fun a => min (a 0) (a 1)
    let hw : ∀ a : Fin 2, w (fun _ => a) = a := fun _ => min_self _
    ∃ (hpoly : J.HasPolymorphism 2 w) (D : Fin J.numVars → Set (Fin 2)),
      IsConsistentStrategy J w hw hpoly D ∧ D 0 ⊆ {0} := by
  intro ceq J w hw
  have hwf : J.WellFormed 2 := witness_wellFormed rfl (by decide)
  have hdom : ∀ y : ℕ, y < 2 → ∀ a : Fin 2, a ∈ J.domSet 2 y := by
    intro y hy a
    match y, hy with
    | 0, _ | 1, _ => fin_cases a <;> exact show _ ∈ [0, 1] from by decide
  have hdiag (a : Fin 2) : (fun _ : Fin 2 => a) ∈ ceq.relSet 2 := by
    fin_cases a <;> exact show List.ofFn _ ∈ ceq.tuples from by decide
  have hcc : J.IsCycleConsistent 2 := witness_isCycleConsistent hwf hdom
    (fun _ hc => List.mem_singleton.mp hc ▸ by decide)
    (fun _ hc _ _ a => by
      rcases List.mem_singleton.mp hc with rfl
      exact ⟨_, hdiag a, rfl, rfl⟩)
  have hdiag_eq (t : Fin 2 → Fin 2) (ht : t ∈ ceq.relSet 2) : t 0 = t 1 := by
    have hmem : [(t 0).val, (t 1).val] ∈ [[0, 0], [1, 1]] := ht
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.cons.injEq, and_true] at hmem
    rcases hmem with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> exact Fin.ext (h0.trans h1.symm)
  have hpoly : J.HasPolymorphism 2 w :=
    ⟨fun y hy _ _ => hdom y hy _, fun c hc us hus => by
      rcases List.mem_singleton.mp hc with rfl
      exact (funext fun | 0 => rfl
                        | 1 => by simp only [w, hdiag_eq _ (hus 0), hdiag_eq _ (hus 1)] :
        (fun i => w fun j => us j i) = fun _ => w fun j => us j 0) ▸ hdiag _⟩
  let B : Set (J.domSet 2 0) := {a | a.val = 0}
  have hB : (J.domWNUAlg 2 w hw hpoly 0).IsAbsorbingInBy (IdemAlg.wnuTerm 2) B Set.univ :=
    ⟨fun _ f x hx => by
        rcases f with ⟨rfl⟩
        exact show min (x 0).val (x 1).val = 0 from by rw [show (x 0).val = 0 from hx 0,
          min_eq_left (Fin.zero_le _)],
     IdemAlg.isSubalg_univ _, Set.subset_univ _, fun x j _ hx => by
        fin_cases j
        · exact show min (x 0).val (x 1).val = 0 from by
            rw [show (x 1).val = 0 from hx 1 (by decide), min_eq_right (Fin.zero_le _)]
        · exact show min (x 0).val (x 1).val = 0 from by
            rw [show (x 0).val = 0 from hx 0 (by decide), min_eq_left (Fin.zero_le _)]⟩
  obtain ⟨D, hstrat, hD0, _⟩ := restrictVarDom_binAbs_consistentStrategy hw hwf (by decide) hcc
    hpoly 0 ⟨⟨0, hdom 0 (by decide) 0⟩, rfl⟩ (IdemAlg.wnuTerm 2) hB
  exact ⟨hpoly, D, hstrat, fun _ ha => let ⟨_, hb, hEq⟩ := hD0 ha; hEq ▸ hb⟩

-- An empty nullary constraint is invisible to cycle consistency but survives every restriction.
private example :
    let J : MultiSortedCSP := ⟨1, [[0, 1]], [⟨[], []⟩]⟩
    J.IsCycleConsistent 2 ∧ ∀ D, (restrictAllDoms 2 J D).isLocallyNonempty = false := by
  intro J
  have hwf : J.WellFormed 2 := witness_wellFormed rfl (by decide)
  constructor
  · apply witness_isCycleConsistent hwf
    · intro x hx a
      match x, hx with | 0, _ => fin_cases a <;> exact show _ ∈ [0, 1] from by decide
    · intro c hc
      rcases List.mem_singleton.mp hc with rfl
      exact List.nodup_nil
    · intro c hc
      rcases List.mem_singleton.mp hc with rfl
      exact fun i => Fin.elim0 i
  · intro D
    unfold MultiSortedCSP.isLocallyNonempty
    exact Bool.and_false _

-- Witness (d): `exists_multiSync_pathCovering_of_linked` on `r = 2` injective singleton-domain
-- anchors, exercising empty synchronizing paths `q = []`.
private example :
    let J : MultiSortedCSP := ⟨2, [[0], [1]], []⟩
    let B : Fin 2 → Set (Fin 2) := fun | 0 => {0} | 1 => {1}
    ∃ (J' : MultiSortedCSP) (roots : Fin 2 → Fin J'.numVars) (qs : Fin 2 → List PathStep),
      Function.Injective roots ∧ qs 0 = [] ∧ qs 1 = [] ∧
      (∀ i : Fin 2, ∀ b ∈ J.domSet 2 i.val, ∃ a ∈ B i, (a, b) ∈ pathRel 2 (qs i)) := by
  intro J B
  let w : (Fin 2 → Fin 2) → Fin 2 := fun a => min (a 0) (a 1)
  have hw : ∀ a : Fin 2, w (fun _ => a) = a := fun _ => min_self _
  have hwf : J.WellFormed 2 := ⟨rfl,
    fun dom hd v hv => by
      simp only [J, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> have := List.mem_singleton.mp hv <;> omega,
    fun _ h => absurd h List.not_mem_nil⟩
  have hcc : J.IsCycleConsistent 2 :=
    ⟨⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩,
      fun _ _ _ _ p hp => by
      cases p with
      | nil => exact rfl
      | cons _ _ => exact absurd hp.choose_spec.1.1 List.not_mem_nil⟩
  have hirr : J.IsIrreducible 2 :=
    fun _ _ hwk _ _ _ ⟨c, hc, _⟩ => absurd (hwk.2.2 c hc).choose_spec.1 List.not_mem_nil
  have hdomEq (y : ℕ) (hy : y < 2) (a : Fin 2) (ha : a ∈ J.domSet 2 y) : a.val = y := by
    match y, hy with | 0, _ | 1, _ => exact List.mem_singleton.mp ha
  have hpoly : J.HasPolymorphism 2 w :=
    ⟨fun y hy a ha => by
      have h0 : a 0 = a 1 := Fin.ext ((hdomEq y hy _ (ha 0)).trans (hdomEq y hy _ (ha 1)).symm)
      simpa only [w, h0, min_self] using ha 1,
     fun _ h => absurd h List.not_mem_nil⟩
  have hspec (x : Fin J.numVars) :
      (J.domWNUAlg 2 w hw hpoly x).IsSpecialWNUTerm (IdemAlg.wnuTerm 2) :=
    have : Subsingleton (J.domSet 2 x.val) :=
      ⟨fun a b => Subtype.ext (Fin.ext
        ((hdomEq x.val x.isLt a.val a.property).trans (hdomEq x.val x.isLt b.val b.property).symm))⟩
    ⟨⟨le_rfl, fun _ _ _ _ => Subsingleton.elim _ _⟩, fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨J', _, _, roots, qs, _, hcov, _, _, _, _, _, _, hinj, hqs, hcovB, _⟩ :=
    exists_multiSync_pathCovering_of_linked hw hwf hcc hirr hpoly hspec id
      Function.injective_id
      (fun i a₁ h₁ a₂ h₂ => ⟨h₁, h₂, [], rfl,
        Fin.ext ((hdomEq i.val i.isLt a₁ h₁).trans (hdomEq i.val i.isLt a₂ h₂).symm)⟩)
      B (fun | 0 => ⟨0, rfl⟩ | 1 => ⟨1, rfl⟩)
      (fun i a ha => by
        fin_cases i
        · exact (Set.mem_singleton_iff.mp ha).symm ▸ List.mem_singleton_self 0
        · exact (Set.mem_singleton_iff.mp ha).symm ▸ List.mem_singleton_self 1)
  have hnil (i : Fin 2) : qs i = [] := by
    cases hq : qs i with
    | nil => rfl
    | cons s _ =>
      exact absurd (hcov.2 s.constraint (hq ▸ hqs i).choose_spec.1.1).choose_spec.1 List.not_mem_nil
  exact ⟨J', roots, qs, hinj, hnil 0, hnil 1, hcovB⟩

-- Witness (e): Non-vacuous `exists_linked_crucial_of_disjoint_subdomain` on a 3-variable guarded
-- unsatisfiable 2-XOR instance over `Fin 2` (`w = fun a => a 0`, `B = {0}`, solution `(1, 1, 1)`).
-- Changing B to {1} makes disjointness impossible for every weakening.
private example :
    let c₁ : MultiConstraint :=
      ⟨[0, 1, 2], [[1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [0, 0, 0], [0, 1, 1]]⟩
    let c₂ : MultiConstraint :=
      ⟨[0, 1, 2], [[1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [0, 0, 1], [0, 1, 0]]⟩
    let I : MultiSortedCSP := ⟨3, [[0, 1], [0, 1], [0, 1]], [c₁, c₂]⟩
    (∃ cs : List MultiConstraint, cs ≠ [] ∧
      (⟨I.numVars, I.domains, cs⟩ : MultiSortedCSP).IsWeakeningOf 2 I) ∧
    ∀ K : MultiSortedCSP, K.IsWeakeningOf 2 I → (fun _ => 1) ∈ K.solutionSet 2 := by
  intro c₁ c₂ I
  have hwf : I.WellFormed 2 := witness_wellFormed rfl (by decide)
  have hdom : ∀ x : ℕ, x < 3 → ∀ a : Fin 2, a ∈ I.domSet 2 x := fun x hx a => by
    match x, hx with | 0, _ | 1, _ | 2, _ => fin_cases a <;> exact show _ ∈ [0, 1] from by decide
  have hfull (c : MultiConstraint) (hc : c ∈ I.constraints) (i j : Fin c.scope.length)
      (a b : Fin 2) (hab : i = j → a = b) : ∃ t ∈ c.relSet 2, t i = a ∧ t j = b := by
    have hmem : ∀ (p q : Fin 3) (u v : Fin 2), (p = q → u = v) →
        (∃ t : Fin 3 → Fin 2, List.ofFn (fun k => (t k).val) ∈ c₁.tuples ∧ t p = u ∧ t q = v) ∧
        (∃ t : Fin 3 → Fin 2, List.ofFn (fun k => (t k).val) ∈ c₂.tuples ∧ t p = u ∧ t q = v) := by
      decide
    rcases by simpa only [I, List.mem_cons, List.not_mem_nil, or_false] using hc with rfl | rfl
    · exact (hmem i j a b hab).1
    · exact (hmem i j a b hab).2
  have hcc : I.IsCycleConsistent 2 := witness_isCycleConsistent hwf hdom
    (fun _ hc => (List.mem_cons.mp hc).elim (· ▸ by decide) fun h =>
      List.mem_singleton.mp h ▸ by decide)
    (fun c hc i j a => hfull c hc i j a a fun _ => rfl)
  have hirr : I.IsIrreducible 2 := fun K hwfK hwk h1cK hlocK hconn ⟨cu, hcu, u, hu, a₁, _, a₂, _,
      hnl⟩ _ a _ => by
    have hK3 : K.numVars = 3 := hwk.1
    have hdomK (v : ℕ) (hv : v < K.numVars) (b : Fin 2) : b ∈ K.domSet 2 v := by
      simpa only [MultiSortedCSP.domSet, hwk.2.1] using hdom v (hK3 ▸ hv) b
    refine ⟨fun _ => a, witness_const_solution hwfK h1cK hlocK u a (fun y => hdomK y.val y.isLt a)
      fun c hc i => ?_, rfl⟩
    by_contra hne
    obtain ⟨p, hp⟩ := hconn cu hcu u hu c hc c.scope[i.val] (List.getElem_mem i.isLt)
    induction p with
    | nil => exact absurd hp.symm hne
    | cons s _ ih =>
      rcases hp with ⟨z, ⟨hcs, ⟨hi, hsrc⟩, ⟨hj, hdst⟩⟩, hps⟩
      by_cases hzu : z = u
      · exact ih (hzu ▸ hps)
      · obtain ⟨c₀, hc₀, idx, hsc, hrel⟩ := hwk.2.2 s.constraint hcs
        have hidx : idx ⟨s.srcPos, hi⟩ ≠ idx ⟨s.dstPos, hj⟩ := fun h => hzu <|
          hdst.symm.trans ((hsc ⟨s.dstPos, hj⟩).symm.trans
            ((congrArg (fun k : Fin c₀.scope.length => c₀.scope[k.val]) h.symm).trans
              ((hsc ⟨s.srcPos, hi⟩).trans hsrc)))
        obtain ⟨t₁, ht₁, h1i, h1j⟩ := hfull c₀ hc₀ _ _ a₁ a₁ fun h => (hidx h).elim
        obtain ⟨t₂, ht₂, h2i, h2j⟩ := hfull c₀ hc₀ _ _ a₂ a₁ fun h => (hidx h).elim
        have hu_lt := (hwfK.2.2 cu hcu).1 u hu
        exact hnl ⟨hdomK u hu_lt a₁, hdomK u hu_lt a₂, [s, ⟨s.constraint, s.dstPos, s.srcPos⟩],
          ⟨z, ⟨hcs, ⟨hi, hsrc⟩, ⟨hj, hdst⟩⟩, u, ⟨hcs, ⟨hj, hdst⟩, ⟨hi, hsrc⟩⟩, rfl⟩,
          ⟨a₁, ⟨hi, hj, t₁ ∘ idx, hrel t₁ ht₁, h1i, h1j⟩,
            ⟨a₂, ⟨hj, hi, t₂ ∘ idx, hrel t₂ ht₂, h2j, h2i⟩, rfl⟩⟩⟩
  have hone : (fun _ => 1) ∈ I.solutionSet 2 := ⟨fun y => hdom y.val y.isLt 1, fun c hc =>
    ⟨fun i => (hwf.2.2 c hc).1 _ (List.getElem_mem i.isLt), by
      rcases by simpa only [I, List.mem_cons, List.not_mem_nil, or_false] using hc with rfl | rfl
      · exact show [1, 1, 1] ∈ c₁.tuples from by decide
      · exact show [1, 1, 1] ∈ c₂.tuples from by decide⟩⟩
  have hdisj : I.solutionSet 2 ∩ {σ | σ 0 ∈ ({0} : Set (Fin 2))} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun σ ⟨⟨_, hcs⟩, h0⟩ =>
      (by decide : ∀ a b e : Fin 2, a = 0 → ¬ ([a.val, b.val, e.val] ∈ c₁.tuples ∧
        [a.val, b.val, e.val] ∈ c₂.tuples)) (σ 0) (σ 1) (σ 2) h0
        ⟨(hcs _ (.head _)).2, (hcs _ (.tail _ (.head _))).2⟩
  obtain ⟨cs, _, _, hwk, _, _, _, _, hne, _⟩ :=
    exists_linked_crucial_of_disjoint_subdomain (w := fun a : Fin 1 → Fin 2 => a 0) (fun _ => rfl)
      hwf hcc hirr ⟨fun _ _ _ ha => ha 0, fun _ _ _ ht => ht 0⟩ ⟨_, hone⟩ 0 ⟨0, rfl⟩
      (fun a ha => Set.mem_singleton_iff.mp ha ▸ hdom 0 (by decide) 0) hdisj
  exact ⟨⟨cs, hne, hwk⟩, fun _ h => (MultiSortedCSP.isWeakeningOf_spec h).2.1 _ hone⟩

-- Witness (f): `IdemAlg.exists_diag_mem_of_isBinAbsorbing_refl` on `Fin 2` `min` with
-- `Q = {p | p.1 = 0}`.
private example :
    let Q : SetRel (Fin 2) (Fin 2) := {p | p.1 = 0}
    ∃ a : Fin 2, (a, a) ∈ Q := by
  intro Q
  let A := IdemAlg.wnuAlg 2 (fun a : Fin 2 → Fin 2 => min (a 0) (a 1)) (fun _ => min_self _)
  have hQ : (A.prod A).IsAbsorbingInBy (IdemAlg.wnuTerm 2) Q Set.univ :=
    ⟨fun _ f x hx => by
        rcases f with ⟨rfl⟩
        have h0 : (x 0).1 = 0 := hx 0
        exact (by rw [h0, min_eq_left (Fin.zero_le _)] : min (x 0).1 (x 1).1 = 0),
     IdemAlg.isSubalg_univ _, Set.subset_univ _, fun x j _ hx => by
        fin_cases j
        · have h1 : (x 1).1 = 0 := hx 1 (by decide)
          exact (by rw [h1, min_eq_right (Fin.zero_le _)] : min (x 0).1 (x 1).1 = 0)
        · have h0 : (x 0).1 = 0 := hx 0 (by decide)
          exact (by rw [h0, min_eq_left (Fin.zero_le _)] : min (x 0).1 (x 1).1 = 0)⟩
  exact IdemAlg.exists_diag_mem_of_isBinAbsorbing_refl A (fun _ => trivial) hQ ⟨(0, 1), rfl⟩

end Cslib.Complexity.FinCSP
