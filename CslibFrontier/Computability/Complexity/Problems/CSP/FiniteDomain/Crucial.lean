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
public import CslibFrontier.Logics.Polymorphism.Critical

import Mathlib.Data.Multiset.DershowitzManna
import Mathlib.Tactic.FinCases

/-!
# Crucial critical weakenings of multi-sorted finite-domain CSPs

This module develops constraint weakenings (`MultiSortedCSP.IsWeakeningOf`), domain-product
constraint relations (`MultiConstraint.domRelSet`), and crucial critical weakenings
(`MultiSortedCSP.IsCrucialFor`) for multi-sorted finite-domain CSP instances (`MultiSortedCSP`)
invariant under an idempotent `m`-ary operation `w : (Fin m → Fin d) → Fin d` (`[NeZero m]`).

1. **Constraint weakenings (`MultiSortedCSP.isWeakeningOf_spec`)**: preserving `numVars` and
   `domains` while replacing each constraint by a scope-compatible implication of some original
   constraint preserves variable domains, pulls back solutions, lifts constraint paths with
   `pathRel` inclusion (hence preserves cycle-consistency whenever the weakening is 1-consistent),
   preserves `isLocallyNonempty` (assuming well-formedness of the original instance), and bounds
   the arity of every duplicate-free constraint by an original constraint's arity.
2. **Existence of crucial critical weakenings (`MultiSortedCSP.exists_crucial_weakening`)**: any
   well-formed, 1-consistent `MultiSortedCSP` invariant under an idempotent `m`-ary operation `w`
   whose solution set is disjoint from a target set `U` admits a well-formed, `w`-invariant,
   1-consistent weakening `J = ⟨I.numVars, I.domains, cs⟩` (preserving cycle-consistency and local
   nonemptiness, with every constraint of arity `≥ 2` when `I.isLocallyNonempty = true`) that is
   crucial for `U`: `J.solutionSet d ∩ U = ∅`, every constraint is duplicate-free and critical
   (`IdemAlg.IsCriticalRel`) in the product of domain `wnuSig m`-algebras, and strictly enlarging
   any single constraint's domain-product relation to a `w`-invariant subalgebra admits a
   domain-valid assignment `σ ∈ U` satisfying all remaining constraints and the enlarged relation.
   The construction splits out the case with no domain-valid assignment in `U` (returning
   `cs = []`), otherwise deduplicates and decomposes each constraint via
   `IdemAlg.exists_inter_isCriticalRel_of_isSubdirectPi`, and minimizes the multiset of
   domain-assignment violation counts under the Dershowitz–Manna well-founded order
   (`Multiset.wellFounded_isDershowitzMannaLT`).
3. **Unique cover, arity, and duplicate-freeness (`MultiSortedCSP.crucial_uniqueCover_spec`)**:
   every crucial instance has `J.constraints.Nodup`, every constraint with nonempty `c.relSet d`
   satisfies `2 ≤ c.scope.length`, and every constraint admits a unique least strictly larger
   `w`-invariant subalgebra `Rstar` (the intersection of all strictly larger subalgebras, strictly
   larger by meet-irreducibility on the finite domain product), realized by a domain-valid
   assignment `σ ∈ U` satisfying all other constraints while violating `c`.

## Scope and limitations

Independent formulation crediting D. Zhuk, *A Proof of the CSP Dichotomy Conjecture* (J. ACM
67(5), Art. 30, 2020; arXiv:1704.01914v11) for the motivating crucial-instance construction,
cover terminology, and cycle-consistency preservation—specifically Section 3.6 (weaker and crucial
constraints, Remark 1 on same-domain weakenings on a variable subset preserving cycle-consistency
and irreducibility, and Remark 3 on iterative crucial-instance extraction by projecting out dummy
variables and replacing every constraint by all weaker constraints having no dummy variables until
crucial), Section 6.3, Lemma 6.1 (expanded coverings and the related cycle-consistency and
irreducibility preservation lemma), and Section 6.4 (critical relations and cover terminology).
These section, remark, and lemma locators were checked against the arXiv:1704.01914v11 LaTeX
source; J. ACM 67(5), Art. 30 numbering and pagination were not inspected, and Zhuk is not added
to `references.bib` since this is an independent formulation rather than a registered
source-correspondence entry. [Barto and Kozik][BartoKozik2012] and
[Barto, Krokhin, and Willard][BartoKrokhinWillard2017] are cited as background algebraic CSP
context.

This Lean formulation differs from Zhuk's in four respects: (a) it allows arbitrary target
assignment sets `U : Set (Fin J.numVars → Fin d)` rather than only tuples of subdomains
`(D'₁, …, D'ₙ)`; (b) it returns the empty constraint list `cs = []` when no domain-valid
assignment lies in `U` (whereas Zhuk's Section 3.6 definition requires a crucial instance to have
at least one constraint); (c) it extracts subdirect critical factors via Dershowitz–Manna multiset
minimization of violation counts; and (d) it works with same-variable weakenings preserving
`numVars` and `domains` rather than expanded coverings (and does not establish irreducibility).

Covers `isWeakeningOf_spec`, `exists_crucial_weakening`, and `crucial_uniqueCover_spec`, including
unsatisfiable cycles, repeated-scope constraint deduplication, proper subdomain restrictions
`U = {σ | σ 0 ∈ B}` of satisfiable instances, empty `U`, nullary empty constraints, empty domains,
`numVars = 0`, and `d = 0`. Does not include the critical-relation dichotomy, rectangularity
bridges, or the full finite-domain CSP dichotomy algorithm.

## Main definitions

* `Cslib.Complexity.FinCSP.MultiConstraint.domRelSet`: constraint relation viewed as a subset of
  the dependent product of variable subdomains along `c.scope`.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.IsWeakeningOf`: constraint weakening relation preserving
  `numVars` and `domains` with coordinatewise implication from original constraints.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.IsCrucialFor`: cruciality of a duplicate-free critical
  multi-sorted CSP relative to a target assignment set `U` under an idempotent `m`-ary operation.

## Main results

* `Cslib.Complexity.FinCSP.MultiSortedCSP.isWeakeningOf_spec`: domain equality, solution pullback,
  path lifting with `pathRel` inclusion, cycle-consistency and local-nonemptiness preservation, and
  duplicate-free arity bounds for `IsWeakeningOf`.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.exists_crucial_weakening`: existence of a well-formed,
  `w`-invariant, 1-consistent crucial critical weakening disjoint from `U`.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.crucial_uniqueCover_spec`: constraint-list
  duplicate-freeness, arity `≥ 2` for nonempty constraints, and the unique least strict
  subalgebra cover with a separating witness in `U`.

## References

* D. Zhuk, *A Proof of the CSP Dichotomy Conjecture*, J. ACM 67(5), Art. 30, 2020;
  arXiv:1704.01914v11 (Section 3.6, Remarks 1 and 3; Section 6.3, Lemma 6.1; Section 6.4; locators
  checked against the arXiv:1704.01914v11 LaTeX source; J. ACM numbering/pagination not inspected;
  not in `references.bib`).
* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012] (background algebraic foundations).
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017] (background survey on algebraic CSPs).
-/

public section

namespace Cslib.Complexity.FinCSP

/-- Constraint relation of `c` viewed as a subset of the dependent product of variable domains
`∀ i : Fin c.scope.length, I.domSet d c.scope[i.val]`. -/
@[expose] def MultiConstraint.domRelSet (d : ℕ) (I : MultiSortedCSP) (c : MultiConstraint) :
    Set (∀ i : Fin c.scope.length, I.domSet d c.scope[i.val]) :=
  {t | (fun i => (t i).val) ∈ c.relSet d}

/-- `J` is a constraint weakening of `I`: `numVars` and `domains` agree identically, and every
constraint `c ∈ J.constraints` is implied on its scope by some `c₀ ∈ I.constraints` via a
coordinate map `idx : Fin c.scope.length → Fin c₀.scope.length` matching variable names and
sending tuples of `c₀.relSet d` into `c.relSet d`. -/
@[expose] def MultiSortedCSP.IsWeakeningOf (d : ℕ) (J I : MultiSortedCSP) : Prop :=
  J.numVars = I.numVars ∧
  J.domains = I.domains ∧
  ∀ c ∈ J.constraints, ∃ c₀ ∈ I.constraints,
    ∃ idx : Fin c.scope.length → Fin c₀.scope.length,
      (∀ i : Fin c.scope.length, c₀.scope[(idx i).val] = c.scope[i.val]) ∧
      ∀ t : Fin c₀.scope.length → Fin d, t ∈ c₀.relSet d → (t ∘ idx) ∈ c.relSet d

/-- `J` is crucial for a target assignment set `U` under an idempotent `m`-ary operation `w`:
`J` has no solution in `U`, every constraint `c = J.constraints[k]` has duplicate-free scope and
is critical (`IdemAlg.IsCriticalRel`) in the product of domain `wnuSig m`-algebras along
`c.scope`, and weakening any single constraint `c = J.constraints[k]` to any strictly larger
`w`-invariant subalgebra `R'` of its domain product yields a domain-valid assignment `σ ∈ U`
satisfying all remaining constraints `J.constraints[j]` (`j ≠ k`) together with `R'`. -/
@[expose] def MultiSortedCSP.IsCrucialFor {m : ℕ} [NeZero m] (d : ℕ) (J : MultiSortedCSP)
    (w : (Fin m → Fin d) → Fin d) (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : J.WellFormed d) (hpoly : J.HasPolymorphism d w)
    (U : Set (Fin J.numVars → Fin d)) : Prop :=
  J.solutionSet d ∩ U = ∅ ∧
  ∀ k : Fin J.constraints.length,
    let c := J.constraints[k]
    let hc : ∀ x ∈ c.scope, x < J.numVars := (hwf.2.2 c (List.getElem_mem k.isLt)).1
    let A : ∀ i : Fin c.scope.length,
        Cslib.Logic.Polymorphism.IdemAlg (Cslib.Logic.Polymorphism.IdemAlg.wnuSig m)
          (J.domSet d c.scope[i.val]) :=
      fun i => J.domWNUAlg d w hw_idem hpoly ⟨c.scope[i.val], hc _ (List.getElem_mem i.isLt)⟩
    c.scope.Nodup ∧
    Cslib.Logic.Polymorphism.IdemAlg.IsCriticalRel A (c.domRelSet d J) ∧
    ∀ R' : Set (∀ i : Fin c.scope.length, J.domSet d c.scope[i.val]),
      (Cslib.Logic.Polymorphism.IdemAlg.pi A).IsSubalg R' →
      c.domRelSet d J ⊂ R' →
      ∃ σ ∈ U, ∃ hdom : (∀ x : Fin J.numVars, σ x ∈ J.domSet d x.val),
        (∀ j : Fin J.constraints.length, j ≠ k →
          (fun i : Fin J.constraints[j].scope.length =>
            σ ⟨J.constraints[j].scope[i.val],
              (hwf.2.2 J.constraints[j] (List.getElem_mem j.isLt)).1 _
                (List.getElem_mem i.isLt)⟩) ∈ J.constraints[j].relSet d) ∧
        (fun i : Fin c.scope.length =>
          ⟨σ ⟨c.scope[i.val], hc _ (List.getElem_mem i.isLt)⟩, hdom _⟩) ∈ R'

end Cslib.Complexity.FinCSP

end

namespace Cslib.Complexity.FinCSP

open Cslib.Logic Cslib.Logic.Polymorphism Cslib.Logic.Polymorphism.IdemAlg

/-! ### Internal weakening path lifting -/

/-- Lift a valid constraint path in a weakening `J` of `I` to a valid constraint path in `I` with
the same endpoints whose induced binary relation is contained in the original `pathRel`. -/
private theorem lift_path_of_isWeakeningOf {d : ℕ} {J I : MultiSortedCSP}
    (hw : J.IsWeakeningOf d I) {x y : ℕ} {p : List PathStep} (hp : J.IsPath x y p) :
    ∃ p₀, I.IsPath x y p₀ ∧ pathRel d p₀ ⊆ pathRel d p := by
  induction p generalizing x with
  | nil =>
    exact ⟨[], hp, Set.Subset.rfl⟩
  | cons s ps ih =>
    obtain ⟨z, ⟨hs, ⟨hi, hsrc⟩, ⟨hj, hdst⟩⟩, hps⟩ := hp
    obtain ⟨c₀, hc₀, idx, hscope, hrel⟩ := hw.2.2 s.constraint hs
    obtain ⟨ps₀, hps₀, hsub⟩ := ih hps
    refine ⟨⟨c₀, (idx ⟨s.srcPos, hi⟩).val, (idx ⟨s.dstPos, hj⟩).val⟩ :: ps₀,
      ⟨z, ⟨hc₀, ⟨(idx ⟨s.srcPos, hi⟩).isLt, (hscope ⟨s.srcPos, hi⟩).trans hsrc⟩,
        ⟨(idx ⟨s.dstPos, hj⟩).isLt, (hscope ⟨s.dstPos, hj⟩).trans hdst⟩⟩, hps₀⟩, ?_⟩
    rintro ⟨a, b⟩ ⟨c, ⟨_, _, t, ht, hta, htc⟩, hcb⟩
    exact ⟨c, ⟨hi, hj, t ∘ idx, hrel t ht, hta, htc⟩, hsub hcb⟩

/-! ### Internal constraint materialization, deduplication, and critical decomposition -/

/-- Per-constraint invariant for candidate critical weakenings of `I`: duplicate-free scope,
well-formedness, `w`-invariance, 1-consistency relative to `I.domSet d`, and criticality in the
product of domain `wnuSig m`-algebras along `c.scope`. -/
private structure IsCriticalConstraint {m : ℕ} [NeZero m] (d : ℕ) (I : MultiSortedCSP)
    (w : (Fin m → Fin d) → Fin d) (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hpoly : I.HasPolymorphism d w) (c : MultiConstraint) : Prop where
  /-- The constraint scope has no duplicate variables. -/
  nodup : c.scope.Nodup
  /-- The constraint is well-formed for domain size `d` and `I.numVars` variables. -/
  wf : c.WellFormed d I.numVars
  /-- The constraint relation is closed under `w`. -/
  poly : IsPolymorphism w (c.relSet d)
  /-- Every tuple lies in the variable domains and agrees on repeated scope variables. -/
  dom_and_agree : ∀ t ∈ c.relSet d,
    (∀ i : Fin c.scope.length, t i ∈ I.domSet d c.scope[i.val]) ∧
    (∀ i j : Fin c.scope.length, c.scope[i.val] = c.scope[j.val] → t i = t j)
  /-- Every coordinate projection onto its variable domain is surjective. -/
  subdirect : ∀ i : Fin c.scope.length, ∀ a ∈ I.domSet d c.scope[i.val],
    ∃ t ∈ c.relSet d, t i = a
  /-- The domain-product relation is critical in the product of domain `wnuSig m`-algebras. -/
  critical : ∀ hc : ∀ x ∈ c.scope, x < I.numVars,
    IsCriticalRel (fun i : Fin c.scope.length =>
      I.domWNUAlg d w hw_idem hpoly ⟨c.scope[i.val], hc _ (List.getElem_mem i.isLt)⟩)
      (c.domRelSet d I)

/-- Candidate constraint list for `exists_crucial_weakening`: every constraint satisfies
`IsCriticalConstraint`, the resulting instance weakens `I`, and its solution set is disjoint from
`U`. -/
private structure IsValidCriticalList {m : ℕ} [NeZero m] (d : ℕ) (I : MultiSortedCSP)
    (w : (Fin m → Fin d) → Fin d) (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hpoly : I.HasPolymorphism d w) (U : Set (Fin I.numVars → Fin d))
    (cs : List MultiConstraint) : Prop where
  /-- Every constraint satisfies the per-constraint critical invariant. -/
  crit : ∀ c ∈ cs, IsCriticalConstraint d I w hw_idem hpoly c
  /-- The instance with constraint list `cs` weakens `I`. -/
  weak : (⟨I.numVars, I.domains, cs⟩ : MultiSortedCSP).IsWeakeningOf d I
  /-- The instance has no solution in `U`. -/
  disj : (⟨I.numVars, I.domains, cs⟩ : MultiSortedCSP).solutionSet d ∩ U = ∅

/-- Materialize a domain-product relation `R` on scope `sc` as a `MultiConstraint` with explicit
tuple table and definitional scope equality `scope = sc`. -/
private noncomputable def materializeConstraint (d : ℕ) (I : MultiSortedCSP) (sc : List ℕ)
    (R : Set (∀ i : Fin sc.length, I.domSet d sc[i.val])) : MultiConstraint :=
  ⟨sc, (@Finset.filter (Fin sc.length → Fin d)
    (fun t => ∃ ht : ∀ i, t i ∈ I.domSet d sc[i.val], (fun i => ⟨t i, ht i⟩) ∈ R)
    (Classical.decPred _) Finset.univ).toList.map
      fun t => List.ofFn fun i => (t i).val⟩

/-- Exact relation, domain-product relation, and well-formedness of `materializeConstraint`. -/
private theorem materializeConstraint_spec {d : ℕ} {I : MultiSortedCSP} {sc : List ℕ}
    (R : Set (∀ i : Fin sc.length, I.domSet d sc[i.val])) :
    (∀ t : Fin sc.length → Fin d,
      t ∈ (materializeConstraint d I sc R).relSet d ↔
        ∃ ht : ∀ i, t i ∈ I.domSet d sc[i.val], (fun i => ⟨t i, ht i⟩) ∈ R) ∧
    (materializeConstraint d I sc R).domRelSet d I = R ∧
    ((∀ x ∈ sc, x < I.numVars) → (materializeConstraint d I sc R).WellFormed d I.numVars) := by
  have hrel : ∀ t : Fin sc.length → Fin d,
      t ∈ (materializeConstraint d I sc R).relSet d ↔
        ∃ ht : ∀ i, t i ∈ I.domSet d sc[i.val], (fun i => ⟨t i, ht i⟩) ∈ R := by
    intro t
    simp only [MultiConstraint.relSet, materializeConstraint, List.mem_map, Finset.mem_toList,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨s, hs, hEq⟩ =>
        (funext fun i => Fin.ext (congrFun (List.ofFn_inj.1 hEq) i) : s = t) ▸ hs,
      fun ht => ⟨t, ht, rfl⟩⟩
  refine ⟨hrel, Set.ext fun t => (hrel fun i => (t i).val).trans
      ⟨fun ⟨_, h⟩ => h, fun ht => ⟨fun i => (t i).property, ht⟩⟩,
    fun hsc => ⟨hsc, fun l hl => ?_⟩⟩
  simp only [materializeConstraint, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and] at hl
  rcases hl with ⟨s, _, rfl⟩
  refine ⟨List.length_ofFn, fun v hv => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
  exact (s i).isLt

/-- Materialize a single critical factor `(S, Q)` on a coordinate subset `S ⊆ Fin sc.length` of a
duplicate-free in-range scope `sc` into a `MultiConstraint` satisfying `IsCriticalConstraint` with
an exact restriction-coordinate correspondence. -/
private theorem materialize_critical_factor {d m : ℕ} [NeZero m]
    {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a) (hpoly : I.HasPolymorphism d w)
    {sc : List ℕ} (hsc_nd : sc.Nodup) (hsc : ∀ x ∈ sc, x < I.numVars)
    (S : Set (Fin sc.length))
    (Q : Set (∀ i : S, I.domSet d sc[i.val.val]))
    (hQ : IsCriticalRel (fun i : S =>
      I.domWNUAlg d w hw_idem hpoly ⟨sc[i.val.val], hsc _ (List.getElem_mem i.val.isLt)⟩) Q) :
    ∃ (c' : MultiConstraint) (idx : Fin c'.scope.length → Fin sc.length),
      IsCriticalConstraint d I w hw_idem hpoly c' ∧
      (∀ j : Fin c'.scope.length, sc[(idx j).val] = c'.scope[j.val]) ∧
      ∀ t : ∀ i : Fin sc.length, I.domSet d sc[i.val],
        (fun i : S => ⟨(t i.val).val, (t i.val).property⟩) ∈ Q ↔
          (fun j => (t (idx j)).val) ∈ c'.relSet d := by
  classical
  let pos : List (Fin sc.length) := (List.finRange sc.length).filter fun i => decide (i ∈ S)
  have hpos_nd : pos.Nodup := (List.nodup_finRange sc.length).filter _
  have hpos_mem (i : Fin sc.length) : i ∈ pos ↔ i ∈ S := by
    simp only [pos, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  let sc' : List ℕ := pos.map fun i => sc[i.val]
  have hsc'_len : sc'.length = pos.length := List.length_map _
  have hsc'_nd : sc'.Nodup :=
    hpos_nd.map fun i j hij => Fin.ext (hsc_nd.getElem_inj_iff.mp hij)
  have hsc' : ∀ x ∈ sc', x < I.numVars := by
    rintro x hx; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact hsc _ (List.getElem_mem i.isLt)
  let idx : Fin sc'.length → Fin sc.length := fun j => pos[j.val]'(hsc'_len ▸ j.isLt)
  have hscope (j : Fin sc'.length) : sc[(idx j).val] = sc'[j.val] :=
    (List.getElem_map (f := fun i : Fin sc.length => sc[i.val])).symm
  let e : Fin sc'.length ≃ S := Equiv.ofBijective
    (fun j => ⟨idx j, (hpos_mem (idx j)).mp (List.getElem_mem (hsc'_len ▸ j.isLt))⟩)
    ⟨fun _ _ h => Fin.ext (hpos_nd.getElem_inj_iff.mp (congrArg Subtype.val h)), fun i => by
      obtain ⟨k, hk, hki⟩ := List.mem_iff_getElem.mp ((hpos_mem i.val).mpr i.property)
      exact ⟨⟨k, hsc'_len.symm ▸ hk⟩, Subtype.ext hki⟩⟩
  let g (j : Fin sc'.length) : I.domSet d sc'[j.val] ≃ I.domSet d sc[(e j).val.val] :=
    ⟨fun a => ⟨a.val, (hscope j).symm ▸ a.property⟩, fun a => ⟨a.val, hscope j ▸ a.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  let Φ := Equiv.piCongr (Z := fun i : S => I.domSet d sc[i.val.val]) e g
  obtain ⟨hrel, hdomRel, hwf⟩ := materializeConstraint_spec (I := I) (Φ ⁻¹' Q)
  have hcrit : IsCriticalRel (fun j : Fin sc'.length =>
      I.domWNUAlg d w hw_idem hpoly ⟨sc'[j.val], hsc' _ (List.getElem_mem j.isLt)⟩) (Φ ⁻¹' Q) :=
    hQ.preimage_piCongr e g fun _ _ f _ => by rcases f with ⟨rfl⟩; exact Subtype.ext rfl
  refine ⟨materializeConstraint d I sc' (Φ ⁻¹' Q), idx,
    ⟨hsc'_nd, hwf hsc', fun a ha => ?_, fun t ht => ?_, fun j a ha => ?_,
      fun _ => hdomRel.symm ▸ hcrit⟩, hscope, fun t => ?_⟩
  · choose hta haR using fun k => (hrel (a k)).mp (ha k)
    exact (hrel _).mpr ⟨_, hcrit.2.1.1 m (wnuOp m) (fun k j => ⟨a k j, hta k j⟩) haR⟩
  · exact ⟨((hrel t).mp ht).1, fun _ _ hj => congrArg t (Fin.ext (hsc'_nd.getElem_inj_iff.mp hj))⟩
  · obtain ⟨u, huR, huj⟩ := hcrit.1 j ⟨a, ha⟩
    exact ⟨fun l => (u l).val, (hrel _).mpr ⟨fun l => (u l).property, huR⟩,
      congrArg Subtype.val huj⟩
  · refine ⟨fun h => (hrel _).mpr ⟨fun j => (Φ.symm (fun i => t i.val) j).property, ?_⟩,
      fun h => ?_⟩
    · have hpt : Φ (fun j => ⟨(t (idx j)).val, (Φ.symm (fun i => t i.val) j).property⟩) =
          fun i : S => ⟨(t i.val).val, (t i.val).property⟩ := by
        simpa only [show (fun j => ⟨(t (idx j)).val, (Φ.symm (fun i => t i.val) j).property⟩) =
            Φ.symm (fun i => t i.val) from rfl] using Φ.apply_symm_apply (fun i => t i.val)
      exact Set.mem_preimage.mpr (hpt.symm ▸ h)
    · obtain ⟨htdom, htR⟩ := (hrel _).mp h
      have heq : (fun j => ⟨(t (idx j)).val, htdom j⟩) = Φ.symm (fun i => t i.val) :=
        funext fun _ => Subtype.ext rfl
      simpa only [heq, Set.mem_preimage, Φ.apply_symm_apply] using htR

/-- Decompose any subdirect `w`-invariant subalgebra `R` on a duplicate-free in-range scope `sc`
into finitely many `MultiConstraint`s satisfying `IsCriticalConstraint` whose conjunction equals
`R` on every domain-valid assignment. -/
private theorem exists_critical_decomp_of_domRelSet {d m : ℕ} [NeZero m]
    {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a) (hpoly : I.HasPolymorphism d w)
    {sc : List ℕ} (hsc_nd : sc.Nodup) (hsc : ∀ x ∈ sc, x < I.numVars)
    {R : Set (∀ i : Fin sc.length, I.domSet d sc[i.val])}
    (hR_sub : (IdemAlg.pi fun i : Fin sc.length =>
      I.domWNUAlg d w hw_idem hpoly ⟨sc[i.val], hsc _ (List.getElem_mem i.isLt)⟩).IsSubalg R)
    (hR_sd : IsSubdirectPi R) :
    ∃ ds : List MultiConstraint,
      (∀ c' ∈ ds,
        IsCriticalConstraint d I w hw_idem hpoly c' ∧
        ∃ idx : Fin c'.scope.length → Fin sc.length,
          (∀ j : Fin c'.scope.length, sc[(idx j).val] = c'.scope[j.val]) ∧
          ∀ t ∈ R, (fun j => (t (idx j)).val) ∈ c'.relSet d) ∧
      ∀ (σ : Fin I.numVars → Fin d) (hdom : ∀ x : Fin I.numVars, σ x ∈ I.domSet d x.val),
        (fun i : Fin sc.length =>
          ⟨σ ⟨sc[i.val], hsc _ (List.getElem_mem i.isLt)⟩, hdom _⟩) ∈ R ↔
        ∀ c' ∈ ds, ∀ hc' : ∀ x ∈ c'.scope, x < I.numVars,
          (fun j : Fin c'.scope.length =>
            σ ⟨c'.scope[j.val], hc' _ (List.getElem_mem j.isLt)⟩) ∈ c'.relSet d := by
  classical
  obtain ⟨n, S, Q, hQ_crit, hR_eq⟩ := exists_inter_isCriticalRel_of_isSubdirectPi _ hR_sub hR_sd
  choose c idx hcrit hscope hmem using fun k : Fin n =>
    materialize_critical_factor hw_idem hpoly hsc_nd hsc (S k) (Q k) (hQ_crit k)
  have hrel_eq (k : Fin n) (σ : Fin I.numVars → Fin d)
      (hc' : ∀ x ∈ (c k).scope, x < I.numVars) :
      (fun j : Fin (c k).scope.length =>
        σ ⟨sc[(idx k j).val], hsc _ (List.getElem_mem (idx k j).isLt)⟩) =
      fun j : Fin (c k).scope.length =>
        σ ⟨(c k).scope[j.val], hc' _ (List.getElem_mem j.isLt)⟩ :=
    funext fun j => congrArg σ (Fin.ext (hscope k j))
  refine ⟨List.ofFn c, ?_, fun σ hdom => ?_⟩
  · rintro _ hc'
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hc'
    refine ⟨hcrit k, idx k, hscope k, fun t ht => (hmem k t).mp ?_⟩
    rw [hR_eq] at ht
    exact ht k
  · let tσ : ∀ i : Fin sc.length, I.domSet d sc[i.val] :=
      fun i => ⟨σ ⟨sc[i.val], hsc _ (List.getElem_mem i.isLt)⟩, hdom _⟩
    refine ⟨fun ht c' hc' hc'_wf => ?_, fun h => ?_⟩
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hc'
      rw [hR_eq] at ht
      exact hrel_eq k σ hc'_wf ▸ (hmem k tσ).mp (ht k)
    · rw [hR_eq]
      intro k
      exact (hmem k tσ).mpr
        (hrel_eq k σ (hcrit k).wf.1 ▸ h (c k) (List.mem_ofFn.mpr ⟨k, rfl⟩) (hcrit k).wf.1)

/-- Deduplicate a single constraint `c ∈ I.constraints` of a well-formed, 1-consistent,
`w`-invariant instance `I` and decompose it into finitely many `IsCriticalConstraint` factors
implied by `c` whose conjunction implies `c` on every domain-valid assignment. -/
private theorem exists_dedup_critical_decomp {d m : ℕ} [NeZero m]
    {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (h1c : I.Is1Consistent d) (hpoly : I.HasPolymorphism d w)
    {c : MultiConstraint} (hc : c ∈ I.constraints) :
    ∃ ds : List MultiConstraint,
      (∀ c' ∈ ds,
        IsCriticalConstraint d I w hw_idem hpoly c' ∧
        ∃ idx : Fin c'.scope.length → Fin c.scope.length,
          (∀ j : Fin c'.scope.length, c.scope[(idx j).val] = c'.scope[j.val]) ∧
          ∀ t : Fin c.scope.length → Fin d, t ∈ c.relSet d → (t ∘ idx) ∈ c'.relSet d) ∧
      ∀ σ : Fin I.numVars → Fin d, (∀ x : Fin I.numVars, σ x ∈ I.domSet d x.val) →
        (∀ c' ∈ ds, ∀ hc' : ∀ x ∈ c'.scope, x < I.numVars,
          (fun j : Fin c'.scope.length =>
            σ ⟨c'.scope[j.val], hc' _ (List.getElem_mem j.isLt)⟩) ∈ c'.relSet d) →
        (fun i : Fin c.scope.length =>
          σ ⟨c.scope[i.val], (hwf.2.2 c hc).1 _ (List.getElem_mem i.isLt)⟩) ∈ c.relSet d := by
  let sc : List ℕ := c.scope.dedup
  have hsc : ∀ x ∈ sc, x < I.numVars := fun x hx => (hwf.2.2 c hc).1 x (List.mem_dedup.mp hx)
  let mapIdx {l₁ l₂ : List ℕ} (h : ∀ x ∈ l₁, x ∈ l₂) : Fin l₁.length → Fin l₂.length :=
    fun i => ⟨l₂.idxOf l₁[i.val], List.idxOf_lt_length_of_mem (h _ (List.getElem_mem i.isLt))⟩
  have hmapIdx {l₁ l₂ : List ℕ} (h : ∀ x ∈ l₁, x ∈ l₂) (i : Fin l₁.length) :
      l₂[(mapIdx h i).val] = l₁[i.val] := List.getElem_idxOf (mapIdx h i).isLt
  have hfwd_mem : ∀ x ∈ c.scope, x ∈ sc := fun _ => List.mem_dedup.mpr
  have hbwd_mem : ∀ x ∈ sc, x ∈ c.scope := fun _ => List.mem_dedup.mp
  let fwd := mapIdx hfwd_mem
  let bwd := mapIdx hbwd_mem
  let R : Set (∀ k : Fin sc.length, I.domSet d sc[k.val]) :=
    {t | (fun i : Fin c.scope.length => (t (fwd i)).val) ∈ c.relSet d}
  have hlift {t : Fin c.scope.length → Fin d} (ht : t ∈ c.relSet d) :
      ∃ u ∈ R, ∀ k : Fin sc.length, (u k).val = t (bwd k) := by
    refine ⟨fun k => ⟨t (bwd k), hmapIdx hbwd_mem k ▸ (h1c.1 c hc t ht).1 (bwd k)⟩,
      ?_, fun _ => rfl⟩
    have heq : (fun i : Fin c.scope.length => t (bwd (fwd i))) = t := funext fun i =>
      (h1c.1 c hc t ht).2 (bwd (fwd i)) i ((hmapIdx hbwd_mem (fwd i)).trans (hmapIdx hfwd_mem i))
    exact Set.mem_ofPred.mpr (Set.mem_of_eq_of_mem heq ht)
  have hR_sub : (IdemAlg.pi fun k : Fin sc.length =>
      I.domWNUAlg d w hw_idem hpoly ⟨sc[k.val], hsc _ (List.getElem_mem k.isLt)⟩).IsSubalg R := by
    rintro _ ⟨rfl⟩ x hx
    exact hpoly.2 c hc (fun l i => (x l (fwd i)).val) hx
  have hR_sd : IsSubdirectPi R := fun k a => by
    obtain ⟨t, ht, hta⟩ := h1c.2 c hc (bwd k) a.val ((hmapIdx hbwd_mem k).symm ▸ a.property)
    obtain ⟨u, huR, hu_val⟩ := hlift ht
    exact ⟨u, huR, Subtype.ext ((hu_val k).trans hta)⟩
  obtain ⟨ds, hds_prop, hds_iff⟩ :=
    exists_critical_decomp_of_domRelSet hw_idem hpoly (List.nodup_dedup c.scope) hsc hR_sub hR_sd
  refine ⟨ds, fun c' hc' => ?_, fun σ hdom hsat => ?_⟩
  · obtain ⟨hcrit, idx', hidx'_sc, hidx'_rel⟩ := hds_prop c' hc'
    refine ⟨hcrit, bwd ∘ idx', fun j => (hmapIdx hbwd_mem (idx' j)).trans (hidx'_sc j),
      fun t ht => ?_⟩
    obtain ⟨u, huR, hu_val⟩ := hlift ht
    exact (funext fun j => (hu_val (idx' j)).symm : t ∘ bwd ∘ idx' = _) ▸ hidx'_rel u huR
  · have heq : (fun i : Fin c.scope.length =>
        σ ⟨c.scope[i.val], (hwf.2.2 c hc).1 _ (List.getElem_mem i.isLt)⟩) =
        fun i : Fin c.scope.length =>
          σ ⟨sc[(fwd i).val], hsc _ (List.getElem_mem (fwd i).isLt)⟩ :=
      funext fun i => congrArg σ (Fin.ext (hmapIdx hfwd_mem i).symm)
    exact heq ▸ (hds_iff σ hdom).mpr hsat

/-- Build an initial valid critical weakening `cs₀` of `I` by flat-mapping
`exists_dedup_critical_decomp` across `I.constraints`. -/
private theorem exists_initial_critical_weakening {d m : ℕ} [NeZero m]
    {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (h1c : I.Is1Consistent d) (hpoly : I.HasPolymorphism d w)
    {U : Set (Fin I.numVars → Fin d)} (hunsat : I.solutionSet d ∩ U = ∅) :
    ∃ cs₀ : List MultiConstraint, IsValidCriticalList d I w hw_idem hpoly U cs₀ := by
  choose ds hds_crit hds_sat using fun c : {c // c ∈ I.constraints} =>
    exists_dedup_critical_decomp hw_idem hwf h1c hpoly c.property
  refine ⟨I.constraints.attach.flatMap ds, fun c' hc' => ?_, ⟨rfl, rfl, fun c' hc' => ?_⟩, ?_⟩
  · obtain ⟨c, _, hc'ds⟩ := List.mem_flatMap.mp hc'
    exact (hds_crit c c' hc'ds).1
  · obtain ⟨c, _, hc'ds⟩ := List.mem_flatMap.mp hc'
    exact ⟨c.val, c.property, (hds_crit c c' hc'ds).2⟩
  · ext σ
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨hdom, hsol⟩, hσU⟩
    refine Set.notMem_empty σ (hunsat ▸ ⟨⟨hdom, fun c hc => ?_⟩, hσU⟩)
    exact ⟨fun i => (hwf.2.2 c hc).1 _ (List.getElem_mem i.isLt),
      hds_sat ⟨c, hc⟩ σ hdom fun c' hc'ds _ =>
        (hsol c' (List.mem_flatMap.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, hc'ds⟩)).2⟩

/-! ### Internal violation-count multiset measure and strict replacement step -/

/-- Set of full domain assignments in `∀ x : Fin I.numVars, I.domSet d x.val` violating `c`. -/
private def violationSet (d : ℕ) (I : MultiSortedCSP) (c : MultiConstraint) :
    Set (∀ x : Fin I.numVars, I.domSet d x.val) :=
  {τ | ¬ ∃ hsc : ∀ i : Fin c.scope.length, c.scope[i.val] < I.numVars,
    (fun i => (τ ⟨c.scope[i.val], hsc i⟩).val) ∈ c.relSet d}

/-- Multiset of violation counts `(violationSet d I c).ncard` across a constraint list `cs`,
ordered by `Multiset.IsDershowitzMannaLT`. -/
private noncomputable def violationMultiset (d : ℕ) (I : MultiSortedCSP)
    (cs : List MultiConstraint) : Multiset ℕ :=
  ↑(cs.map fun c => (violationSet d I c).ncard)

/-- Extend a domain tuple `u` on a duplicate-free in-range scope `sc` to a full domain assignment
using a default full domain assignment `τ₀` outside `sc`. -/
private theorem exists_extend_domTuple {d : ℕ} {I : MultiSortedCSP}
    (τ₀ : ∀ x : Fin I.numVars, I.domSet d x.val)
    {sc : List ℕ} (hsc_nd : sc.Nodup) (hsc : ∀ x ∈ sc, x < I.numVars)
    (u : ∀ i : Fin sc.length, I.domSet d sc[i.val]) :
    ∃ τ : ∀ x : Fin I.numVars, I.domSet d x.val,
      ∀ i : Fin sc.length, τ ⟨sc[i.val], hsc _ (List.getElem_mem i.isLt)⟩ = u i := by
  classical
  refine ⟨fun x =>
    if h : ∃ j : Fin sc.length, sc[j.val] = x.val then
      ⟨(u (Classical.choose h)).val,
        Eq.mp (congrArg (fun k => (u (Classical.choose h)).val ∈ I.domSet d k)
          (Classical.choose_spec h)) (u (Classical.choose h)).property⟩
    else τ₀ x, fun i => ?_⟩
  have h : ∃ j : Fin sc.length, sc[j.val] = sc[i.val] := ⟨i, rfl⟩
  simp only [h, ↓reduceDIte]
  exact Subtype.ext (congrArg (fun k => (u k).val)
    (Fin.ext (hsc_nd.getElem_inj_iff.mp (Classical.choose_spec h))))

/-- If constraint `cs[k]` in a valid critical list `cs` can be strictly enlarged to a `w`-invariant
subalgebra `R'` without admitting any domain-valid assignment in `U` satisfying all other
constraints, decomposing `R'` into critical factors and replacing `cs[k]` yields a valid critical
list strictly smaller under `Multiset.IsDershowitzMannaLT` on `violationMultiset`. -/
private theorem exists_smaller_valid_critical_list {d m : ℕ} [NeZero m]
    {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a) (hpoly : I.HasPolymorphism d w)
    {U : Set (Fin I.numVars → Fin d)}
    (τ₀ : ∀ x : Fin I.numVars, I.domSet d x.val)
    {cs : List MultiConstraint} (hcs : IsValidCriticalList d I w hw_idem hpoly U cs)
    (k : Fin cs.length)
    {R' : Set (∀ i : Fin cs[k].scope.length, I.domSet d cs[k].scope[i.val])}
    (hR'_sub : (IdemAlg.pi fun i : Fin cs[k].scope.length =>
      I.domWNUAlg d w hw_idem hpoly
        ⟨cs[k].scope[i.val], (hcs.crit cs[k] (List.getElem_mem k.isLt)).wf.1 _
          (List.getElem_mem i.isLt)⟩).IsSubalg R')
    (hR'_ssub : cs[k].domRelSet d I ⊂ R')
    (hno : ¬ ∃ σ ∈ U, ∃ hdom : (∀ x : Fin I.numVars, σ x ∈ I.domSet d x.val),
      (∀ j : Fin cs.length, j ≠ k →
        (fun i : Fin cs[j].scope.length =>
          σ ⟨cs[j].scope[i.val],
            (hcs.crit cs[j] (List.getElem_mem j.isLt)).wf.1 _
              (List.getElem_mem i.isLt)⟩) ∈ cs[j].relSet d) ∧
      (fun i : Fin cs[k].scope.length =>
        ⟨σ ⟨cs[k].scope[i.val],
          (hcs.crit cs[k] (List.getElem_mem k.isLt)).wf.1 _
            (List.getElem_mem i.isLt)⟩, hdom _⟩) ∈ R') :
    ∃ cs' : List MultiConstraint,
      IsValidCriticalList d I w hw_idem hpoly U cs' ∧
      Multiset.IsDershowitzMannaLT (violationMultiset d I cs') (violationMultiset d I cs) := by
  classical
  have hc := hcs.crit cs[k] (List.getElem_mem k.isLt)
  have hR'_sd : IsSubdirectPi R' := fun i a => by
    obtain ⟨t, ht, hti⟩ := hc.subdirect i a.val a.property
    exact ⟨fun j => ⟨t j, (hc.dom_and_agree t ht).1 j⟩, hR'_ssub.subset ht, Subtype.ext hti⟩
  obtain ⟨ds, hds_spec, hds_iff⟩ :=
    exists_critical_decomp_of_domRelSet hw_idem hpoly hc.nodup hc.wf.1 hR'_sub hR'_sd
  let rest := cs.eraseIdx k.val
  have hrest_mem : ∀ {c'}, c' ∈ rest → c' ∈ cs := List.mem_of_mem_eraseIdx
  have hweak' : (⟨I.numVars, I.domains, ds ++ rest⟩ : MultiSortedCSP).IsWeakeningOf d I := by
    refine ⟨rfl, rfl, fun c' hc' => (List.mem_append.mp hc').elim (fun hds => ?_)
      fun hr => hcs.weak.2.2 c' (hrest_mem hr)⟩
    obtain ⟨_, idx₁, hsc₁, hrel₁⟩ := hds_spec c' hds
    obtain ⟨c₀, hc₀, idx₀, hsc₀, hrel₀⟩ := hcs.weak.2.2 cs[k] (List.getElem_mem k.isLt)
    exact ⟨c₀, hc₀, idx₀ ∘ idx₁, fun j => (hsc₀ (idx₁ j)).trans (hsc₁ j), fun t ht =>
      hrel₁ (fun i => ⟨(t ∘ idx₀) i, (hc.dom_and_agree _ (hrel₀ t ht)).1 i⟩)
        (hR'_ssub.subset (hrel₀ t ht))⟩
  have hdisj' : (⟨I.numVars, I.domains, ds ++ rest⟩ : MultiSortedCSP).solutionSet d ∩ U = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun σ ⟨⟨hdom, hsol⟩, hσU⟩ =>
      hno ⟨σ, hσU, hdom, fun j hjk => (hsol cs[j] (List.mem_append_right ds <|
          List.mem_eraseIdx_iff_getElem?.mpr
            ⟨j.val, Fin.val_ne_of_ne hjk, List.getElem?_eq_getElem j.isLt⟩)).2,
        (hds_iff σ hdom).mpr fun c' hc' _ => (hsol c' (List.mem_append_left rest hc')).2⟩
  refine ⟨ds ++ rest, ⟨fun c' hc' => (List.mem_append.mp hc').elim (fun h => (hds_spec c' h).1)
      fun h => hcs.crit c' (hrest_mem h), hweak', hdisj'⟩, ?_⟩
  let f (c : MultiConstraint) : ℕ := (violationSet d I c).ncard
  refine ⟨↑(rest.map f), ↑(ds.map f), {f cs[k]}, Multiset.singleton_ne_zero _, ?_, ?_,
    fun y hy => ?_⟩
  · simp only [violationMultiset, List.map_append, ← Multiset.coe_add]
    exact add_comm _ _
  · rw [violationMultiset, add_comm, Multiset.singleton_add, Multiset.cons_coe, ← List.map_cons]
    exact Multiset.coe_eq_coe.mpr ((List.getElem_cons_eraseIdx_perm k.isLt).map f).symm
  · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hy)
    have hsat_of_R' (τ : ∀ x : Fin I.numVars, I.domSet d x.val)
        (hR : (fun i : Fin cs[k].scope.length =>
          ⟨(τ ⟨cs[k].scope[i.val], hc.wf.1 _ (List.getElem_mem i.isLt)⟩).val,
            (τ _).property⟩) ∈ R') :
        τ ∉ violationSet d I c' := fun h =>
      h ⟨fun j => (hds_spec c' hc').1.wf.1 _ (List.getElem_mem j.isLt),
        (hds_iff (fun x => (τ x).val) (fun x => (τ x).property)).mp hR c' hc' _⟩
    refine ⟨f cs[k], Multiset.mem_singleton_self _, Set.ncard_lt_ncard
      ⟨fun τ hτ ⟨_, hrel⟩ => hsat_of_R' τ (hR'_ssub.subset hrel) hτ, fun hsub => ?_⟩⟩
    obtain ⟨u, huR', hu_not⟩ := Set.exists_of_ssubset hR'_ssub
    obtain ⟨τ, hτu⟩ := exists_extend_domTuple τ₀ hc.nodup hc.wf.1 u
    exact hsat_of_R' τ (by simpa only [hτu, Subtype.coe_eta] using huR')
      (hsub fun ⟨_, hrel⟩ => hu_not (by simpa only [MultiConstraint.domRelSet,
        Set.mem_ofPred_eq, hτu] using hrel))

end Cslib.Complexity.FinCSP

/-! ### Public headline theorems -/

public section

namespace Cslib.Complexity.FinCSP

/-- Structural and semantic properties of constraint weakenings `J.IsWeakeningOf d I`: identical
variable domains, solution-set pullback along `Fin.cast hw.1`, path lifting with `pathRel`
inclusion, cycle-consistency preservation under 1-consistency of `J`, `isLocallyNonempty`
preservation when `I.WellFormed d`, and scope inclusion plus arity upper bounds for every
duplicate-free constraint of `J`. -/
theorem MultiSortedCSP.isWeakeningOf_spec {d : ℕ} {J I : MultiSortedCSP}
    (hw : J.IsWeakeningOf d I) :
    (∀ x : ℕ, J.domSet d x = I.domSet d x) ∧
    (∀ σ ∈ I.solutionSet d, (σ ∘ Fin.cast hw.1) ∈ J.solutionSet d) ∧
    (∀ {x y : ℕ} {p : List PathStep}, J.IsPath x y p →
      ∃ p₀, I.IsPath x y p₀ ∧ pathRel d p₀ ⊆ pathRel d p) ∧
    (J.Is1Consistent d → I.IsCycleConsistent d → J.IsCycleConsistent d) ∧
    (I.WellFormed d → I.isLocallyNonempty = true → J.isLocallyNonempty = true) ∧
    (∀ c ∈ J.constraints, c.scope.Nodup →
      ∃ c₀ ∈ I.constraints, (∀ x ∈ c.scope, x ∈ c₀.scope) ∧ c.scope.length ≤ c₀.scope.length) := by
  have hdom : ∀ x : ℕ, J.domSet d x = I.domSet d x := fun x => by
    simp only [MultiSortedCSP.domSet, hw.2.1]
  refine ⟨hdom, fun σ hσ => ?_, fun hp => lift_path_of_isWeakeningOf hw hp,
    fun hJ1c hIcyc => ?_, fun hIwf hIloc => ?_, fun c hc hnd => ?_⟩
  · refine ⟨fun x => hdom x.val ▸ hσ.1 (Fin.cast hw.1 x), fun c hc => ?_⟩
    obtain ⟨c₀, hc₀, idx, hsc, hrel⟩ := hw.2.2 c hc
    obtain ⟨hsc₀, ht₀⟩ := hσ.2 c₀ hc₀
    have hscope : ∀ i : Fin c.scope.length, c.scope[i.val] < J.numVars := fun i =>
      hw.1.symm ▸ (hsc i ▸ hsc₀ (idx i))
    refine ⟨hscope, ?_⟩
    have heq : (fun i : Fin c.scope.length => (σ ∘ Fin.cast hw.1) ⟨c.scope[i.val], hscope i⟩) =
        (fun j : Fin c₀.scope.length => σ ⟨c₀.scope[j.val], hsc₀ j⟩) ∘ idx := by
      funext i
      exact congrArg σ (Fin.ext (hsc i).symm)
    exact heq ▸ hrel _ ht₀
  · refine ⟨hJ1c, fun x hx a ha p hp => ?_⟩
    obtain ⟨p₀, hp₀, hsub⟩ := lift_path_of_isWeakeningOf hw hp
    exact hsub (hIcyc.2 x (hw.1 ▸ hx) a (hdom x ▸ ha) p₀ hp₀)
  · simp only [MultiSortedCSP.isLocallyNonempty, Bool.and_eq_true, List.all_eq_true,
      Bool.not_eq_true', List.isEmpty_eq_false_iff] at hIloc ⊢
    refine ⟨hw.2.1 ▸ hIloc.1, fun c hc => ?_⟩
    obtain ⟨c₀, hc₀, idx, _, hrel⟩ := hw.2.2 c hc
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ (hIloc.2 c₀ hc₀)
    obtain ⟨t, ht, _⟩ := MultiConstraint.exists_relSet_of_mem_tuples (hIwf.2.2 c₀ hc₀) hl
    exact List.ne_nil_of_mem (hrel t ht)
  · obtain ⟨c₀, hc₀, idx, hsc, _⟩ := hw.2.2 c hc
    refine ⟨c₀, hc₀, fun x hx => ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      exact hsc ⟨i, hi⟩ ▸ List.getElem_mem (idx ⟨i, hi⟩).isLt
    · have hinj : Function.Injective idx := fun i₁ i₂ heq =>
        Fin.ext (hnd.getElem_inj_iff.mp
          ((hsc i₁).symm.trans
            ((congrArg (fun j : Fin c₀.scope.length => c₀.scope[j.val]) heq).trans (hsc i₂))))
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective idx hinj

/-- Every well-formed, 1-consistent `MultiSortedCSP` invariant under an idempotent `m`-ary
operation `w` (`[NeZero m]`) with `I.solutionSet d ∩ U = ∅` admits a well-formed, `w`-invariant,
1-consistent weakening `J = ⟨I.numVars, I.domains, cs⟩` (preserving cycle-consistency and local
nonemptiness, with every constraint having scope length `≥ 2` when `I.isLocallyNonempty = true`)
that is crucial for `U`. -/
theorem MultiSortedCSP.exists_crucial_weakening {d m : ℕ} [NeZero m]
    (I : MultiSortedCSP) (w : (Fin m → Fin d) → Fin d)
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (h1c : I.Is1Consistent d) (hpoly : I.HasPolymorphism d w)
    (U : Set (Fin I.numVars → Fin d)) (hunsat : I.solutionSet d ∩ U = ∅) :
    ∃ cs : List MultiConstraint,
      let J : MultiSortedCSP := ⟨I.numVars, I.domains, cs⟩
      ∃ (hJwf : J.WellFormed d) (hJpoly : J.HasPolymorphism d w),
        J.IsWeakeningOf d I ∧
        J.Is1Consistent d ∧
        (I.IsCycleConsistent d → J.IsCycleConsistent d) ∧
        (I.isLocallyNonempty = true →
          J.isLocallyNonempty = true ∧ ∀ c ∈ J.constraints, 2 ≤ c.scope.length) ∧
        J.IsCrucialFor d w hw_idem hJwf hJpoly U := by
  by_cases hU : ∃ σ ∈ U, ∀ x : Fin I.numVars, σ x ∈ I.domSet d x.val
  · obtain ⟨σ₀, hσ₀U, hdom₀⟩ := hU
    let τ₀ : ∀ x : Fin I.numVars, I.domSet d x.val := fun x => ⟨σ₀ x, hdom₀ x⟩
    obtain ⟨cs₀, hcs₀⟩ := exists_initial_critical_weakening hw_idem hwf h1c hpoly hunsat
    have hwf_dm : WellFounded (InvImage Multiset.IsDershowitzMannaLT (violationMultiset d I)) :=
      InvImage.wf _ Multiset.wellFounded_isDershowitzMannaLT
    obtain ⟨cs, hcs, hmin⟩ := hwf_dm.has_min
      {cs | IsValidCriticalList d I w hw_idem hpoly U cs} ⟨cs₀, hcs₀⟩
    let J : MultiSortedCSP := ⟨I.numVars, I.domains, cs⟩
    have hJwf : J.WellFormed d := ⟨hwf.1, hwf.2.1, fun c hc => (hcs.crit c hc).wf⟩
    have hJpoly : J.HasPolymorphism d w := ⟨hpoly.1, fun c hc => (hcs.crit c hc).poly⟩
    have hJ1c : J.Is1Consistent d :=
      ⟨fun c hc => (hcs.crit c hc).dom_and_agree, fun c hc => (hcs.crit c hc).subdirect⟩
    refine ⟨cs, hJwf, hJpoly, hcs.weak, hJ1c,
      fun hIcyc => (MultiSortedCSP.isWeakeningOf_spec hcs.weak).2.2.2.1 hJ1c hIcyc,
      fun hIloc => ?_, hcs.disj, fun k => ?_⟩
    · have hJloc : J.isLocallyNonempty = true :=
        (MultiSortedCSP.isWeakeningOf_spec hcs.weak).2.2.2.2.1 hwf hIloc
      refine ⟨hJloc, fun c hc => ?_⟩
      obtain ⟨t, ht⟩ := ((MultiSortedCSP.isLocallyNonempty_iff hJwf).mp hJloc).2 c hc
      have hcrit := (hcs.crit c hc).critical (hJwf.2.2 c hc).1
      simpa only [Fintype.card_fin] using hcrit.1.two_le_card hcrit.2.1.2.1 fun _ =>
        ⟨isEmptyElim, Set.mem_ofPred.mpr (Set.mem_of_eq_of_mem (funext isEmptyElim) ht)⟩
    · have hk := hcs.crit cs[k] (List.getElem_mem k.isLt)
      refine ⟨hk.nodup, hk.critical hk.wf.1, fun R' hR'_sub hR'_ssub => ?_⟩
      by_contra hno
      obtain ⟨cs', hcs', hlt⟩ :=
        exists_smaller_valid_critical_list hw_idem hpoly τ₀ hcs k hR'_sub hR'_ssub hno
      exact hmin cs' hcs' hlt
  · let J : MultiSortedCSP := ⟨I.numVars, I.domains, []⟩
    have hnil {c : MultiConstraint} {P : Prop} (h : c ∈ J.constraints) : P := nomatch h
    have hweak : J.IsWeakeningOf d I := ⟨rfl, rfl, fun _ => hnil⟩
    have hJ1c : J.Is1Consistent d := ⟨fun _ => hnil, fun _ => hnil⟩
    refine ⟨[], ⟨hwf.1, hwf.2.1, fun _ => hnil⟩, ⟨hpoly.1, fun _ => hnil⟩,
      hweak, hJ1c,
      fun hIcyc => (MultiSortedCSP.isWeakeningOf_spec hweak).2.2.2.1 hJ1c hIcyc,
      fun hIloc => ⟨(MultiSortedCSP.isWeakeningOf_spec hweak).2.2.2.2.1 hwf hIloc, fun _ => hnil⟩,
      Set.eq_empty_iff_forall_notMem.mpr fun σ ⟨⟨hdom, _⟩, hσU⟩ => hU ⟨σ, hσU, hdom⟩,
      fun k => k.elim0⟩

/-- Every crucial instance `J` has duplicate-free `J.constraints`, every constraint with nonempty
`c.relSet d` satisfies `2 ≤ c.scope.length`, and every constraint admits a unique least strictly
larger `w`-invariant subalgebra `Rstar` realized by a domain-valid assignment `σ ∈ U` satisfying
all other constraints while violating `c`. -/
theorem MultiSortedCSP.crucial_uniqueCover_spec {d m : ℕ} [NeZero m]
    {J : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {hwf : J.WellFormed d} {hpoly : J.HasPolymorphism d w}
    {U : Set (Fin J.numVars → Fin d)}
    (hcruc : J.IsCrucialFor d w hw_idem hwf hpoly U) :
    J.constraints.Nodup ∧
    ∀ k : Fin J.constraints.length,
      let c := J.constraints[k]
      let hc : ∀ x ∈ c.scope, x < J.numVars := (hwf.2.2 c (List.getElem_mem k.isLt)).1
      let A : ∀ i : Fin c.scope.length,
          Cslib.Logic.Polymorphism.IdemAlg (Cslib.Logic.Polymorphism.IdemAlg.wnuSig m)
            (J.domSet d c.scope[i.val]) :=
        fun i => J.domWNUAlg d w hw_idem hpoly ⟨c.scope[i.val], hc _ (List.getElem_mem i.isLt)⟩
      ((c.relSet d).Nonempty → 2 ≤ c.scope.length) ∧
      ∃ Rstar : Set (∀ i : Fin c.scope.length, J.domSet d c.scope[i.val]),
        ((Cslib.Logic.Polymorphism.IdemAlg.pi A).IsSubalg Rstar ∧
          c.domRelSet d J ⊂ Rstar ∧
          ∀ R' : Set (∀ i : Fin c.scope.length, J.domSet d c.scope[i.val]),
            (Cslib.Logic.Polymorphism.IdemAlg.pi A).IsSubalg R' →
            c.domRelSet d J ⊂ R' → Rstar ⊆ R') ∧
        ∃ σ ∈ U, ∃ hdom : (∀ x : Fin J.numVars, σ x ∈ J.domSet d x.val),
          (∀ j : Fin J.constraints.length, j ≠ k →
            (fun i : Fin J.constraints[j].scope.length =>
              σ ⟨J.constraints[j].scope[i.val],
                (hwf.2.2 J.constraints[j] (List.getElem_mem j.isLt)).1 _
                  (List.getElem_mem i.isLt)⟩) ∈ J.constraints[j].relSet d) ∧
          (fun i : Fin c.scope.length =>
            ⟨σ ⟨c.scope[i.val], hc _ (List.getElem_mem i.isLt)⟩, hdom _⟩) ∈ Rstar ∧
          (fun i : Fin c.scope.length =>
            ⟨σ ⟨c.scope[i.val], hc _ (List.getElem_mem i.isLt)⟩, hdom _⟩) ∉ c.domRelSet d J := by
  have hsol_false {σ} (hσU : σ ∈ U) (hdom : ∀ x : Fin J.numVars, σ x ∈ J.domSet d x.val)
      (hall : ∀ j : Fin J.constraints.length,
        (fun i : Fin J.constraints[j].scope.length =>
          σ ⟨J.constraints[j].scope[i.val],
            (hwf.2.2 J.constraints[j] (List.getElem_mem j.isLt)).1 _
              (List.getElem_mem i.isLt)⟩) ∈ J.constraints[j].relSet d) : False :=
    Set.notMem_empty σ <| hcruc.1 ▸ ⟨⟨hdom, fun c' hc' =>
      let ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hc'
      hjeq ▸ ⟨_, hall ⟨j, hj⟩⟩⟩, hσU⟩
  refine ⟨List.nodup_iff_injective_getElem.mpr fun k₁ k₂ hk => by_contra fun hne => ?_,
    fun k => ?_⟩
  · obtain ⟨_, hcrit, hdrop⟩ := hcruc.2 k₁
    obtain ⟨σ, hσU, hdom, hrest, _⟩ :=
      hdrop Set.univ (Cslib.Logic.Polymorphism.IdemAlg.isSubalg_univ _)
        (Set.ssubset_univ_iff.mpr hcrit.2.1.2.1)
    have hkeq : J.constraints[k₁] = J.constraints[k₂] := hk
    have hsat_congr : ∀ {c₁ c₂ : MultiConstraint} (_ : c₁ = c₂)
        (h₁ : ∀ x ∈ c₁.scope, x < J.numVars) (h₂ : ∀ x ∈ c₂.scope, x < J.numVars),
        (fun i : Fin c₂.scope.length => σ ⟨c₂.scope[i.val], h₂ _ (List.getElem_mem i.isLt)⟩) ∈
          c₂.relSet d →
        (fun i : Fin c₁.scope.length => σ ⟨c₁.scope[i.val], h₁ _ (List.getElem_mem i.isLt)⟩) ∈
          c₁.relSet d := by
      rintro c _ rfl _ _ h; exact h
    exact hsol_false hσU hdom fun j =>
      if hjk : j = k₁ then
        hsat_congr (hjk ▸ hkeq) _ (hwf.2.2 _ (List.getElem_mem k₂.isLt)).1 (hrest k₂ (Ne.symm hne))
      else hrest j hjk
  · intro c hc A
    obtain ⟨_, hcrit, hdrop⟩ := hcruc.2 k
    obtain ⟨hsub, hss, hmin⟩ := hcrit.2.1.uniqueCover_spec
    obtain ⟨σ, hσU, hdom, hrest, hRstar⟩ := hdrop _ hsub hss
    refine ⟨fun ⟨t, ht⟩ => by
        simpa only [Fintype.card_fin] using hcrit.1.two_le_card hcrit.2.1.2.1 fun _ =>
          ⟨isEmptyElim, Set.mem_ofPred.mpr (Set.mem_of_eq_of_mem (funext isEmptyElim) ht)⟩,
      _, ⟨hsub, hss, hmin⟩, σ, hσU, hdom, hrest, hRstar, fun hmem =>
        hsol_false hσU hdom fun j => if hjk : j = k then hjk ▸ hmem else hrest j hjk⟩

end Cslib.Complexity.FinCSP

end

/-! ### Non-vacuity and boundary witnesses -/

namespace Cslib.Complexity.FinCSP

/-- Certify full `{0, 1}` domains, `WellFormed 2`, and `Is1Consistent 2` for a `MultiSortedCSP`
from finite list-level conditions discharged by `decide`. -/
private theorem fullFin2_wf_and_is1Consistent (I : MultiSortedCSP)
    (hlen : I.domains.length = I.numVars)
    (hdom : ∀ dom ∈ I.domains, dom = [0, 1])
    (hcon : ∀ c ∈ I.constraints, (∀ x ∈ c.scope, x < I.numVars) ∧
      ∀ t ∈ c.tuples, t.length = c.scope.length ∧ ∀ v ∈ t, v < 2)
    (hagree : ∀ c ∈ I.constraints, ∀ l ∈ c.tuples,
      ∀ i j : Fin c.scope.length, c.scope[i.val] = c.scope[j.val] →
        l.getD i.val 0 = l.getD j.val 0)
    (hsupp : ∀ c ∈ I.constraints, ∀ i : Fin c.scope.length, ∀ a : Fin 2,
      ∃ l ∈ c.tuples, l.getD i.val 2 = a.val) :
    (∀ {x}, x < I.numVars → ∀ a : Fin 2, a ∈ I.domSet 2 x) ∧
      I.WellFormed 2 ∧ I.Is1Consistent 2 := by
  have hwf : I.WellFormed 2 := ⟨hlen, fun dom hd v hv => by
    rw [hdom dom hd] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    omega, hcon⟩
  have hfull : ∀ {x}, x < I.numVars → ∀ a : Fin 2, a ∈ I.domSet 2 x := by
    intro x hx a
    rw [MultiSortedCSP.mem_domSet_iff_of_lt (hlen.symm ▸ hx),
      hdom _ (List.getElem_mem (hlen.symm ▸ hx))]
    fin_cases a <;> decide
  refine ⟨hfull, hwf, fun c hc t ht =>
    ⟨fun i => hfull ((hcon c hc).1 _ (List.getElem_mem i.isLt)) _,
      fun i j hij => Fin.ext ?_⟩, fun c hc i a _ => ?_⟩
  · have h := hagree c hc _ ht i j hij
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      List.getElem?_ofFn] at h
    simpa only [i.isLt, j.isLt, ↓reduceDIte, Option.getD_some] using h
  · obtain ⟨l, hl, hla⟩ := hsupp c hc i a
    obtain ⟨t, ht, hof⟩ := MultiConstraint.exists_relSet_of_mem_tuples (hcon c hc) hl
    refine ⟨t, ht, Fin.ext ?_⟩
    rw [← hof, List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hla
    simpa only [i.isLt, ↓reduceDIte, Option.getD_some] using hla

/-- A full-domain `Fin 2` constraint list whose solutions are disjoint from `U` is nonempty
whenever `U` contains the all-zero assignment. -/
private theorem fullFin2_ne_nil_of_zero_mem {I : MultiSortedCSP}
    {U : Set (Fin I.numVars → Fin 2)} {cs : List MultiConstraint}
    (hdom : ∀ {x}, x < I.numVars → ∀ a : Fin 2, a ∈ I.domSet 2 x)
    (hzero : (fun _ : Fin I.numVars => (0 : Fin 2)) ∈ U)
    (hempty : (⟨I.numVars, I.domains, cs⟩ : MultiSortedCSP).solutionSet 2 ∩ U = ∅) :
    cs ≠ [] := by
  rintro rfl
  exact Set.notMem_empty (fun _ : Fin I.numVars => (0 : Fin 2))
    (hempty ▸ ⟨⟨fun x => hdom x.isLt 0, fun _ h => nomatch h⟩, hzero⟩)

/-- Non-vacuity witness: an unsatisfiable 2-coloring triangle (`x₀ ≠ x₁`, `x₁ ≠ x₂`, `x₂ ≠ x₀`)
over `Fin 2` invariant under Boolean majority yields (for `U = Set.univ`) a nonempty crucial
critical weakening with `Nodup` constraints of arity `2`. -/
private example :
    let neq := [[0, 1], [1, 0]]
    let I : MultiSortedCSP :=
      ⟨3, [[0, 1], [0, 1], [0, 1]], [⟨[0, 1], neq⟩, ⟨[1, 2], neq⟩, ⟨[2, 0], neq⟩]⟩
    let maj : (Fin 3 → Fin 2) → Fin 2 := fun a => if a 0 = a 1 then a 0 else a 2
    ∃ cs : List MultiConstraint,
      let J : MultiSortedCSP := ⟨I.numVars, I.domains, cs⟩
      ∃ (hJwf : J.WellFormed 2) (hJpoly : J.HasPolymorphism 2 maj),
        cs ≠ [] ∧ cs.Nodup ∧ (∀ c ∈ cs, c.scope.length = 2) ∧
        J.IsCrucialFor 2 maj (fun _ => ite_eq_left rfl) hJwf hJpoly Set.univ := by
  intro neq I maj
  have hmem3 : ∀ {c : MultiConstraint}, c ∈ I.constraints →
      c = ⟨[0, 1], neq⟩ ∨ c = ⟨[1, 2], neq⟩ ∨ c = ⟨[2, 0], neq⟩ := fun hc => by
    simpa only [I, List.mem_cons, List.not_mem_nil, or_false] using hc
  have hneq : ∀ {u v : Fin 2}, [u.val, v.val] ∈ neq ↔ u ≠ v := fun {u v} => by
    fin_cases u <;> fin_cases v <;> decide
  obtain ⟨hdom2, hwf, h1c⟩ :=
    fullFin2_wf_and_is1Consistent I rfl (by decide) (by decide) (by decide) (by decide)
  have hpoly : I.HasPolymorphism 2 maj := by
    have hmaj (x y : Fin 3 → Fin 2) (h : ∀ k, x k ≠ y k) : maj x ≠ maj y := by
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      dsimp only [maj]
      split_ifs <;> omega
    refine ⟨fun _ hx _ _ => hdom2 hx _, fun c hc a ha => ?_⟩
    rcases hmem3 hc with rfl | rfl | rfl <;>
      exact hneq.mpr (hmaj (fun k => a k 0) (fun k => a k 1) fun k => hneq.mp (ha k))
  have hunsat : I.solutionSet 2 ∩ Set.univ = ∅ := by
    ext σ
    simp only [Set.inter_univ, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, hcs⟩
    have e01 : σ 0 ≠ σ 1 := hneq.mp (hcs ⟨[0, 1], neq⟩ (by simp [I])).2
    have e12 : σ 1 ≠ σ 2 := hneq.mp (hcs ⟨[1, 2], neq⟩ (by simp [I])).2
    have e20 : σ 2 ≠ σ 0 := hneq.mp (hcs ⟨[2, 0], neq⟩ (by simp [I])).2
    omega
  obtain ⟨cs, hJwf, hJpoly, hw, _, _, hloc, hcruc⟩ :=
    I.exists_crucial_weakening maj (fun _ => ite_eq_left rfl) hwf h1c hpoly Set.univ hunsat
  refine ⟨cs, hJwf, hJpoly, fullFin2_ne_nil_of_zero_mem hdom2 trivial hcruc.1,
    (MultiSortedCSP.crucial_uniqueCover_spec hcruc).1, fun c hc => ?_, hcruc⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
  obtain ⟨c₀, hc₀, _, hle⟩ := (MultiSortedCSP.isWeakeningOf_spec hw).2.2.2.2.2 _
    (List.getElem_mem hk) (hcruc.2 ⟨k, hk⟩).1
  rcases hmem3 hc₀ with rfl | rfl | rfl <;>
    exact le_antisymm hle ((hloc rfl).2 _ (List.getElem_mem hk))

/-- Non-vacuity witness: repeated-scope constraint `[0, 0, 1]` deduplicates into duplicate-free
binary critical constraints on `{0, 1}` when paired with `x₀ = x₁`. -/
private example :
    let I : MultiSortedCSP := ⟨2, [[0, 1], [0, 1]],
      [⟨[0, 0, 1], [[0, 0, 1], [1, 1, 0]]⟩, ⟨[0, 1], [[0, 0], [1, 1]]⟩]⟩
    let p0 : (Fin 1 → Fin 2) → Fin 2 := fun a => a 0
    ∃ cs : List MultiConstraint,
      let J : MultiSortedCSP := ⟨I.numVars, I.domains, cs⟩
      ∃ (hJwf : J.WellFormed 2) (hJpoly : J.HasPolymorphism 2 p0),
        cs ≠ [] ∧ (∀ c ∈ cs, c.scope.Nodup ∧ 2 ≤ c.scope.length) ∧
        J.IsCrucialFor 2 p0 (fun _ => rfl) hJwf hJpoly Set.univ := by
  intro I p0
  obtain ⟨hdom2, hwf, h1c⟩ :=
    fullFin2_wf_and_is1Consistent I rfl (by decide) (by decide) (by decide) (by decide)
  have hpoly : I.HasPolymorphism 2 p0 := ⟨fun _ _ _ ha => ha 0, fun _ _ _ ha => ha 0⟩
  have hunsat : I.solutionSet 2 ∩ Set.univ = ∅ := by
    ext σ
    simp only [Set.inter_univ, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, hcs⟩
    have h1 : [(σ 0).val, (σ 0).val, (σ 1).val] ∈ [[0, 0, 1], [1, 1, 0]] :=
      (hcs ⟨[0, 0, 1], [[0, 0, 1], [1, 1, 0]]⟩ (by simp [I])).2
    have h2 : [(σ 0).val, (σ 1).val] ∈ [[0, 0], [1, 1]] :=
      (hcs ⟨[0, 1], [[0, 0], [1, 1]]⟩ (by simp [I])).2
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.cons.injEq, and_true] at h1 h2
    omega
  obtain ⟨cs, hJwf, hJpoly, _, _, _, hloc, hcruc⟩ :=
    I.exists_crucial_weakening p0 (fun _ => rfl) hwf h1c hpoly Set.univ hunsat
  refine ⟨cs, hJwf, hJpoly, fullFin2_ne_nil_of_zero_mem hdom2 trivial hcruc.1,
    fun c hc => ?_, hcruc⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
  exact ⟨(hcruc.2 ⟨k, hk⟩).1, (hloc rfl).2 _ (List.getElem_mem hk)⟩

/-- Non-vacuity witness for a proper subdomain restriction `U = {σ | σ 0 ∈ ({0} : Set (Fin 2))}`:
`x₀ = x₁ ∧ (x₀ ∨ x₁)` is globally satisfiable (by `(1, 1)`), 1-consistent, and disjoint from `U`,
yielding a nonempty crucial critical weakening for `U`. -/
private example :
    let I : MultiSortedCSP := ⟨2, [[0, 1], [0, 1]],
      [⟨[0, 1], [[0, 0], [1, 1]]⟩, ⟨[0, 1], [[0, 1], [1, 0], [1, 1]]⟩]⟩
    let p0 : (Fin 1 → Fin 2) → Fin 2 := fun a => a 0
    let U : Set (Fin 2 → Fin 2) := {σ | σ 0 ∈ ({0} : Set (Fin 2))}
    (fun _ => (1 : Fin 2)) ∈ I.solutionSet 2 ∧
    ∃ cs : List MultiConstraint,
      let J : MultiSortedCSP := ⟨I.numVars, I.domains, cs⟩
      ∃ (hJwf : J.WellFormed 2) (hJpoly : J.HasPolymorphism 2 p0),
        cs ≠ [] ∧ J.IsCrucialFor 2 p0 (fun _ => rfl) hJwf hJpoly U := by
  intro I p0 U
  obtain ⟨hdom2, hwf, h1c⟩ :=
    fullFin2_wf_and_is1Consistent I rfl (by decide) (by decide) (by decide) (by decide)
  refine ⟨⟨fun x => hdom2 x.isLt 1, fun c hc => ?_⟩, ?_⟩
  · refine ⟨fun i => (hwf.2.2 c hc).1 _ (List.getElem_mem i.isLt), ?_⟩
    simp only [I, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp [MultiConstraint.relSet]
  · have hpoly : I.HasPolymorphism 2 p0 := ⟨fun _ _ _ ha => ha 0, fun _ _ _ ha => ha 0⟩
    have hunsat : I.solutionSet 2 ∩ U = ∅ := by
      ext σ
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, hcs⟩, h0⟩
      have h0' : (σ 0).val = 0 := congrArg Fin.val h0
      have heq : [(σ 0).val, (σ 1).val] ∈ [[0, 0], [1, 1]] :=
        (hcs ⟨[0, 1], [[0, 0], [1, 1]]⟩ (by simp [I])).2
      have hor : [(σ 0).val, (σ 1).val] ∈ [[0, 1], [1, 0], [1, 1]] :=
        (hcs ⟨[0, 1], [[0, 1], [1, 0], [1, 1]]⟩ (by simp [I])).2
      simp only [List.mem_cons, List.not_mem_nil, or_false, List.cons.injEq, and_true] at heq hor
      omega
    obtain ⟨cs, hJwf, hJpoly, _, _, _, _, hcruc⟩ :=
      I.exists_crucial_weakening p0 (fun _ => rfl) hwf h1c hpoly U hunsat
    exact ⟨cs, hJwf, hJpoly, fullFin2_ne_nil_of_zero_mem hdom2 rfl hcruc.1, hcruc⟩

/-- Boundary witness: for `U = ∅`, the empty constraint list `cs = []` is crucial. -/
private example :
    let J : MultiSortedCSP := ⟨1, [[0, 1]], []⟩
    let p0 : (Fin 1 → Fin 2) → Fin 2 := fun a => a 0
    J.IsCrucialFor 2 p0 (fun _ => rfl) ⟨rfl, by decide, fun _ h => nomatch h⟩
      ⟨fun _ _ _ ha => ha 0, fun _ h => nomatch h⟩ ∅ :=
  ⟨Set.inter_empty _, fun k => k.elim0⟩

/-- Boundary witness: a nullary empty constraint `⟨[], []⟩` on `numVars = 0` is directly crucial
for `U = Set.univ`, showing `c.scope.length = 0` occurs when `c.relSet d = ∅`. -/
private example (d : ℕ) :
    let J : MultiSortedCSP := ⟨0, [], [⟨[], []⟩]⟩
    let p0 : (Fin 1 → Fin d) → Fin d := fun a => a 0
    ∃ (hwf : J.WellFormed d) (hpoly : J.HasPolymorphism d p0),
      J.IsCrucialFor d p0 (fun _ => rfl) hwf hpoly Set.univ := by
  intro J p0
  have hwf : J.WellFormed d := by
    refine ⟨rfl, (fun _ h => nomatch h), fun c hc => ?_⟩
    obtain rfl := List.mem_singleton.mp hc
    exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  refine ⟨hwf, ⟨fun _ _ _ ha => ha 0, fun _ _ _ ha => ha 0⟩, ?_, fun k => ?_⟩
  · ext σ
    simp only [Set.inter_univ, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, hcs⟩
    exact List.not_mem_nil (hcs ⟨[], []⟩ (List.mem_singleton_self _)).2
  · fin_cases k
    dsimp only [J]
    refine ⟨List.nodup_nil, ⟨fun i => i.elim0, ?_, fun i => i.elim0⟩, fun R' _ hss => ?_⟩
    · refine ⟨?_, fun hU => List.not_mem_nil (Set.eq_univ_iff_forall.mp hU fun i => i.elim0),
        fun S T _ _ hST => ?_⟩
      · rintro _ ⟨rfl⟩ _ hx
        exact hx 0
      · have hsub (X : Set _) (hX : (fun i => i.elim0) ∉ X) :
            (⟨[], []⟩ : MultiConstraint).domRelSet d J = X :=
          Set.ext fun t => ⟨fun ht => (List.not_mem_nil ht).elim,
            fun ht => (hX (Set.mem_of_eq_of_mem (funext fun i => i.elim0) ht)).elim⟩
        by_cases hS : (fun i => i.elim0) ∈ S
        · exact Or.inr (hsub T fun hT => List.not_mem_nil (hST.symm.subset ⟨hS, hT⟩))
        · exact Or.inl (hsub S hS)
    · obtain ⟨t, htR', _⟩ := Set.exists_of_ssubset hss
      exact ⟨Fin.elim0, trivial, fun x => x.elim0,
        fun j hjk => (hjk (Fin.eq_zero j)).elim,
        Set.mem_of_eq_of_mem (funext fun i => i.elim0) htR'⟩

/-- Boundary witness: `d = 0` with an empty variable domain `numVars = 1, domains = [[]]` is
crucial for `U = Set.univ` with `cs = []`, and `d = 0, numVars = 0, cs = []` is crucial for
`U = ∅`. -/
private example :
    let p0 : (Fin 1 → Fin 0) → Fin 0 := fun a => a 0
    (∃ (hwf : (⟨1, [[]], []⟩ : MultiSortedCSP).WellFormed 0)
       (hpoly : (⟨1, [[]], []⟩ : MultiSortedCSP).HasPolymorphism 0 p0),
      (⟨1, [[]], []⟩ : MultiSortedCSP).IsCrucialFor 0 p0 (fun _ => rfl) hwf hpoly Set.univ) ∧
    (∃ (hwf : (⟨0, [], []⟩ : MultiSortedCSP).WellFormed 0)
       (hpoly : (⟨0, [], []⟩ : MultiSortedCSP).HasPolymorphism 0 p0),
      (⟨0, [], []⟩ : MultiSortedCSP).IsCrucialFor 0 p0 (fun _ => rfl) hwf hpoly ∅) := by
  intro p0
  refine ⟨⟨⟨rfl, (fun dom hdom _ hv => nomatch List.mem_singleton.mp hdom ▸ hv),
      (fun _ h => nomatch h)⟩,
    ⟨fun _ _ _ ha => ha 0, (fun _ h => nomatch h)⟩, ?_, fun k => k.elim0⟩,
    ⟨⟨rfl, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
    ⟨fun _ _ _ ha => ha 0, (fun _ h => nomatch h)⟩,
    Set.inter_empty _, fun k => k.elim0⟩⟩
  ext σ
  exact ⟨fun _ => (σ 0).elim0, False.elim⟩

end Cslib.Complexity.FinCSP
