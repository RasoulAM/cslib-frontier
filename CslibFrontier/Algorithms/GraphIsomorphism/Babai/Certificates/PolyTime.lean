/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Certificates.LocalPolyTime
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Contracts
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Giant.PolyTime
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.PermRep
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Sims.Ops
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Inductive
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Combinatorics.CoherentConfig.Basic
public import CslibFrontier.Foundations.GroupTheory.Perm.Certificates.Aggregate
public import CslibFrontier.Foundations.GroupTheory.Perm.Certificates.Local
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Sims.PolyTime
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Certificate Aggregation, Orbital Coloring, and Case Classification

This module is an **intermediate prerequisite step** toward Babai's quasipolynomial graph
isomorphism algorithm (`https://github.com/cslib-community/cslib-frontier/issues/23324`;
[Babai2017GraphIsomorphism]). Building on `Certificates.LocalPolyTime`, `Giant.PolyTime`,
`Sims.Ops`, `Sims.PolyTime`, and `Cslib.GroupTheory.Perm.Certificates.Aggregate`, it implements
and certifies generator-capped aggregation and Babai's 4-way aggregation case classifier:

* **Generator-capped aggregation (`aggregateStep`, `aggregateCerts`):** merges verified fullness
  certificates via `Sims.generate`, unconditionally maintaining `gens.length ≤ deg ^ 2` across
  aggregation loops and proving `toSubgroup_aggregateCerts_le_autG`.
* **Support and Case 1 orbit partition (`aggSupport`, `orbitColorOf`, `orbitBlockOf`):** computes
  the support `{j | |orbit P j| > 1}`, orbit-size coloring, and fixed-point-merged orbit blocks
  matching `Perm.Certificates.{supp, orbitColor, orbitBlock}`.
* **Case 2b orbital coloring (`orbitalColorOf`):** computes the exact orbital pair coloring of any
  transitive `PermGroupGen` via Schreier witnesses and `Sims.orbits (stabilizer Q 0)`, certifying
  a homogeneous non-clique classical coherent configuration (`orbitalColorOf_isCoherent2`).
* **4-way aggregation classification (`AggCaseKind`, `AggClassification`, `classifyAggCase`,
  `toSubgroupAt_kernel_tail_action`):** classifies `(F, base)` into Case 1 (balanced partition),
  Case 2a (giant large orbit), Case 2b (non-giant large orbit reduced by fixing `d - 1` points), or
  Case 3 (small support) in `ComputableInPolyTime`, preserving `gens.length ≤ deg ^ 2` on both
  `baseGroup` and `fixedBaseGroup`.

## Main definitions

* `Cslib.Algorithms.GraphIsomorphism.Babai.Certificates.aggregateStep`, `aggregateCerts`:
  generator-capped single-step and batch certificate aggregation.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Certificates.aggSupport`, `orbitColorOf`,
  `orbitBlockOf`, `orbitalColorOf`: executable support, Case 1 partition, and Case 2b orbital pair
  coloring.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Certificates.AggCaseKind`, `encAggCaseKind`,
  `AggClassification`, `encAggClassification`, `classifyAggCase`: Babai's 4-way aggregation
  classifier.

## Main results

* `Cslib.Algorithms.GraphIsomorphism.Babai.Certificates.aggregateStep_gens_length_le`,
  `toSubgroupAt_aggregateStep`, `aggregateCerts_gens_length_le`,
  `toSubgroupAt_aggregateCerts_le_iff`, `toSubgroup_aggregateCerts_le_autG`: generator-capped
  aggregation soundness.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Certificates.mem_aggSupport_iff`,
  `aggSupport_length_eq_card`, `orbitColorOf_eq`, `mem_orbitBlockOf_iff`, `orbitalColorOf_eq_iff`,
  `orbitalColorOf_isCoherent2`, `toSubgroupAt_kernel_tail_action`, `restrictOrbit_spec`,
  `classifyAggCase_case2b_coherent`, `classifyAggCase_baseGroup_gens_length_le`,
  `classifyAggCase_fixedBaseGroup_gens_length_le`, `classifyAggCase_spec`,
  `computableInPolyTime_classifyAggCase`: exact `Certificates.Aggregate` bridges and
  polynomial-time certificates.

## References

* Native `Turing.MultiTapeTM` polynomial-time certificate-aggregation, orbital-coloring, and
  case-classification layer bridging `Sims.Ops`, `Sims.PolyTime`, `Giant.PolyTime`, and
  `Certificates.LocalPolyTime` to `Cslib.GroupTheory.Perm.Certificates.Aggregate` (which adapts
  Troy Lee's Apache-2.0 Lean 4 formalization [Lee2026GraphIso],
  `https://github.com/troyjlee/graph-iso-lean`, license: Apache-2.0, commit
  `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`, specifically
  lean/GraphIso/Certificates/{Cases,Aggregate}.lean, lean/GraphIso/Case2b/, and
  lean/GraphIso/Case3/; no external code is copied in this module).
* [Babai2017GraphIsomorphism]: Sections 5.1, 10.2, and 13.1 (tracking issue
  `https://github.com/cslib-community/cslib-frontier/issues/23324`).
* [DixonMortimer1996]: multiple transitivity, orbits, and orbital configurations.
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.Babai.Certificates

open Equiv Turing.MultiTapeTM ComputableInPolyTime Cslib.GroupTheory
open Cslib.Algorithms.GraphIsomorphism.Babai.Sims
open Cslib.Algorithms.GraphIsomorphism.Babai.Giant
open Cslib.GroupTheory.Perm Cslib.GroupTheory.Perm.AltQuotient
open scoped Pointwise

/-! ### 1. Generator-capped certificate aggregation (`aggregateStep`, `aggregateCerts`) -/

/-- Single generator-capped aggregation step merging `K` into `acc` via `Sims.generate`, keeping
`gens.length ≤ acc.deg ^ 2` unconditionally. -/
@[expose] def aggregateStep (acc K : PermGroupGen) : PermGroupGen :=
  generate ⟨acc.deg, acc.gens ++ K.gens⟩

/-- Batch generator-capped aggregation of a list of certificates via `Sims.generate`, keeping
`gens.length ≤ deg ^ 2` unconditionally. -/
@[expose] def aggregateCerts (deg : ℕ) (certs : List PermGroupGen) : PermGroupGen :=
  generate ⟨deg, certs.flatMap PermGroupGen.gens⟩

/-- Degree of `aggregateStep acc K` equals `acc.deg`. -/
@[simp, scoped grind =] theorem aggregateStep_deg (acc K : PermGroupGen) :
    (aggregateStep acc K).deg = acc.deg :=
  generate_deg _

/-- `aggregateStep` unconditionally maintains `gens.length ≤ acc.deg ^ 2`. -/
theorem aggregateStep_gens_length_le (acc K : PermGroupGen) :
    (aggregateStep acc K).gens.length ≤ acc.deg ^ 2 :=
  generate_gens_length_le _

/-- `aggregateStep acc K` is valid whenever `acc` and `K` are valid of equal degree. -/
theorem aggregateStep_valid {acc K : PermGroupGen} (hdeg : K.deg = acc.deg)
    (hacc : acc.Valid) (hK : K.Valid) : (aggregateStep acc K).Valid :=
  generate_valid fun g hg => by
    rcases List.mem_append.1 hg with ha | hk
    · exact hacc g ha
    · exact ⟨(hK g hk).1.trans hdeg, (hK g hk).2⟩

/-- `aggregateStep acc K` generates the exact join `⟨acc⟩ ⊔ ⟨K⟩`. -/
theorem toSubgroupAt_aggregateStep {n : ℕ} {acc K : PermGroupGen}
    (ha_deg : acc.deg = n) (hK_deg : K.deg = n) (hacc : acc.Valid) (hK : K.Valid) :
    (aggregateStep acc K).toSubgroupAt ((aggregateStep_deg acc K).trans ha_deg)
        (aggregateStep_valid (hK_deg.trans ha_deg.symm) hacc hK) =
      acc.toSubgroupAt ha_deg hacc ⊔ K.toSubgroupAt hK_deg hK := by
  have hraw : (PermGroupGen.mk acc.deg (acc.gens ++ K.gens)).Valid := fun g hg => by
    rcases List.mem_append.1 hg with ha | hk
    · exact hacc g ha
    · exact ⟨(hK g hk).1.trans (hK_deg.trans ha_deg.symm), (hK g hk).2⟩
  dsimp only [aggregateStep]
  rw [toSubgroupAt_generate (G := ⟨acc.deg, acc.gens ++ K.gens⟩) ha_deg hraw]
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rw [PermGroupGen.toSubgroupAt_eq_closure]
    apply (Subgroup.closure_le _).2
    rintro _ ⟨g, hg, rfl⟩
    rcases List.mem_append.1 hg with ha | hk
    · exact Subgroup.mem_sup_left (acc.mem_toSubgroupAt_of_mem_gens ha_deg hacc ha)
    · exact Subgroup.mem_sup_right (K.mem_toSubgroupAt_of_mem_gens hK_deg hK hk)
  · rw [PermGroupGen.toSubgroupAt_eq_closure]
    apply (Subgroup.closure_le _).2
    rintro _ ⟨g, hg, rfl⟩
    exact (PermGroupGen.mk acc.deg (acc.gens ++ K.gens)).mem_toSubgroupAt_of_mem_gens ha_deg hraw
      (List.mem_append_left _ hg)
  · rw [PermGroupGen.toSubgroupAt_eq_closure]
    apply (Subgroup.closure_le _).2
    rintro _ ⟨g, hg, rfl⟩
    exact (PermGroupGen.mk acc.deg (acc.gens ++ K.gens)).mem_toSubgroupAt_of_mem_gens ha_deg hraw
      (List.mem_append_right _ hg)

/-- Degree of `aggregateCerts deg certs` equals `deg`. -/
@[simp, scoped grind =] theorem aggregateCerts_deg (deg : ℕ) (certs : List PermGroupGen) :
    (aggregateCerts deg certs).deg = deg :=
  generate_deg _

/-- `aggregateCerts` unconditionally maintains `gens.length ≤ deg ^ 2`. -/
theorem aggregateCerts_gens_length_le (deg : ℕ) (certs : List PermGroupGen) :
    (aggregateCerts deg certs).gens.length ≤ deg ^ 2 :=
  generate_gens_length_le _

/-- `aggregateCerts deg certs` is valid whenever every certificate in `certs` is valid of degree
`deg`. -/
theorem aggregateCerts_valid {deg : ℕ} {certs : List PermGroupGen}
    (hc : ∀ K ∈ certs, K.deg = deg ∧ K.Valid) : (aggregateCerts deg certs).Valid :=
  generate_valid fun g hg => by
    obtain ⟨K, hK, hgm⟩ := List.mem_flatMap.1 hg
    exact ⟨((hc K hK).2 g hgm).1.trans (hc K hK).1, ((hc K hK).2 g hgm).2⟩

/-- Universal property of `aggregateCerts`: it generates the exact supremum of `K.toSubgroupAt`
over `K ∈ certs`. -/
theorem toSubgroupAt_aggregateCerts_le_iff {deg : ℕ} {certs : List PermGroupGen}
    (hc : ∀ K ∈ certs, K.deg = deg ∧ K.Valid) (H : Subgroup (Perm (Fin deg))) :
    (aggregateCerts deg certs).toSubgroupAt (aggregateCerts_deg deg certs)
        (aggregateCerts_valid hc) ≤ H ↔
      ∀ K (hK : K ∈ certs), K.toSubgroupAt (hc K hK).1 (hc K hK).2 ≤ H := by
  have hraw : (PermGroupGen.mk deg (certs.flatMap PermGroupGen.gens)).Valid := fun g hg => by
    obtain ⟨K, hK, hgm⟩ := List.mem_flatMap.1 hg
    exact ⟨((hc K hK).2 g hgm).1.trans (hc K hK).1, ((hc K hK).2 g hgm).2⟩
  dsimp only [aggregateCerts]
  rw [toSubgroupAt_generate (G := ⟨deg, certs.flatMap PermGroupGen.gens⟩) rfl hraw,
    PermGroupGen.toSubgroupAt_eq_closure, Subgroup.closure_le]
  constructor
  · intro hle K hK
    rw [PermGroupGen.toSubgroupAt_eq_closure]
    apply (Subgroup.closure_le _).2
    rintro _ ⟨g, hg, rfl⟩
    exact hle ⟨g, List.mem_flatMap.2 ⟨K, hK, hg⟩, rfl⟩
  · rintro hall _ ⟨g, hg, rfl⟩
    obtain ⟨K, hK, hgm⟩ := List.mem_flatMap.1 hg
    exact hall K hK (K.mem_toSubgroupAt_of_mem_gens (hc K hK).1 (hc K hK).2 hgm)

/-- **Soundness of verified batch aggregation:** if every certificate in `certs` passes
`verifyFullCert` for some duplicate-free test set in `act.base`, then `aggregateCerts` embeds into
`Perm.Certificates.autG`. -/
theorem toSubgroup_aggregateCerts_le_autG {act : BaseAction} (hact : act.Valid) {str : List ℕ}
    {certs : List PermGroupGen}
    (hver : ∀ K ∈ certs, ∃ testSet : List ℕ, testSet.Nodup ∧ (∀ a ∈ testSet, a ∈ act.base) ∧
      verifyFullCert act str testSet K = true) :
    ∃ hval : (aggregateCerts act.group.deg certs).Valid,
      (aggregateCerts act.group.deg certs).toSubgroupAt (aggregateCerts_deg _ _) hval ≤
        (Perm.Certificates.autG (G := act.group.toSubgroup hact.group_valid)
          (fun i => str.getD i.val 0)).map (act.group.toSubgroup hact.group_valid).subtype := by
  have hc : ∀ K ∈ certs, K.deg = act.group.deg ∧ K.Valid := fun K hK => by
    obtain ⟨_, hnd, hsub, hv⟩ := hver K hK
    obtain ⟨hdeg, hval, -, -, -, -, -⟩ := verifyFullCert_sound hact hnd hsub hv
    exact ⟨hdeg, hval⟩
  refine ⟨aggregateCerts_valid hc, (toSubgroupAt_aggregateCerts_le_iff hc _).2 fun K hK => ?_⟩
  obtain ⟨_, hnd, hsub, hv⟩ := hver K hK
  obtain ⟨_, _, _, hle, -, -, -⟩ := verifyFullCert_sound hact hnd hsub hv
  exact hle

/-- `aggregateStep` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_aggregateStep {γ : Type} {encIn : γ ↪ List Bool}
    {acc K : γ → PermGroupGen}
    (hacc : ComputableInPolyTime acc encIn encPermGroupGen)
    (hK : ComputableInPolyTime K encIn encPermGroupGen) :
    ComputableInPolyTime (fun x => aggregateStep (acc x) (K x)) encIn encPermGroupGen := by
  polytime [aggregateStep]

/-- `aggregateCerts` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_aggregateCerts {γ : Type} {encIn : γ ↪ List Bool}
    {deg : γ → ℕ} {certs : γ → List PermGroupGen}
    (hd : ComputableInPolyTime deg encIn encUnary)
    (hc : ComputableInPolyTime certs encIn (encList encPermGroupGen)) :
    ComputableInPolyTime (fun x => aggregateCerts (deg x) (certs x)) encIn encPermGroupGen := by
  polytime [aggregateCerts]

/-! ### 2. Aggregation Cases 1, 2a, 2b, and 3 classification and orbital coloring -/

/-- Support of `P` on `Fin P.deg`: indices whose `P`-orbit has cardinality strictly greater than
`1`. -/
@[expose] def aggSupport (P : PermGroupGen) : List ℕ :=
  (List.range P.deg).filter fun j => decide (1 < (orbitPoints P j).length)

/-- Executable Case 1 orbit-size color matching `Perm.Certificates.orbitColor`. -/
@[expose] def orbitColorOf (P : PermGroupGen) (j : ℕ) : ℕ :=
  (orbitPoints P j).length

/-- Executable Case 1 orbit block matching `Perm.Certificates.orbitBlock` (merging all fixed points
into one block). -/
@[expose] def orbitBlockOf (P : PermGroupGen) (j : ℕ) : List ℕ :=
  if decide ((orbitPoints P j).length = 1) then
    (List.range P.deg).filter fun k => decide ((orbitPoints P k).length = 1)
  else orbitPoints P j

/-- Executable Case 2b orbital pair coloring for a transitive group `Q` on `Fin Q.deg`: picks the
Schreier witness `w_u ∈ Q` sending `0 ↦ u`, computes the `Q_0`-suborbits via `Sims.orbits`, and
returns the index of the suborbit containing `w_u⁻¹(v)`. -/
@[expose] def orbitalColorOf (Q : PermGroupGen) (u v : ℕ) : ℕ :=
  let wu :=
    (((schreierOrbit Q 0).find? fun e => decide (e.point = u)).getD ⟨0, FinPerm.id Q.deg⟩).witness
  let suborbs := orbits (stabilizer Q 0) (List.range Q.deg)
  ((List.range suborbs.length).find? fun c =>
    decide (wu.inv.applyNat v ∈ suborbs.getD c [])).getD 0

/-- Babai's four aggregation outcomes (Section 10.2). -/
inductive AggCaseKind where
  /-- Balanced support `|supp| ≥ |base| / 2` with every orbit of size `≤ |base| / 2`. -/
  | case1Balanced
  /-- Unique orbit of size `> |base| / 2` carrying a giant action. -/
  | case2aGiant
  /-- Unique orbit of size `> |base| / 2` whose action is non-giant (fixing `d - 1` points gives a
  homogeneous non-clique coherent orbital configuration). -/
  | case2bNonGiant
  /-- Small support `|supp| < |base| / 2` (yielding no `k` pairwise certificate twins outside). -/
  | case3SmallSupp
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `AggCaseKind`. -/
enc_inductive encAggCaseKind : AggCaseKind where
  | case1Balanced
  | case2aGiant
  | case2bNonGiant
  | case3SmallSupp

attribute [nolint defsWithUnderscore] encAggCaseKind_toSum encAggCaseKind_elim

/-- Concrete output of Babai's 4-way aggregation classifier on `(F, base)`. -/
@[ext] structure AggClassification where
  /-- Identified aggregation case (`case1Balanced`, `case2aGiant`, `case2bNonGiant`, or
  `case3SmallSupp`). -/
  kind : AggCaseKind
  /-- Restricted base group `P := restrictGroup base F` (`gens.length ≤ base.length ^ 2`). -/
  baseGroup : PermGroupGen
  /-- Support indices `{j < base.length | |orbit P j| > 1}`. -/
  support : List ℕ
  /-- Large orbit indices in `Fin base.length` (nonempty in Cases 2a and 2b; `[]` otherwise). -/
  largeOrbit : List ℕ
  /-- Exact transitivity degree `d` of `P` on `largeOrbit` (Cases 2a and 2b; `0` otherwise). -/
  transitivityDeg : ℕ
  /-- Restricted orbit group (`P_orb` in Case 2a; `(d - 1)`-point-fixed residual group `Q` in
  Case 2b; `P` otherwise), unconditionally satisfying `gens.length ≤ deg ^ 2`. -/
  fixedBaseGroup : PermGroupGen
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `AggClassification`. -/
enc_structure encAggClassification : AggClassification where
  kind : encAggCaseKind,
  baseGroup : encPermGroupGen,
  support : (encList encUnary),
  largeOrbit : (encList encUnary),
  transitivityDeg : encUnary,
  fixedBaseGroup : encPermGroupGen

/-- Classify the base action of `F` on `base` into Babai's four aggregation outcomes in polynomial
time, enforcing `gens.length ≤ deg ^ 2` on both `baseGroup` and `fixedBaseGroup`. -/
@[expose] def classifyAggCase (F : PermGroupGen) (base : List ℕ) : AggClassification :=
  let P := restrictGroup base F
  let supp := aggSupport P
  if decide (2 * supp.length < base.length) then
    ⟨.case3SmallSupp, P, supp, [], 0, P⟩
  else
    let bigOrbs := (orbits P (List.range base.length)).filter fun o =>
      decide (base.length < 2 * o.length)
    if bigOrbs.isEmpty then
      ⟨.case1Balanced, P, supp, [], 0, P⟩
    else
      let orb := bigOrbs.getD 0 []
      let Porb := restrictGroup orb P
      let d := transitivityDegree Porb
      if Giant.isGiant Porb then
        ⟨.case2aGiant, P, supp, orb, d, Porb⟩
      else
        let rem := (List.range (orb.length - (d - 1))).map ((d - 1) + ·)
        let Q := restrictGroup rem (kernel Porb (List.range (d - 1)))
        ⟨.case2bNonGiant, P, supp, orb, d, Q⟩

/-- `(classifyAggCase F base).baseGroup` satisfies `gens.length ≤ base.length ^ 2`. -/
theorem classifyAggCase_baseGroup_gens_length_le (F : PermGroupGen) (base : List ℕ) :
    (classifyAggCase F base).baseGroup.gens.length ≤ base.length ^ 2 := by
  unfold classifyAggCase; dsimp only
  split_ifs <;> exact restrictGroup_gens_length_le base F

/-- `(classifyAggCase F base).fixedBaseGroup` unconditionally satisfies `gens.length ≤ deg ^ 2`. -/
theorem classifyAggCase_fixedBaseGroup_gens_length_le (F : PermGroupGen) (base : List ℕ) :
    (classifyAggCase F base).fixedBaseGroup.gens.length ≤
      (classifyAggCase F base).fixedBaseGroup.deg ^ 2 := by
  unfold classifyAggCase; dsimp only
  split_ifs <;> simp only [restrictGroup_deg] <;> exact restrictGroup_gens_length_le _ _

private theorem orbitPoints_length_eq_card {n : ℕ} {P : PermGroupGen} (hP_deg : P.deg = n)
    (hP : P.Valid) {j : ℕ} (hj : j < n) :
    (orbitPoints P j).length =
      Nat.card (MulAction.orbit (P.toSubgroupAt hP_deg hP) (⟨j, hj⟩ : Fin n)) := by
  classical
  subst hP_deg
  rw [PermGroupGen.toSubgroupAt_rfl,
    ← List.toFinset_card_of_nodup (schreierOrbit_nodup_points P j), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  refine Finset.card_nbij' (fun y => if h : y < P.deg then ⟨y, h⟩ else ⟨j, hj⟩) Fin.val
    (fun y hy => by
      obtain ⟨hylt, hyo⟩ := (mem_orbitPoints_iff P hP hj y).1 (List.mem_toFinset.1 hy)
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, hylt, ↓reduceDIte]
      exact hyo)
    (fun y hy => by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy
      exact List.mem_toFinset.2 ((mem_orbitPoints_iff P hP hj y.val).2 ⟨y.isLt, hy⟩))
    (fun y hy => by
      obtain ⟨hylt, -⟩ := (mem_orbitPoints_iff P hP hj y).1 (List.mem_toFinset.1 hy)
      simp only [hylt, ↓reduceDIte])
    (fun y _ => by simp only [y.isLt, ↓reduceDIte])

/-- `aggSupport P` is duplicate-free. -/
theorem aggSupport_nodup (P : PermGroupGen) : (aggSupport P).Nodup :=
  List.nodup_range.filter _

/-- Exact membership bridge for `aggSupport`. -/
theorem mem_aggSupport_iff {n : ℕ} {P : PermGroupGen} (hP_deg : P.deg = n) (hP : P.Valid)
    (j : ℕ) :
    j ∈ aggSupport P ↔
      ∃ hj : j < n,
        1 < Nat.card (MulAction.orbit (P.toSubgroupAt hP_deg hP) (⟨j, hj⟩ : Fin n)) := by
  simp only [aggSupport, hP_deg, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun ⟨hj, hlt⟩ => ⟨hj, orbitPoints_length_eq_card hP_deg hP hj ▸ hlt⟩,
    fun ⟨hj, hlt⟩ => ⟨hj, (orbitPoints_length_eq_card hP_deg hP hj).symm ▸ hlt⟩⟩

/-- Cardinality of `aggSupport P` equals `Nat.card {j : Fin n // 1 < Nat.card (orbit P j)}`. -/
theorem aggSupport_length_eq_card {n : ℕ} {P : PermGroupGen} (hP_deg : P.deg = n) (hP : P.Valid) :
    (aggSupport P).length =
      Nat.card {j : Fin n // 1 < Nat.card (MulAction.orbit (P.toSubgroupAt hP_deg hP) j)} := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp only [aggSupport, hP_deg, List.range_zero, List.filter_nil, List.length_nil,
      Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.univ_eq_empty, Finset.filter_empty,
      Finset.card_empty]
  rw [← List.toFinset_card_of_nodup (aggSupport_nodup P), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  refine Finset.card_nbij' (fun j => if h : j < n then ⟨j, h⟩ else ⟨0, hn0⟩) Fin.val
    (fun j hj => by
      obtain ⟨hjlt, hlt⟩ := (mem_aggSupport_iff hP_deg hP j).1 (List.mem_toFinset.1 hj)
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, hjlt, ↓reduceDIte]
      exact hlt)
    (fun j hj => by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
      exact List.mem_toFinset.2 ((mem_aggSupport_iff hP_deg hP j.val).2 ⟨j.isLt, hj⟩))
    (fun j hj => by
      obtain ⟨hjlt, -⟩ := (mem_aggSupport_iff hP_deg hP j).1 (List.mem_toFinset.1 hj)
      simp only [hjlt, ↓reduceDIte])
    (fun j _ => by simp only [j.isLt, ↓reduceDIte])

/-- Exact bridge from `orbitColorOf` to `Perm.Certificates.orbitColor`. -/
theorem orbitColorOf_eq {n : ℕ} {P : PermGroupGen} (hP_deg : P.deg = n) (hP : P.Valid)
    (j : Fin n) :
    orbitColorOf P j.val = Perm.Certificates.orbitColor (P.toSubgroupAt hP_deg hP) j := by
  rw [orbitColorOf, Perm.Certificates.orbitColor_eq]
  exact orbitPoints_length_eq_card hP_deg hP j.isLt

/-- Exact bridge from `orbitBlockOf` to `Perm.Certificates.orbitBlock`. -/
theorem mem_orbitBlockOf_iff {n : ℕ} {P : PermGroupGen} (hP_deg : P.deg = n) (hP : P.Valid)
    (j k : Fin n) :
    k.val ∈ orbitBlockOf P j.val ↔
      k ∈ Perm.Certificates.orbitBlock (P.toSubgroupAt hP_deg hP) j := by
  rw [Perm.Certificates.mem_orbitBlock]
  dsimp only [orbitBlockOf]
  have hcard_j := orbitPoints_length_eq_card hP_deg hP j.isLt
  by_cases h1 : (orbitPoints P j.val).length = 1
  · have hc1 : Nat.card (MulAction.orbit (P.toSubgroupAt hP_deg hP) j) = 1 := hcard_j.symm.trans h1
    simp only [h1, decide_true, ↓reduceIte, hP_deg, List.mem_filter, List.mem_range, k.isLt,
      true_and, decide_eq_true_eq, orbitPoints_length_eq_card hP_deg hP k.isLt, hc1, ne_eq,
      not_true_eq_false, false_and, or_false]
  · have hcne : Nat.card (MulAction.orbit (P.toSubgroupAt hP_deg hP) j) ≠ 1 :=
      fun h => h1 (hcard_j.trans h)
    simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte, hcne, false_and, false_or,
      ne_eq, not_false_eq_true, true_and]
    subst hP_deg
    rw [PermGroupGen.toSubgroupAt_rfl, mem_orbitPoints_iff P hP j.isLt]
    exact ⟨fun ⟨_, ho⟩ => ho, fun ho => ⟨k.isLt, ho⟩⟩

private theorem orbitalColorOf_witness_spec {Q : PermGroupGen} (hQ : Q.Valid)
    (htrans : MulAction.IsPretransitive (Q.toSubgroup hQ) (Fin Q.deg)) (u : Fin Q.deg) :
    let wu :=
      (((schreierOrbit Q 0).find? fun e => decide (e.point = u.val)).getD
        ⟨0, FinPerm.id Q.deg⟩).witness
    ∃ (hd : wu.deg = Q.deg) (hv : wu.Valid),
      wu.toPermAt hd hv ∈ Q.toSubgroup hQ ∧
        wu.toPermAt hd hv ⟨0, Nat.pos_of_ne_zero (Fin.pos u).ne'⟩ = u := by
  have h0 : 0 < Q.deg := Nat.pos_of_ne_zero (Fin.pos u).ne'
  obtain ⟨e0, he0, he0_pt⟩ := List.mem_map.1 ((mem_orbitPoints_iff Q hQ h0 u.val).2
    ⟨u.isLt, MulAction.mem_orbit_iff.2 (MulAction.exists_smul_eq (Q.toSubgroup hQ) ⟨0, h0⟩ u)⟩)
  have hne : (schreierOrbit Q 0).find? (fun e => decide (e.point = u.val)) ≠ none := fun h => by
    have hnone := List.find?_eq_none.1 h e0 he0
    rw [he0_pt] at hnone
    exact hnone (decide_eq_true rfl)
  obtain ⟨e, he_eq⟩ := Option.ne_none_iff_exists'.1 hne
  have he_pt : e.point = u.val := of_decide_eq_true
    (List.find?_some (p := fun e : SchreierEntry => decide (e.point = u.val)) he_eq)
  obtain ⟨hd, hv, hmem, happ⟩ := schreierOrbit_sound Q hQ 0 e (List.mem_of_find?_eq_some he_eq)
  dsimp only; rw [he_eq, Option.getD_some]
  exact ⟨hd, hv, hmem, Fin.ext ((FinPerm.toPermAt_apply e.witness hd hv ⟨0, h0⟩).trans
    (happ.trans he_pt))⟩

private theorem orbits_range_spec {n : ℕ} {G : PermGroupGen} (hG_deg : G.deg = n)
    (hG : G.Valid) :
    IsOrbitPartition (G.toSubgroupAt hG_deg hG) (List.range n) (orbits G (List.range n)) :=
  orbits_spec hG_deg hG List.nodup_range (fun _ h => List.mem_range.1 h)
    (StringIso.isInvariant_iff.2 fun g _ x _ => List.mem_range.2 (g x).isLt)

private theorem find?_orbitPartition_eq_iff {n : ℕ} {H : Subgroup (Perm (Fin n))}
    {os : List (List ℕ)} (hpart : IsOrbitPartition H (List.range n) os) (z z' : Fin n) :
    ((List.range os.length).find? fun c => decide (z.val ∈ os.getD c [])).getD 0 =
      ((List.range os.length).find? fun c => decide (z'.val ∈ os.getD c [])).getD 0 ↔
      z' ∈ MulAction.orbit H z := by
  rw [isOrbitPartition_iff] at hpart
  have hfind (w : Fin n) :
      let c := ((List.range os.length).find? fun c => decide (w.val ∈ os.getD c [])).getD 0
      c < os.length ∧ w.val ∈ os.getD c [] := by
    obtain ⟨o, ho, hwo⟩ := List.mem_flatten.1 (hpart.1.mem_iff.2 (List.mem_range.2 w.isLt))
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
    have hne : (List.range os.length).find? (fun c => decide (w.val ∈ os.getD c [])) ≠ none :=
      fun h => by
        have hn := List.find?_eq_none.1 h i (List.mem_range.2 hi)
        rw [List.getD_eq_getElem _ _ hi] at hn
        exact hn (decide_eq_true hwo)
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hne
    dsimp only; rw [hc, Option.getD_some]
    exact ⟨List.mem_range.1 (List.mem_of_find?_eq_some hc),
      of_decide_eq_true (List.find?_some (p := fun c : ℕ => decide (w.val ∈ os.getD c [])) hc)⟩
  obtain ⟨hcu, hmemu⟩ := hfind z; obtain ⟨hcu', hmemu'⟩ := hfind z'
  set cu := ((List.range os.length).find? fun c => decide (z.val ∈ os.getD c [])).getD 0
  set cu' := ((List.range os.length).find? fun c => decide (z'.val ∈ os.getD c [])).getD 0
  rw [List.getD_eq_getElem _ _ hcu] at hmemu
  rw [List.getD_eq_getElem _ _ hcu'] at hmemu'
  constructor
  · intro hceq
    exact (((hpart.2 _ (List.getElem_mem hcu)).2 z hmemu z'.val).1
      (by simpa only [hceq] using hmemu')).2
  · intro horb
    have hmem1 := ((hpart.2 _ (List.getElem_mem hcu)).2 z hmemu z'.val).2 ⟨z'.isLt, horb⟩
    have hdisj := (List.nodup_flatten.1 (hpart.1.nodup_iff.2 List.nodup_range)).2
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact (List.pairwise_iff_getElem.1 hdisj _ _ hcu hcu' hlt) hmem1 hmemu'
    · exact (List.pairwise_iff_getElem.1 hdisj _ _ hcu' hcu hgt) hmemu' hmem1

/-- **Exact orbital-equivalence characterization for `orbitalColorOf`:** on a transitive valid
group `Q` on `Fin n`, `orbitalColorOf Q u v = orbitalColorOf Q u' v'` iff some `g ∈ Q` sends
`(u, v) ↦ (u', v')`. -/
theorem orbitalColorOf_eq_iff {n : ℕ} {Q : PermGroupGen} (hQ_deg : Q.deg = n) (hQ : Q.Valid)
    (htrans : MulAction.IsPretransitive (Q.toSubgroupAt hQ_deg hQ) (Fin n)) (u v u' v' : Fin n) :
    orbitalColorOf Q u.val v.val = orbitalColorOf Q u'.val v'.val ↔
      ∃ g : Q.toSubgroupAt hQ_deg hQ, g • u = u' ∧ g • v = v' := by
  subst hQ_deg
  rw [PermGroupGen.toSubgroupAt_rfl] at htrans ⊢
  have h0 : 0 < Q.deg := Nat.pos_of_ne_zero (Fin.pos u).ne'
  set wu := (((schreierOrbit Q 0).find? fun e => decide (e.point = u.val)).getD
    ⟨0, FinPerm.id Q.deg⟩).witness
  set wu' := (((schreierOrbit Q 0).find? fun e => decide (e.point = u'.val)).getD
    ⟨0, FinPerm.id Q.deg⟩).witness
  obtain ⟨hdu, hvu, hwuG, hwu0⟩ := orbitalColorOf_witness_spec hQ htrans u
  obtain ⟨hdu', hvu', hwu'G, hwu'0⟩ := orbitalColorOf_witness_spec hQ htrans u'
  have hQ0_eq : (stabilizer Q 0).toSubgroupAt (stabilizer_deg Q 0) (stabilizer_valid hQ 0) =
      Q.toSubgroup hQ ⊓ MulAction.stabilizer (Perm (Fin Q.deg)) (⟨0, h0⟩ : Fin Q.deg) := by
    simpa only [PermGroupGen.toSubgroupAt_rfl] using toSubgroupAt_stabilizer (G := Q) rfl hQ h0
  have hinv_app (w : FinPerm) (hd : w.deg = Q.deg) (hv : w.Valid) (y : Fin Q.deg) :
      w.inv.applyNat y.val = ((w.toPermAt hd hv)⁻¹ y).val := by
    rw [← FinPerm.toPermAt_apply w.inv ((FinPerm.inv_deg w).trans hd) (FinPerm.inv_valid hv) y,
      FinPerm.toPermAt_inv hd hv]
  have hcol : orbitalColorOf Q u.val v.val = orbitalColorOf Q u'.val v'.val ↔
      (wu'.toPermAt hdu' hvu')⁻¹ v' ∈ MulAction.orbit ((stabilizer Q 0).toSubgroupAt
        (stabilizer_deg Q 0) (stabilizer_valid hQ 0)) ((wu.toPermAt hdu hvu)⁻¹ v) := by
    unfold orbitalColorOf; dsimp only
    rw [hinv_app wu hdu hvu v, hinv_app wu' hdu' hvu' v']
    exact find?_orbitPartition_eq_iff (orbits_range_spec (stabilizer_deg Q 0)
      (stabilizer_valid hQ 0)) _ _
  rw [hcol]
  constructor
  · rintro ⟨⟨h, hh⟩, hhz⟩
    rw [hQ0_eq, Subgroup.mem_inf, MulAction.mem_stabilizer_iff, Perm.smul_def] at hh
    refine ⟨⟨wu'.toPermAt hdu' hvu' * h * (wu.toPermAt hdu hvu)⁻¹,
      (Q.toSubgroup hQ).mul_mem ((Q.toSubgroup hQ).mul_mem hwu'G hh.1)
        ((Q.toSubgroup hQ).inv_mem hwuG)⟩, ?_, ?_⟩
    · change (wu'.toPermAt hdu' hvu' * h * (wu.toPermAt hdu hvu)⁻¹) u = u'
      rw [Perm.mul_apply, Perm.mul_apply, ← show wu.toPermAt hdu hvu ⟨0, h0⟩ = u from hwu0,
        Perm.inv_def, Equiv.symm_apply_apply, hh.2, hwu'0]
    · change (wu'.toPermAt hdu' hvu' * h * (wu.toPermAt hdu hvu)⁻¹) v = v'
      rw [Perm.mul_apply, Perm.mul_apply, show h ((wu.toPermAt hdu hvu)⁻¹ v) = _ from hhz,
        Perm.inv_def, Equiv.apply_symm_apply]
  · rintro ⟨⟨g, hg⟩, hgu, hgv⟩
    set h := (wu'.toPermAt hdu' hvu')⁻¹ * g * wu.toPermAt hdu hvu
    have hh0 : h ⟨0, h0⟩ = ⟨0, h0⟩ := by
      rw [Perm.mul_apply, Perm.mul_apply, show wu.toPermAt hdu hvu ⟨0, h0⟩ = u from hwu0,
        show g u = u' from hgu, ← show wu'.toPermAt hdu' hvu' ⟨0, h0⟩ = u' from hwu'0,
        Perm.inv_def, Equiv.symm_apply_apply]
    refine ⟨⟨h, hQ0_eq ▸ Subgroup.mem_inf.2 ⟨(Q.toSubgroup hQ).mul_mem
      ((Q.toSubgroup hQ).mul_mem ((Q.toSubgroup hQ).inv_mem hwu'G) hg) hwuG, hh0⟩⟩, ?_⟩
    change ((wu'.toPermAt hdu' hvu')⁻¹ * g * wu.toPermAt hdu hvu) ((wu.toPermAt hdu hvu)⁻¹ v) = _
    rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_def (wu.toPermAt hdu hvu), Equiv.apply_symm_apply,
      show g v = v' from hgv]

/-- **Case 2b coherent configuration bridge:** for a transitive, non-2-transitive valid group `Q`
on `Fin n`, `orbitalColorOf Q` is a homogeneous classical coherent configuration
(`Cslib.Combinatorics.CoherentConfig.IsCoherent2`) that is not a clique
(`Perm.Certificates.orbital_config`). -/
theorem orbitalColorOf_isCoherent2 {n : ℕ} {Q : PermGroupGen} (hQ_deg : Q.deg = n)
    (hQ : Q.Valid) (htrans : MulAction.IsPretransitive (Q.toSubgroupAt hQ_deg hQ) (Fin n))
    (hnot2 : ¬ MulAction.IsMultiplyPretransitive (Q.toSubgroupAt hQ_deg hQ) (Fin n) 2) :
    let c : Fin n → Fin n → ℕ := fun u v => orbitalColorOf Q u.val v.val
    Cslib.Combinatorics.CoherentConfig.IsCoherent2 c ∧ (∀ x y : Fin n, c x x = c y y) ∧
      ∃ u v u' v' : Fin n, u ≠ v ∧ u' ≠ v' ∧ c u v ≠ c u' v' :=
  Perm.Certificates.orbital_config hnot2 (fun u v => orbitalColorOf Q u.val v.val)
    (orbitalColorOf_eq_iff hQ_deg hQ htrans)

private theorem kernel_tail_baseAction_valid {n d : ℕ} {P : PermGroupGen} (hP_deg : P.deg = n)
    (hP : P.Valid) (hdn : d - 1 ≤ n) :
    (BaseAction.mk (kernel P (List.range (d - 1)))
      ((List.range (n - (d - 1))).map ((d - 1) + ·))).Valid := by
  have hK_deg : (kernel P (List.range (d - 1))).deg = n := (kernel_deg _ _).trans hP_deg
  have hK_val : (kernel P (List.range (d - 1))).Valid := kernel_valid hP _
  have hK_eq : (kernel P (List.range (d - 1))).toSubgroupAt hK_deg hK_val =
      StringIso.pointwiseStab (P.toSubgroupAt hP_deg hP) {i : Fin n | i.val < d - 1} := by
    simpa only [List.mem_range] using toSubgroupAt_kernel hP_deg hP List.nodup_range
      (fun u hu => lt_of_lt_of_le (List.mem_range.1 hu) hdn)
  refine ⟨hK_val, List.nodup_range.map (add_right_injective (d - 1)), fun u hu => ?_,
    fun g hg u hu => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hu
    have := List.mem_range.1 hj; rw [hK_deg]; omega
  · have hgm := StringIso.mem_pointwiseStab.1
      (hK_eq ▸ (kernel P _).mem_toSubgroupAt_of_mem_gens hK_deg hK_val hg)
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hu
    have hlt_u : d - 1 + j < n := by have := List.mem_range.1 hj; omega
    set π := g.toPermAt ((hK_val g hg).1.trans hK_deg) (hK_val g hg).2
    have hge : d - 1 ≤ (π ⟨d - 1 + j, hlt_u⟩).val := by
      by_contra hlt
      have := congrArg Fin.val (π.injective (hgm.2 _ (Nat.lt_of_not_ge hlt)))
      dsimp only at this; omega
    have hlt_img : (π ⟨d - 1 + j, hlt_u⟩).val < n := (π ⟨d - 1 + j, hlt_u⟩).isLt
    rw [show (π ⟨d - 1 + j, hlt_u⟩).val = g.applyNat (d - 1 + j) from FinPerm.toPermAt_apply ..]
      at hge hlt_img
    exact List.mem_map.2 ⟨g.applyNat (d - 1 + j) - (d - 1), List.mem_range.2 (by omega),
      Nat.add_sub_cancel' hge⟩

/-- Tail-restriction correspondence for fixing the first `d - 1` points of `P`: relates elements of
`restrictGroup ((List.range (n - (d - 1))).map ((d - 1) + ·)) (kernel P (List.range (d - 1)))`
with elements of `P` fixing `< d - 1`. -/
theorem toSubgroupAt_kernel_tail_action {n d : ℕ} {P : PermGroupGen} (hP_deg : P.deg = n)
    (hP : P.Valid) (hdn : d - 1 ≤ n) :
    let rem := (List.range (n - (d - 1))).map ((d - 1) + ·)
    let Q := restrictGroup rem (kernel P (List.range (d - 1)))
    ∃ (hQ_deg : Q.deg = n - (d - 1)) (hQ_val : Q.Valid),
      (∀ σ ∈ P.toSubgroupAt hP_deg hP, (∀ i : Fin n, i.val < d - 1 → σ i = i) →
        ∃ τ ∈ Q.toSubgroupAt hQ_deg hQ_val,
          ∀ x : Fin (n - (d - 1)), (τ x).val + (d - 1) = (σ ⟨d - 1 + x.val, by omega⟩).val) ∧
      (∀ τ ∈ Q.toSubgroupAt hQ_deg hQ_val,
        ∃ σ ∈ P.toSubgroupAt hP_deg hP, (∀ i : Fin n, i.val < d - 1 → σ i = i) ∧
          ∀ x : Fin (n - (d - 1)), (τ x).val + (d - 1) = (σ ⟨d - 1 + x.val, by omega⟩).val) := by
  subst hP_deg
  set K := kernel P (List.range (d - 1))
  set rem := (List.range (P.deg - (d - 1))).map ((d - 1) + ·)
  have hK_deg : K.deg = P.deg := kernel_deg _ _
  have hK_val : K.Valid := kernel_valid hP _
  have hK_eq : K.toSubgroupAt hK_deg hK_val =
      StringIso.pointwiseStab (P.toSubgroupAt rfl hP) {i : Fin P.deg | i.val < d - 1} := by
    simpa only [List.mem_range] using toSubgroupAt_kernel rfl hP List.nodup_range
      (fun u hu => lt_of_lt_of_le (List.mem_range.1 hu) hdn)
  have hrem_len : rem.length = P.deg - (d - 1) := by
    simp only [rem, List.length_map, List.length_range]
  have hKA := kernel_tail_baseAction_valid rfl hP hdn
  have hQ_deg : (restrictGroup rem K).deg = P.deg - (d - 1) :=
    (restrictGroup_deg rem K).trans hrem_len
  have hQ_val : (restrictGroup rem K).Valid := generate_valid hKA.restrictGroupRaw_valid
  have hQ_eq : (restrictGroup rem K).toSubgroupAt hQ_deg hQ_val =
      ((BaseAction.mk K rem).hom hKA).range.map
        (Equiv.permCongrHom (finCongr hrem_len)).toMonoidHom := by
    dsimp only [restrictGroup]
    rw [toSubgroupAt_generate (G := restrictGroupRaw rem K)
        ((restrictGroupRaw_deg rem K).trans hrem_len)
      hKA.restrictGroupRaw_valid, BaseAction.range_hom_eq ⟨K, rem⟩ hKA]
    rw [show (restrictGroupRaw rem K).toSubgroupAt (restrictGroupRaw_deg rem K)
        hKA.restrictGroupRaw_valid =
      (restrictGroupRaw rem K).toSubgroup hKA.restrictGroupRaw_valid from
      PermGroupGen.toSubgroupAt_rfl _ _]
    rfl
  have hact_rel (σ₀ : K.toSubgroup hK_val) (x : Fin (P.deg - (d - 1))) :
      ((Equiv.permCongr (finCongr hrem_len) ((BaseAction.mk K rem).hom hKA σ₀)) x).val + (d - 1) =
        ((Equiv.permCongr (finCongr hK_deg) σ₀.val) ⟨d - 1 + x.val, by omega⟩).val := by
    have hact := BaseAction.hom_apply_getD ⟨K, rem⟩ hKA σ₀ (finCongr hrem_len.symm x)
    have h1 : ((BaseAction.mk K rem).hom hKA σ₀ (finCongr hrem_len.symm x)).val < P.deg - (d - 1) :=
      by have h := ((BaseAction.mk K rem).hom hKA σ₀ (finCongr hrem_len.symm x)).isLt
         change _ < rem.length at h; omega
    rw [List.getD_map_range _ _ h1] at hact
    have hval : (σ₀.val (windowReindex hKA.base_nodup hKA.base_lt (finCongr hrem_len.symm x))).val =
        ((Equiv.permCongr (finCongr hK_deg) σ₀.val) ⟨d - 1 + x.val, by omega⟩).val := by
      simp only [Equiv.permCongr_apply, finCongr_apply, Fin.val_cast, finCongr_symm]
      refine congrArg (fun z : Fin K.deg => (σ₀.val z).val) (Fin.ext ?_)
      rw [windowReindex_val]
      simp only [rem, List.getElem_map, List.getElem_range, Fin.val_cast]
    rw [← hval, ← hact]
    simp only [Equiv.permCongr_apply, finCongr_apply, Fin.val_cast, finCongr_symm]; omega
  refine ⟨hQ_deg, hQ_val, fun σ hσ hfix => ?_, fun τ hτ => ?_⟩
  · obtain ⟨σ₀, hσ₀, rfl⟩ := Subgroup.mem_map.1
      (hK_eq.symm ▸ StringIso.mem_pointwiseStab.2 ⟨hσ, hfix⟩)
    exact ⟨_, hQ_eq ▸ Subgroup.mem_map_of_mem _ ⟨⟨σ₀, hσ₀⟩, rfl⟩, hact_rel ⟨σ₀, hσ₀⟩⟩
  · obtain ⟨_, ⟨σ₀, rfl⟩, rfl⟩ := Subgroup.mem_map.1 (hQ_eq ▸ hτ)
    have hσK : Equiv.permCongr (finCongr hK_deg) σ₀.val ∈ K.toSubgroupAt hK_deg hK_val :=
      Subgroup.mem_map_of_mem (Equiv.permCongrHom (finCongr hK_deg)).toMonoidHom σ₀.property
    rw [hK_eq, StringIso.mem_pointwiseStab] at hσK
    exact ⟨_, hσK.1, hσK.2, hact_rel σ₀⟩

/-- **Orbit-restriction bridge:** for any valid `PermGroupGen` `P` of degree `m` and any orbit
`orb ∈ orbits P (List.range m)`, `orb` is duplicate-free and in-range, `(BaseAction.mk P orb).Valid`
holds, `orb` coincides with `MulAction.orbit (P.toSubgroupAt hP_deg hP) γ` for some `γ : Fin m`,
`restrictGroup orb P` generates `PΦ := ((BaseAction.mk P orb).hom hPA).range`, and `PΦ` acts
transitively on `Fin orb.length`. -/
theorem restrictOrbit_spec {m : ℕ} {P : PermGroupGen} (hP_deg : P.deg = m)
    (hP : P.Valid) {orb : List ℕ} (horb : orb ∈ orbits P (List.range m)) :
    orb.Nodup ∧ (∀ u ∈ orb, u < m) ∧
    ∃ (hPA : (BaseAction.mk P orb).Valid) (γ : Fin m),
      (∀ u : Fin m, u.val ∈ orb ↔ u ∈ MulAction.orbit (P.toSubgroupAt hP_deg hP) γ) ∧
      (restrictGroup orb P).toSubgroupAt (restrictGroup_deg orb P)
          (generate_valid hPA.restrictGroupRaw_valid) = ((BaseAction.mk P orb).hom hPA).range ∧
      MulAction.IsPretransitive ((BaseAction.mk P orb).hom hPA).range (Fin orb.length) := by
  subst hP_deg
  have hpart := isOrbitPartition_iff.1 (by
    simpa only [PermGroupGen.toSubgroupAt_rfl] using orbits_range_spec rfl hP)
  obtain ⟨hne, horb_eq⟩ := hpart.2 orb horb
  have hnd := (List.nodup_flatten.1 (hpart.1.nodup_iff.2 List.nodup_range)).1 orb horb
  have hlt : ∀ u ∈ orb, u < P.deg := fun u hu =>
    List.mem_range.1 (hpart.1.mem_iff.1 (List.mem_flatten.2 ⟨orb, horb, hu⟩))
  obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil orb hne
  have hmem (u : Fin P.deg) :
      u.val ∈ orb ↔ u ∈ MulAction.orbit (P.toSubgroup hP) ⟨u₀, hlt u₀ hu₀⟩ :=
    (horb_eq ⟨u₀, hlt u₀ hu₀⟩ hu₀ u.val).trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨u.isLt, h⟩⟩
  have hPA : (BaseAction.mk P orb).Valid := ⟨hP, hnd, hlt, fun g hg u hu => by
    obtain ⟨⟨τ, hτ⟩, hτu⟩ := (hmem ⟨u, hlt u hu⟩).1 hu
    simpa only [FinPerm.toPermAt_apply] using (hmem _).2
      ⟨⟨_, (P.toSubgroup hP).mul_mem (P.mem_toSubgroup_of_mem_gens hP hg) hτ⟩,
        congrArg (g.toPermAt (hP g hg).1 (hP g hg).2) hτu⟩⟩
  have hPorb_eq : (restrictGroup orb P).toSubgroupAt (restrictGroup_deg orb P)
      (generate_valid hPA.restrictGroupRaw_valid) = ((BaseAction.mk P orb).hom hPA).range :=
    (toSubgroupAt_generate (restrictGroupRaw_deg orb P) hPA.restrictGroupRaw_valid).trans
      (BaseAction.range_hom_eq ⟨P, orb⟩ hPA).symm
  refine ⟨hnd, hlt, hPA, ⟨u₀, hlt u₀ hu₀⟩, fun u => ?_, hPorb_eq, ⟨fun i j => ?_⟩⟩
  · rw [PermGroupGen.toSubgroupAt_rfl]
    exact hmem u
  · let fi (k : Fin orb.length) : Fin P.deg := ⟨orb[k.val], hlt _ (List.getElem_mem k.isLt)⟩
    obtain ⟨σ, hσij⟩ := MulAction.mem_orbit_iff.1 ((MulAction.orbit_eq_iff.2
      ((hmem (fi i)).1 (List.getElem_mem i.isLt))).symm ▸ (hmem (fi j)).1 (List.getElem_mem j.isLt))
    refine ⟨⟨(BaseAction.mk P orb).hom hPA σ, ⟨σ, rfl⟩⟩, Fin.ext (hnd.getElem_inj_iff.1 (by
      have hact := BaseAction.hom_apply_getD ⟨P, orb⟩ hPA σ i
      rwa [show (windowReindex hPA.base_nodup hPA.base_lt i).val = fi i from
        Fin.ext (windowReindex_val ..),
        show σ.val (fi i) = fi j from hσij,
        List.getD_eq_getElem orb 0 (((BaseAction.mk P orb).hom hPA σ i).isLt)] at hact))⟩

private theorem classifyAggCase_case1_valid {m : ℕ} {P : PermGroupGen} (hP_deg : P.deg = m)
    (hP : P.Valid)
    (hge : m ≤ 2 * Nat.card
      {j : Fin m // 1 < Nat.card (MulAction.orbit (P.toSubgroupAt hP_deg hP) j)})
    (h1 : ((orbits P (List.range m)).filter fun o => decide (m < 2 * o.length)).isEmpty = true) :
    Perm.Certificates.IsAdmissibleColoredPartition Finset.univ (m / 2)
      (Perm.Certificates.orbitColor (P.toSubgroupAt hP_deg hP))
      (Perm.Certificates.orbitBlock (P.toSubgroupAt hP_deg hP)) := by
  subst hP_deg
  have hpart := isOrbitPartition_iff.1 (orbits_range_spec rfl hP)
  simpa only [Fintype.card_fin] using Perm.Certificates.orbitPartition_valid
    (P.toSubgroupAt rfl hP) (by simpa only [Fintype.card_fin] using hge) fun γ => by
    obtain ⟨o, ho, hγo⟩ := List.mem_flatten.1 (hpart.1.mem_iff.2 (List.mem_range.2 γ.isLt))
    have hnotbig : ¬ P.deg < 2 * o.length := fun hlt => List.not_mem_nil
      (List.isEmpty_iff.1 h1 ▸ List.mem_filter.2 ⟨ho, decide_eq_true hlt⟩)
    have hlen : o.length = Nat.card (MulAction.orbit (P.toSubgroupAt rfl hP) γ) :=
      ((List.perm_ext_iff_of_nodup ((List.nodup_flatten.1
        (hpart.1.nodup_iff.2 List.nodup_range)).1 o ho) (schreierOrbit_nodup_points P γ.val)).2
        fun u => by rw [(hpart.2 o ho).2 γ hγo u, PermGroupGen.toSubgroupAt_rfl,
          mem_orbitPoints_iff P hP γ.isLt u]).length_eq.trans
        (orbitPoints_length_eq_card rfl hP γ.isLt)
    rw [Fintype.card_fin]
    omega

/-- **Case 2b non-giant coherent-configuration reduction:** for any valid transitive non-giant
group `Porb` on `Fin k` with `d := transitivityDegree Porb`, we have `1 ≤ d`, `d + 2 ≤ k`,
`¬ alternatingGroup (Fin k) ≤ Porb`, exact `d`-transitivity (and failure of `(d + 1)`-transitivity),
and the `(d - 1)`-point-fixed tail group `Q := restrictGroup ... (kernel Porb (List.range (d - 1)))`
satisfies the exact tail-stabilizer correspondence with `Porb` while inducing a homogeneous
non-clique classical coherent configuration `orbitalColorOf Q`. -/
theorem classifyAggCase_case2b_coherent {k : ℕ} {Porb : PermGroupGen}
    (hPorb_deg : Porb.deg = k) (hPorb_val : Porb.Valid)
    (htr : MulAction.IsPretransitive (Porb.toSubgroupAt hPorb_deg hPorb_val) (Fin k))
    (hng : Giant.isGiant Porb ≠ true) :
    let PΦ := Porb.toSubgroupAt hPorb_deg hPorb_val
    let d := transitivityDegree Porb
    let Q := restrictGroup ((List.range (k - (d - 1))).map ((d - 1) + ·))
      (kernel Porb (List.range (d - 1)))
    1 ≤ d ∧ d + 2 ≤ k ∧ ¬ alternatingGroup (Fin k) ≤ PΦ ∧
      MulAction.IsMultiplyPretransitive PΦ (Fin k) d ∧
      ¬ MulAction.IsMultiplyPretransitive PΦ (Fin k) (d + 1) ∧
      ∃ (hQ_deg : Q.deg = k - (d - 1)) (hQ_val : Q.Valid),
        (∀ σ ∈ PΦ, (∀ i : Fin k, i.val < d - 1 → σ i = i) →
          ∃ τ ∈ Q.toSubgroupAt hQ_deg hQ_val,
            ∀ x : Fin (k - (d - 1)), (τ x).val + (d - 1) = (σ ⟨d - 1 + x.val, by omega⟩).val) ∧
        (∀ τ ∈ Q.toSubgroupAt hQ_deg hQ_val,
          ∃ σ ∈ PΦ, (∀ i : Fin k, i.val < d - 1 → σ i = i) ∧
            ∀ x : Fin (k - (d - 1)), (τ x).val + (d - 1) = (σ ⟨d - 1 + x.val, by omega⟩).val) ∧
        let c : Fin (k - (d - 1)) → Fin (k - (d - 1)) → ℕ :=
          fun u v => orbitalColorOf Q u.val v.val
        Cslib.Combinatorics.CoherentConfig.IsCoherent2 c ∧ (∀ x y, c x x = c y y) ∧
          ∃ u v u' v', u ≠ v ∧ u' ≠ v' ∧ c u v ≠ c u' v' := by
  intro PΦ d Q
  have hd_spec := transitivityDegree_spec hPorb_deg hPorb_val
  have hnot_giant : ¬ alternatingGroup (Fin k) ≤ PΦ := fun h =>
    hng ((Giant.isGiant_eq_true_iff hPorb_deg hPorb_val).2 h)
  have hd_le2 := transitivityDegree_add_two_le_of_not_giant hPorb_deg hPorb_val hnot_giant
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun h0 =>
    hd_spec.2 (by omega) (by simpa only [d, h0] using MulAction.is_one_pretransitive_iff.2 htr)
  have hP_step := (isMultiplyPretransitive_iff_stepwise _ (by omega)).1 hd_spec.1
  obtain ⟨hQ_deg, hQ_val, hQ_mem, hQ_lift⟩ :=
    toSubgroupAt_kernel_tail_action (d := d) hPorb_deg hPorb_val (by omega)
  refine ⟨hd1, hd_le2, hnot_giant, hd_spec.1, hd_spec.2 (by omega), hQ_deg, hQ_val, hQ_mem,
    hQ_lift, orbitalColorOf_isCoherent2 hQ_deg hQ_val ?_ ?_⟩
  · rw [← MulAction.is_one_pretransitive_iff, isMultiplyPretransitive_iff_stepwise _ (by omega)]
    intro i hi j _
    obtain rfl : i = 0 := by omega
    obtain ⟨σ, hσP, hσfix, hσeq⟩ :=
      hP_step (d - 1) (by omega) ⟨d - 1 + j.val, by omega⟩ (Nat.le_add_right _ _)
    obtain ⟨τ, hτQ, hτeq⟩ := hQ_mem σ hσP hσfix
    refine ⟨τ, hτQ, fun _ hr => absurd hr (by omega), Fin.ext ?_⟩
    have h0 := hτeq ⟨0, by omega⟩
    simp only [Nat.add_zero, hσeq] at h0
    omega
  · refine fun h2 => hd_spec.2 (by omega) <| (isMultiplyPretransitive_iff_stepwise _ (by omega)).2
      fun i hi j hij => (lt_or_ge i d).elim (hP_step i · j hij) fun hid => ?_
    obtain ⟨τ, hτQ, hτ0, hτ1⟩ := (isMultiplyPretransitive_iff_stepwise _ (by omega)).1 h2 1
      (by decide) ⟨j.val - (d - 1), by omega⟩ (by dsimp only; omega)
    obtain ⟨σ, hσP, hσfix, hσeq⟩ := hQ_lift τ hτQ
    refine ⟨σ, hσP, fun r hr => (lt_or_ge r.val (d - 1)).elim (hσfix r) fun hrd => Fin.ext ?_,
      Fin.ext ?_⟩
    · have h0 := hσeq ⟨0, by omega⟩
      rw [hτ0 ⟨0, by omega⟩ Nat.zero_lt_one,
        show (⟨d - 1 + 0, by omega⟩ : Fin k) = r from Fin.ext (by dsimp only; omega)] at h0
      dsimp only at h0 ⊢
      omega
    · have h1 := hσeq ⟨1, by omega⟩
      rw [hτ1, show (⟨d - 1 + 1, by omega⟩ : Fin k) = ⟨i, by omega⟩ from
        Fin.ext (by dsimp only; omega)] at h1
      dsimp only at h1 ⊢
      omega

/-- **Master 4-way aggregation classification bridge:** for any valid `BaseAction` `(F, base)`,
`classifyAggCase F base` returns `baseGroup` denoting
`Psub := ((BaseAction.mk F base).hom hF).range` with `≤ base.length ^ 2` generators and satisfies
the exact `Perm.Certificates.Aggregate` postcondition for each of Cases 1, 2a, 2b, and 3, exposing
the orbit-action group `PΦ := ((BaseAction.mk res.baseGroup res.largeOrbit).hom hPA).range` in
Cases 2a and 2b (equated with `res.fixedBaseGroup` in Case 2a, and linked by exact transitivity
degree, non-giantness, tail-stabilizer correspondence, and homogeneous non-clique coherent orbital
coloring in Case 2b). -/
theorem classifyAggCase_spec {F : PermGroupGen} {base : List ℕ}
    (hF : (BaseAction.mk F base).Valid) :
    let res := classifyAggCase F base
    let Psub := ((BaseAction.mk F base).hom hF).range
    ∃ (hb_deg : res.baseGroup.deg = base.length) (hb_val : res.baseGroup.Valid),
      res.baseGroup.toSubgroupAt hb_deg hb_val = Psub ∧
      match res.kind with
      | .case3SmallSupp =>
          2 * Nat.card {j : Fin base.length // 1 < Nat.card (MulAction.orbit Psub j)} < base.length
      | .case1Balanced =>
          base.length ≤
              2 * Nat.card {j : Fin base.length // 1 < Nat.card (MulAction.orbit Psub j)} ∧
            Perm.Certificates.IsAdmissibleColoredPartition Finset.univ (base.length / 2)
              (Perm.Certificates.orbitColor Psub) (Perm.Certificates.orbitBlock Psub)
      | .case2aGiant =>
          res.largeOrbit.Nodup ∧ (∀ u ∈ res.largeOrbit, u < base.length) ∧
            base.length < 2 * res.largeOrbit.length ∧
            (∃ γ : Fin base.length,
              ∀ u : Fin base.length, u.val ∈ res.largeOrbit ↔ u ∈ MulAction.orbit Psub γ) ∧
            ∃ (hPA : (BaseAction.mk res.baseGroup res.largeOrbit).Valid)
              (hf_deg : res.fixedBaseGroup.deg = res.largeOrbit.length)
              (hf_val : res.fixedBaseGroup.Valid),
              let PΦ := ((BaseAction.mk res.baseGroup res.largeOrbit).hom hPA).range
              res.fixedBaseGroup.toSubgroupAt hf_deg hf_val = PΦ ∧
                alternatingGroup (Fin res.largeOrbit.length) ≤ PΦ
      | .case2bNonGiant =>
          res.largeOrbit.Nodup ∧ (∀ u ∈ res.largeOrbit, u < base.length) ∧
            base.length < 2 * res.largeOrbit.length ∧
            1 ≤ res.transitivityDeg ∧ res.transitivityDeg + 2 ≤ res.largeOrbit.length ∧
            (∃ γ : Fin base.length,
              ∀ u : Fin base.length, u.val ∈ res.largeOrbit ↔ u ∈ MulAction.orbit Psub γ) ∧
            ∃ (hPA : (BaseAction.mk res.baseGroup res.largeOrbit).Valid)
              (hf_deg : res.fixedBaseGroup.deg =
                res.largeOrbit.length - (res.transitivityDeg - 1))
              (hf_val : res.fixedBaseGroup.Valid),
              let PΦ := ((BaseAction.mk res.baseGroup res.largeOrbit).hom hPA).range
              ¬ alternatingGroup (Fin res.largeOrbit.length) ≤ PΦ ∧
                MulAction.IsMultiplyPretransitive PΦ (Fin res.largeOrbit.length)
                  res.transitivityDeg ∧
                ¬ MulAction.IsMultiplyPretransitive PΦ (Fin res.largeOrbit.length)
                  (res.transitivityDeg + 1) ∧
                (∀ σ ∈ PΦ, (∀ i : Fin res.largeOrbit.length,
                    i.val < res.transitivityDeg - 1 → σ i = i) →
                  ∃ τ ∈ res.fixedBaseGroup.toSubgroupAt hf_deg hf_val,
                    ∀ x : Fin (res.largeOrbit.length - (res.transitivityDeg - 1)),
                      (τ x).val + (res.transitivityDeg - 1) =
                        (σ ⟨res.transitivityDeg - 1 + x.val, Nat.add_lt_of_lt_sub' x.isLt⟩).val) ∧
                (∀ τ ∈ res.fixedBaseGroup.toSubgroupAt hf_deg hf_val,
                  ∃ σ ∈ PΦ, (∀ i : Fin res.largeOrbit.length,
                      i.val < res.transitivityDeg - 1 → σ i = i) ∧
                    ∀ x : Fin (res.largeOrbit.length - (res.transitivityDeg - 1)),
                      (τ x).val + (res.transitivityDeg - 1) =
                        (σ ⟨res.transitivityDeg - 1 + x.val, Nat.add_lt_of_lt_sub' x.isLt⟩).val) ∧
                let c : Fin (res.largeOrbit.length - (res.transitivityDeg - 1)) →
                    Fin (res.largeOrbit.length - (res.transitivityDeg - 1)) → ℕ :=
                  fun u v => orbitalColorOf res.fixedBaseGroup u.val v.val
                Cslib.Combinatorics.CoherentConfig.IsCoherent2 c ∧ (∀ x y, c x x = c y y) ∧
                  ∃ u v u' v', u ≠ v ∧ u' ≠ v' ∧ c u v ≠ c u' v' := by
  dsimp only
  generalize hres : classifyAggCase F base = res
  dsimp only [classifyAggCase] at hres
  set P := restrictGroup base F
  have hP_deg : P.deg = base.length := restrictGroup_deg base F
  have hP_val : P.Valid := generate_valid hF.restrictGroupRaw_valid
  have hP_eq : P.toSubgroupAt hP_deg hP_val = ((BaseAction.mk F base).hom hF).range :=
    (toSubgroupAt_generate (restrictGroupRaw_deg base F) hF.restrictGroupRaw_valid).trans
      (BaseAction.range_hom_eq ⟨F, base⟩ hF).symm
  have hsupp_len := hP_eq ▸ aggSupport_length_eq_card hP_deg hP_val
  set bigOrbs := (orbits P (List.range base.length)).filter fun o =>
    decide (base.length < 2 * o.length)
  by_cases h3 : decide (2 * (aggSupport P).length < base.length) = true
  · simp only [h3, ↓reduceIte] at hres
    subst hres
    exact ⟨hP_deg, hP_val, hP_eq, hsupp_len ▸ of_decide_eq_true h3⟩
  · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hres
    by_cases h1 : bigOrbs.isEmpty = true
    · simp only [h1, ↓reduceIte] at hres
      subst hres
      have hge := Nat.le_of_not_lt (hsupp_len ▸ of_decide_eq_false (Bool.eq_false_iff.2 h3))
      exact ⟨hP_deg, hP_val, hP_eq, hge,
        hP_eq ▸ classifyAggCase_case1_valid hP_deg hP_val (hP_eq.symm ▸ hge) h1⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hres
      obtain ⟨horb_mem, hbig_len⟩ := List.mem_filter.1 (List.getD_eq_getElem bigOrbs []
        (List.length_pos_of_ne_nil (List.isEmpty_eq_false_iff.1 (Bool.eq_false_iff.2 h1))) ▸
          List.getElem_mem _)
      obtain ⟨hnd, hlt, hPA, γ, hγ, hPorb_eq, htr⟩ := restrictOrbit_spec hP_deg hP_val horb_mem
      by_cases hg : Giant.isGiant (restrictGroup (bigOrbs.getD 0 []) P) = true
      · simp only [hg, ↓reduceIte] at hres
        subst hres
        exact ⟨hP_deg, hP_val, hP_eq, hnd, hlt, of_decide_eq_true hbig_len,
          ⟨γ, fun u => hP_eq ▸ hγ u⟩, hPA, restrictGroup_deg _ P,
          generate_valid hPA.restrictGroupRaw_valid, hPorb_eq,
          hPorb_eq ▸ (Giant.isGiant_eq_true_iff _ _).1 hg⟩
      · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hres
        subst hres
        obtain ⟨hd1, hd_le2, hngP, hd_tr, hd_ntr, hQ_deg, hQ_val, hQ_mem, hQ_lift, hcoh⟩ :=
          classifyAggCase_case2b_coherent (restrictGroup_deg _ P)
            (generate_valid hPA.restrictGroupRaw_valid) (hPorb_eq.symm ▸ htr) hg
        exact ⟨hP_deg, hP_val, hP_eq, hnd, hlt, of_decide_eq_true hbig_len, hd1, hd_le2,
          ⟨γ, fun u => hP_eq ▸ hγ u⟩, hPA, hQ_deg, hQ_val, hPorb_eq ▸ hngP, hPorb_eq ▸ hd_tr,
          hPorb_eq ▸ hd_ntr, hPorb_eq ▸ hQ_mem, hPorb_eq ▸ hQ_lift, hcoh⟩

/-- `aggSupport` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_aggSupport {γ : Type} {encIn : γ ↪ List Bool}
    {P : γ → PermGroupGen} (hP : ComputableInPolyTime P encIn encPermGroupGen) :
    ComputableInPolyTime (fun x => aggSupport (P x)) encIn (encList encUnary) := by
  have hlt : ComputableInPolyTime (fun p : γ × ℕ => decide (1 < (orbitPoints (P p.1) p.2).length))
      (encProd encIn encUnary) encBool := unary_lt' (const 1) (by fun_prop)
  polytime [aggSupport]

/-- `orbitColorOf` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_orbitColorOf {γ : Type} {encIn : γ ↪ List Bool}
    {P : γ → PermGroupGen} {j : γ → ℕ}
    (hP : ComputableInPolyTime P encIn encPermGroupGen)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => orbitColorOf (P x) (j x)) encIn encUnary := by
  polytime [orbitColorOf]

/-- `orbitBlockOf` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_orbitBlockOf {γ : Type} {encIn : γ ↪ List Bool}
    {P : γ → PermGroupGen} {j : γ → ℕ}
    (hP : ComputableInPolyTime P encIn encPermGroupGen)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => orbitBlockOf (P x) (j x)) encIn (encList encUnary) := by
  polytime [orbitBlockOf]

/-- `orbitalColorOf` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_orbitalColorOf {γ : Type} {encIn : γ ↪ List Bool}
    {Q : γ → PermGroupGen} {u v : γ → ℕ}
    (hQ : ComputableInPolyTime Q encIn encPermGroupGen)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => orbitalColorOf (Q x) (u x) (v x)) encIn encUnary := by
  polytime [orbitalColorOf]

/-- `classifyAggCase` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_classifyAggCase {γ : Type} {encIn : γ ↪ List Bool}
    {F : γ → PermGroupGen} {base : γ → List ℕ}
    (hF : ComputableInPolyTime F encIn encPermGroupGen)
    (hb : ComputableInPolyTime base encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => classifyAggCase (F x) (base x)) encIn encAggClassification := by
  have h2lt : ComputableInPolyTime
      (fun x => decide (2 * (aggSupport (restrictGroup (base x) (F x))).length <
        (base x).length)) encIn encBool := unary_lt' (by polytime) (by fun_prop)
  have horb_lt : ComputableInPolyTime
      (fun p : γ × List ℕ => decide ((base p.1).length < 2 * p.2.length))
      (encProd encIn (encList encUnary)) encBool := unary_lt' (by fun_prop) (by polytime)
  polytime [classifyAggCase]

end Cslib.Algorithms.GraphIsomorphism.Babai.Certificates
