/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Contracts
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Giant.PolyTime
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.PermRep
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Sims.Ops
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.GroupTheory.Perm.Certificates.Local
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.GroupTheory.Perm.Basic

import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Sims.PolyTime
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Local Certificates and Beard Steps for Babai's Algorithm

This module is an **intermediate prerequisite step** toward Babai's quasipolynomial graph
isomorphism algorithm (`https://github.com/cslib-community/cslib-frontier/issues/23324`;
[Babai2017GraphIsomorphism]). Building natively on `Turing.MultiTapeTM.ComputableInPolyTime`,
`Sims.Ops`, `Sims.PolyTime`, `Giant.PolyTime`, and `Cslib.GroupTheory.Perm.Certificates.Local`, it
implements and certifies the local-certificate and beard-enlargement routines while unconditionally
maintaining the Schreier-Sims generator-count bound `gens.length ≤ deg ^ 2`:

* **Test-set stabilizers (`testSetFinset`, `testSetEquiv`, `testSetStabilizer`):** constructs a
  `≤ deg ^ 2` strong generating set for the exact setwise stabilizer `stabA φ A` of any
  duplicate-free test set `A ⊆ base` under a giant `BaseAction`, lifting
  `(Sym(A) × Sym(base \ A)) ∩ φ(G)` via `Sims.lift` alongside `Sims.kernel`.
* **Beard steps and local certificates (`ConcreteBeardState`, `BeardEnlargeResult`, `beardInit`,
  `beardEnlarge`, `preservesStringOn`, `extractFullCert`, `extractNonFullCert`, `verifyFullCert`,
  `verifyNonFullCert`):** certifies polynomial-time beard enlargement (`beardStep.window`,
  `psiA.ker`, affected points), fullness and non-fullness certificate extraction, unconditional
  soundness (`verifyFullCert_sound`, `verifyNonFullCert_sound`), and completeness under
  `Perm.Certificates.Thresholds` (`verifyFullCert_extractFullCert`,
  `verifyNonFullCert_extractNonFullCert`).

## Main definitions

* `Cslib.Algorithms.GraphIsomorphism.Babai.Certificates.testSetFinset`, `testSetEquiv`,
  `testSetStabilizer`: test-set decoding and polynomial-time setwise stabilizer for giant actions.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Certificates.ConcreteBeardState`,
  `encConcreteBeardState`, `BeardEnlargeResult`, `encBeardEnlargeResult`, `beardInit`,
  `beardEnlarge`, `preservesStringOn`, `extractFullCert`, `extractNonFullCert`, `verifyFullCert`,
  `verifyNonFullCert`, `stabAEmbed`: concrete beard states, enlargement steps, and local-certificate
  verifiers.

## Main results

* `Cslib.Algorithms.GraphIsomorphism.Babai.Certificates.testSetStabilizer_gens_length_le`,
  `toSubgroup_testSetStabilizer`, `computableInPolyTime_testSetStabilizer`: generator cap, exact
  `stabA` bridge, and polytime certificate for `testSetStabilizer`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Certificates.stabAEmbed_injective`,
  `map_top_stabAEmbed`: external-module interface for `stabAEmbed`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Certificates.isGiant_iff_isGiantOn`,
  `isAffectedPoint_iff_mem_aff`, `toSubgroup_psiAKernel`, `beardEnlarge_spec`,
  `preservesStringOn_eq_true_iff`, `toSubgroup_extractFullCert`, `toSubgroup_extractNonFullCert`,
  `verifyFullCert_sound`, `verifyFullCert_extractFullCert`, `verifyNonFullCert_sound`,
  `verifyNonFullCert_extractNonFullCert`: exact soundness, completeness, and `Certificates.Local`
  bridges.

## References

* Native `Turing.MultiTapeTM` polynomial-time local-certificate and beard layer bridging `Sims.Ops`,
  `Sims.PolyTime`, and `Giant.PolyTime` to `Cslib.GroupTheory.Perm.Certificates.Local` (which adapts
  Troy Lee's Apache-2.0 Lean 4 formalization [Lee2026GraphIso],
  `https://github.com/troyjlee/graph-iso-lean`, license: Apache-2.0, commit
  `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`, specifically
  lean/GraphIso/Certificates/{Basic,Beard,Local}.lean and lean/GraphIso/CertProg/; no external code
  is copied in this module).
* [Babai2017GraphIsomorphism]: Section 10.1 (tracking issue
  `https://github.com/cslib-community/cslib-frontier/issues/23324`).
* [DixonMortimer1996]: permutation-group stabilizers and strong generating sets.
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.Babai.Certificates

open Equiv Turing.MultiTapeTM ComputableInPolyTime Cslib.GroupTheory
open Cslib.Algorithms.GraphIsomorphism.Babai.Sims
open Cslib.Algorithms.GraphIsomorphism.Babai.Giant
open Cslib.GroupTheory.Perm Cslib.GroupTheory.Perm.AltQuotient
open scoped Pointwise

/-! ### 1. Test-set decoding and polynomial-time setwise stabilizer (`stabA`) -/

/-- Decode a concrete test-set list `testSet` inside `base` as a `Finset (Fin base.length)`. -/
@[expose] def testSetFinset (base testSet : List ℕ) : Finset (Fin base.length) :=
  Finset.univ.filter fun j => base.getD j.val 0 ∈ testSet

/-- Membership characterization for `testSetFinset`. -/
@[simp, scoped grind =] theorem mem_testSetFinset (base testSet : List ℕ) (j : Fin base.length) :
    j ∈ testSetFinset base testSet ↔ base.getD j.val 0 ∈ testSet := by
  simp only [testSetFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Bijection `Fin testSet.length ≃ testSetFinset base testSet` for a duplicate-free test set
contained in a duplicate-free `base`. -/
def testSetEquiv {base testSet : List ℕ} (hb : base.Nodup) (ht : testSet.Nodup)
    (hsub : ∀ a ∈ testSet, a ∈ base) :
    Fin testSet.length ≃ testSetFinset base testSet where
  toFun i :=
    ⟨⟨base.idxOf testSet[i.val], List.idxOf_lt_length_of_mem (hsub _ (List.getElem_mem i.isLt))⟩,
      by
        rw [mem_testSetFinset, List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem
          (hsub _ (List.getElem_mem i.isLt))), List.getElem_idxOf]
        exact List.getElem_mem i.isLt⟩
  invFun a :=
    ⟨testSet.idxOf (base.getD a.val.val 0),
      List.idxOf_lt_length_of_mem ((mem_testSetFinset base testSet a.val).1 a.property)⟩
  left_inv i := Fin.ext (by
    have hlt := List.idxOf_lt_length_of_mem (hsub _ (List.getElem_mem i.isLt))
    dsimp only
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]
    exact ht.idxOf_getElem i.val i.isLt)
  right_inv a := Subtype.ext (Fin.ext (by
    have hmem := (mem_testSetFinset base testSet a.val).1 a.property
    dsimp only
    rw [List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem),
      List.getD_eq_getElem _ _ a.val.isLt]
    exact hb.idxOf_getElem a.val.val a.val.isLt))

/-- Evaluation of `testSetEquiv` as a base index. -/
@[simp, scoped grind =] theorem testSetEquiv_apply_val {base testSet : List ℕ} (hb : base.Nodup)
    (ht : testSet.Nodup) (hsub : ∀ a ∈ testSet, a ∈ base) (i : Fin testSet.length) :
    ((testSetEquiv hb ht hsub i : Fin base.length) : ℕ) =
      (testSet.map base.idxOf).getD i.val 0 := by
  have hi : i.val < (testSet.map base.idxOf).length := by
    simpa only [List.length_map] using i.isLt
  rw [List.getD_eq_getElem _ _ hi, List.getElem_map]
  rfl

/-- Cardinality of `testSetFinset base testSet` equals `testSet.length`. -/
@[scoped grind =] theorem card_testSetFinset {base testSet : List ℕ} (hb : base.Nodup)
    (ht : testSet.Nodup) (hsub : ∀ a ∈ testSet, a ∈ base) :
    (testSetFinset base testSet).card = testSet.length := by
  have he := Fintype.card_congr (testSetEquiv hb ht hsub)
  simpa only [Fintype.card_fin, Fintype.card_coe] using he.symm

private def subsetThreeCycles (m : ℕ) (idx : List ℕ) : List FinPerm :=
  (List.range (idx.length - 2)).map fun j =>
    threeCyclePerm m (idx.getD 0 0) (idx.getD 1 0) (idx.getD (j + 2) 0)

private def setwiseStabBaseGens (Gbase : PermGroupGen) (idxA idxB : List ℕ) : List FinPerm :=
  let m := Gbase.deg
  let cycA := subsetThreeCycles m idxA
  let cycB := subsetThreeCycles m idxB
  let swA0 := swapPerm m (idxA.getD 0 0) (idxA.getD 1 0)
  let swB0 := swapPerm m (idxB.getD 0 0) (idxB.getD 1 0)
  let dbl :=
    if decide (2 ≤ idxA.length) && decide (2 ≤ idxB.length) then [swA0.comp swB0] else []
  let swA := if decide (2 ≤ idxA.length) && mem Gbase swA0 then [swA0] else []
  let swB := if decide (2 ≤ idxB.length) && mem Gbase swB0 then [swB0] else []
  cycA ++ cycB ++ dbl ++ swA ++ swB

private def testSetStabilizerRaw (act : BaseAction) (testSet : List ℕ) : PermGroupGen :=
  let ker := kernel act.group act.base
  let Gbase := restrictGroupRaw act.base act.group
  let comp := act.base.filter fun u => !decide (u ∈ testSet)
  let idxA := testSet.map act.base.idxOf
  let idxB := comp.map act.base.idxOf
  ⟨act.group.deg, ker.gens ++ (setwiseStabBaseGens Gbase idxA idxB).map (lift act.group act.base)⟩

/-- Strong generating set (with `≤ act.group.deg ^ 2` generators) for the setwise stabilizer
`stabA φ A` of `testSet ⊆ act.base` under a giant `BaseAction`. -/
def testSetStabilizer (act : BaseAction) (testSet : List ℕ) : PermGroupGen :=
  generate (testSetStabilizerRaw act testSet)

/-- Degree of `testSetStabilizer act testSet` equals `act.group.deg`. -/
@[simp, scoped grind =] theorem testSetStabilizer_deg (act : BaseAction) (testSet : List ℕ) :
    (testSetStabilizer act testSet).deg = act.group.deg := by
  simp only [testSetStabilizer, testSetStabilizerRaw, generate_deg]

/-- `testSetStabilizer act testSet` unconditionally satisfies `gens.length ≤ act.group.deg ^ 2`. -/
theorem testSetStabilizer_gens_length_le (act : BaseAction) (testSet : List ℕ) :
    (testSetStabilizer act testSet).gens.length ≤ act.group.deg ^ 2 :=
  generate_gens_length_le _

@[local fun_prop] private theorem computableInPolyTime_subsetThreeCycles {γ : Type}
    {encIn : γ ↪ List Bool} {m : γ → ℕ} {idx : γ → List ℕ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hidx : ComputableInPolyTime idx encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => subsetThreeCycles (m x) (idx x))
      encIn (encList encFinPerm) := by
  polytime [subsetThreeCycles]

@[local fun_prop] private theorem computableInPolyTime_setwiseStabBaseGens {γ : Type}
    {encIn : γ ↪ List Bool} {Gbase : γ → PermGroupGen} {idxA idxB : γ → List ℕ}
    (hG : ComputableInPolyTime Gbase encIn encPermGroupGen)
    (hA : ComputableInPolyTime idxA encIn (encList encUnary))
    (hB : ComputableInPolyTime idxB encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => setwiseStabBaseGens (Gbase x) (idxA x) (idxB x))
      encIn (encList encFinPerm) := by
  have hleA : ComputableInPolyTime (fun x => decide (2 ≤ (idxA x).length)) encIn encBool :=
    unary_le' (const 2) (by fun_prop)
  have hleB : ComputableInPolyTime (fun x => decide (2 ≤ (idxB x).length)) encIn encBool :=
    unary_le' (const 2) (by fun_prop)
  polytime [setwiseStabBaseGens]

/-- `testSetStabilizer` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_testSetStabilizer {γ : Type} {encIn : γ ↪ List Bool}
    {act : γ → BaseAction} {testSet : γ → List ℕ}
    (hact : ComputableInPolyTime act encIn encBaseAction)
    (htest : ComputableInPolyTime testSet encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => testSetStabilizer (act x) (testSet x))
      encIn encPermGroupGen := by
  have hidxA : ComputableInPolyTime (fun x => (testSet x).map (act x).base.idxOf)
      encIn (encList encUnary) :=
    mapWithInput htest (idxOfWithInput (by fun_prop) (snd encIn encUnary))
  have hcomp : ComputableInPolyTime
      (fun x => (act x).base.filter fun u => !decide (u ∈ testSet x))
      encIn (encList encUnary) := by polytime
  have hidxB : ComputableInPolyTime
      (fun x => ((act x).base.filter fun u => !decide (u ∈ testSet x)).map (act x).base.idxOf)
      encIn (encList encUnary) :=
    mapWithInput hcomp (idxOfWithInput (by fun_prop) (snd encIn encUnary))
  polytime [testSetStabilizer, testSetStabilizerRaw]

private theorem swap_smul_finset_eq {m : ℕ} (A : Finset (Fin m)) (x y : Fin m)
    (hxy : x ∈ A ↔ y ∈ A) : Equiv.swap x y • A = A := by
  have hmem (z : Fin m) : Equiv.swap x y z ∈ A ↔ z ∈ A := by
    by_cases hzx : z = x
    · subst hzx; rw [Equiv.swap_apply_left]; exact hxy.symm
    · by_cases hzy : z = y
      · subst hzy; rw [Equiv.swap_apply_right]; exact hxy
      · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
  ext z; rw [Finset.mem_smul_finset]
  exact ⟨fun ⟨w, hw, hzw⟩ => hzw ▸ (hmem w).2 hw, fun hz =>
    ⟨Equiv.swap x y z, (hmem z).2 hz, by simp only [Perm.smul_def, Equiv.swap_apply_self]⟩⟩

private theorem map_idxOf_props {base l : List ℕ} (hnd : l.Nodup) (hsub : ∀ a ∈ l, a ∈ base) :
    (l.map base.idxOf).Nodup ∧
      ∀ i < (l.map base.idxOf).length, (l.map base.idxOf).getD i 0 < base.length := by
  refine ⟨hnd.map_on fun a ha b hb heq => ?_, fun i hi => ?_⟩
  · rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem (hsub a ha)),
      ← List.getElem_idxOf (List.idxOf_lt_length_of_mem (hsub b hb))]
    simp only [heq]
  · rw [List.getD_eq_getElem _ _ hi]
    obtain ⟨a, ha, hget⟩ := List.mem_map.1 (List.getElem_mem hi)
    exact hget ▸ List.idxOf_lt_length_of_mem (hsub a ha)

private theorem mem_subsetThreeCycles_spec {m : ℕ} (A : Finset (Fin m))
    {H : Subgroup (Perm (Fin m))} (hG : alternatingGroup (Fin m) ≤ H)
    {idx : List ℕ} (hnd : idx.Nodup) (hlt : ∀ i < idx.length, idx.getD i 0 < m)
    (b : Prop) (hside : ∀ i (hi : i < idx.length), (⟨idx.getD i 0, hlt i hi⟩ : Fin m) ∈ A ↔ b)
    {p : FinPerm} (hp : p ∈ subsetThreeCycles m idx) :
    ∃ (hd : p.deg = m) (hv : p.Valid), p.toPermAt hd hv ∈ H ∧ p.toPermAt hd hv • A = A := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
  have hltj : j + 2 < idx.length := by have := List.mem_range.1 hj; omega
  have hne : ∀ (a b : ℕ) (ha : a < idx.length) (hb : b < idx.length), a ≠ b →
      (⟨idx.getD a 0, hlt a ha⟩ : Fin m) ≠ ⟨idx.getD b 0, hlt b hb⟩ := by
    intro a b ha hb hab heq
    have hval : idx.getD a 0 = idx.getD b 0 := congrArg Fin.val heq
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at hval
    exact hab (hnd.getElem_inj_iff.1 hval)
  refine ⟨threeCyclePerm_deg _ _ _ _, threeCyclePerm_valid _ _ _ _, ?_, ?_⟩
  · rw [toPermAt_threeCyclePerm (hlt 0 (by omega)) (hlt 1 (by omega)) (hlt _ hltj)]
    exact hG (by rw [Perm.mem_alternatingGroup, Perm.sign_mul,
      Perm.sign_swap (hne 0 1 (by omega) (by omega) (by omega)),
      Perm.sign_swap (hne 0 (j + 2) (by omega) hltj (by omega))]; decide)
  · rw [toPermAt_threeCyclePerm (hlt 0 (by omega)) (hlt 1 (by omega)) (hlt _ hltj), mul_smul,
      swap_smul_finset_eq A _ _ ((hside 0 (by omega)).trans (hside _ hltj).symm),
      swap_smul_finset_eq A _ _ ((hside 0 (by omega)).trans (hside 1 (by omega)).symm)]

private theorem ofSubtype_swap_eq {m : ℕ} {P : Fin m → Prop} [DecidablePred P] (a b : Subtype P) :
    Perm.ofSubtype (Equiv.swap a b) = Equiv.swap (a : Fin m) (b : Fin m) := by
  ext x
  by_cases hx : P x
  · rw [Perm.ofSubtype_apply_of_mem _ hx]
    by_cases hxa : x = a
    · subst hxa; rw [show (⟨a.val, hx⟩ : Subtype P) = a from Subtype.ext rfl,
        Equiv.swap_apply_left, Equiv.swap_apply_left]
    · by_cases hxb : x = b
      · subst hxb; rw [show (⟨b.val, hx⟩ : Subtype P) = b from Subtype.ext rfl,
          Equiv.swap_apply_right, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hxa (congrArg Subtype.val h))
          (fun h => hxb (congrArg Subtype.val h)), Equiv.swap_apply_of_ne_of_ne hxa hxb]
  · rw [Perm.ofSubtype_apply_of_not_mem _ hx,
      Equiv.swap_apply_of_ne_of_ne (fun h => hx (by rw [h]; exact a.property))
        (fun h => hx (by rw [h]; exact b.property))]

private theorem ofSubtype_alternating_le {m : ℕ} (P : Fin m → Prop) [DecidablePred P]
    [Fintype (Subtype P)] {k : ℕ} (e : Fin k ≃ Subtype P) {S : Subgroup (Perm (Fin m))}
    (h3 : ∀ (j : ℕ) (hj : j + 2 < k),
      Equiv.swap (e ⟨0, by omega⟩ : Fin m) (e ⟨1, by omega⟩ : Fin m) *
        Equiv.swap (e ⟨0, by omega⟩ : Fin m) (e ⟨j + 2, hj⟩ : Fin m) ∈ S) :
    ∀ τ : Perm (Subtype P), τ ∈ alternatingGroup (Subtype P) → Perm.ofSubtype τ ∈ S := by
  have hswap (a b : Fin k) : e.permCongr (Equiv.swap a b) = Equiv.swap (e a) (e b) :=
    Equiv.ext fun z => by rw [Equiv.permCongr_apply, e.injective.map_swap, Equiv.apply_symm_apply]
  have hle : alternatingGroup (Fin k) ≤
      (S.comap (Perm.ofSubtype.comp (Equiv.permCongrHom e).toMonoidHom)) := by
    rw [alternatingGroup_le_iff_threeCycles]
    intro j hj
    rw [Subgroup.mem_comap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      show Equiv.permCongrHom e _ = Equiv.permCongr e _ from rfl,
      Equiv.permCongr_mul, hswap, hswap, map_mul, ofSubtype_swap_eq, ofSubtype_swap_eq]
    exact h3 j hj
  intro τ hτ
  have hmem : Equiv.permCongr e.symm τ ∈ alternatingGroup (Fin k) := by
    rw [Perm.mem_alternatingGroup, Perm.sign_permCongr]
    exact Perm.mem_alternatingGroup.1 hτ
  have hres : Perm.ofSubtype (Equiv.permCongr e (Equiv.permCongr e.symm τ)) ∈ S := hle hmem
  rwa [← Equiv.permCongr_symm, Equiv.apply_symm_apply] at hres

private theorem odd_swap_mul_even {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (e : Fin k ≃ α) {τ : Perm α} (hodd : Perm.sign τ = -1) :
    ∃ hk : 2 ≤ k,
      Equiv.swap (e ⟨0, by omega⟩) (e ⟨1, by omega⟩) * τ ∈ alternatingGroup α ∧
      τ * Equiv.swap (e ⟨0, by omega⟩) (e ⟨1, by omega⟩) ∈ alternatingGroup α := by
  have hk : 2 ≤ k := by
    by_contra hlt
    have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.1
      (by rw [← Fintype.card_congr e, Fintype.card_fin]; omega)
    rw [Subsingleton.elim τ 1, map_one] at hodd
    exact absurd hodd (by decide)
  have hne : e ⟨0, by omega⟩ ≠ e ⟨1, by omega⟩ := fun h => by
    have := congrArg Fin.val (e.injective h); dsimp only at this; omega
  exact ⟨hk,
    by rw [Perm.mem_alternatingGroup, Perm.sign_mul, Perm.sign_swap hne, hodd]; decide,
    by rw [Perm.mem_alternatingGroup, Perm.sign_mul, hodd, Perm.sign_swap hne]; decide⟩

private theorem mem_of_setwiseStab_gens {m : ℕ} (A : Finset (Fin m))
    {H S : Subgroup (Perm (Fin m))} (hgiant : alternatingGroup (Fin m) ≤ H)
    {kA kB : ℕ} (eA : Fin kA ≃ {x : Fin m // x ∈ A}) (eB : Fin kB ≃ {x : Fin m // x ∉ A})
    (h3A : ∀ (j : ℕ) (hj : j + 2 < kA),
      Equiv.swap (eA ⟨0, by omega⟩ : Fin m) (eA ⟨1, by omega⟩ : Fin m) *
        Equiv.swap (eA ⟨0, by omega⟩ : Fin m) (eA ⟨j + 2, hj⟩ : Fin m) ∈ S)
    (h3B : ∀ (j : ℕ) (hj : j + 2 < kB),
      Equiv.swap (eB ⟨0, by omega⟩ : Fin m) (eB ⟨1, by omega⟩ : Fin m) *
        Equiv.swap (eB ⟨0, by omega⟩ : Fin m) (eB ⟨j + 2, hj⟩ : Fin m) ∈ S)
    (hdbl : ∀ (hA2 : 2 ≤ kA) (hB2 : 2 ≤ kB),
      Equiv.swap (eA ⟨0, by omega⟩ : Fin m) (eA ⟨1, by omega⟩ : Fin m) *
        Equiv.swap (eB ⟨0, by omega⟩ : Fin m) (eB ⟨1, by omega⟩ : Fin m) ∈ S)
    (hswA : ∀ (hA2 : 2 ≤ kA),
      Equiv.swap (eA ⟨0, by omega⟩ : Fin m) (eA ⟨1, by omega⟩ : Fin m) ∈ H →
        Equiv.swap (eA ⟨0, by omega⟩ : Fin m) (eA ⟨1, by omega⟩ : Fin m) ∈ S)
    (hswB : ∀ (hB2 : 2 ≤ kB),
      Equiv.swap (eB ⟨0, by omega⟩ : Fin m) (eB ⟨1, by omega⟩ : Fin m) ∈ H →
        Equiv.swap (eB ⟨0, by omega⟩ : Fin m) (eB ⟨1, by omega⟩ : Fin m) ∈ S)
    {σ : Perm (Fin m)} (hσH : σ ∈ H) (hσA : σ • A = A) : σ ∈ S := by
  have hA (x : Fin m) : σ x ∈ A ↔ x ∈ A := by
    simpa only [Perm.smul_def, hσA] using Finset.smul_mem_smul_finset_iff (a := σ) (b := x) (s := A)
  set τA := σ.subtypePerm hA
  set τB := σ.subtypePerm (p := fun x => x ∉ A) fun x => not_congr (hA x)
  have hsplit : σ = Perm.ofSubtype τA * Perm.ofSubtype τB := by
    ext x
    rw [Perm.mul_apply]
    by_cases hx : x ∈ A
    · rw [Perm.ofSubtype_apply_of_not_mem (p := fun y => y ∉ A) τB (not_not.2 hx),
        Perm.ofSubtype_apply_of_mem (p := fun y => y ∈ A) τA hx, Perm.subtypePerm_apply]
    · rw [Perm.ofSubtype_apply_of_mem (p := fun y => y ∉ A) τB hx, Perm.subtypePerm_apply,
        Perm.ofSubtype_apply_of_not_mem (p := fun y => y ∈ A) τA fun h => hx ((hA x).1 h)]
  have hAltA := ofSubtype_alternating_le (fun x => x ∈ A) eA h3A
  have hAltB := ofSubtype_alternating_le (fun x => x ∉ A) eB h3B
  have hodd_H (hneg : Perm.sign σ = -1) (p : Perm (Fin m)) : p ∈ H := by
    rcases Int.units_eq_one_or (Perm.sign p) with h1 | hm1
    · exact hgiant (Perm.mem_alternatingGroup.2 h1)
    · simpa only [← mul_assoc, inv_mul_cancel, one_mul] using H.mul_mem (H.inv_mem hσH)
        (hgiant (show σ * p ∈ alternatingGroup (Fin m) from Perm.mem_alternatingGroup.2
          (by rw [Perm.sign_mul, hneg, hm1, neg_mul_neg, one_mul])))
  have hsign : Perm.sign σ = Perm.sign τA * Perm.sign τB := by
    rw [hsplit, map_mul, Perm.sign_ofSubtype, Perm.sign_ofSubtype]
  rcases Int.units_eq_one_or (Perm.sign τA) with h1A | hm1A <;>
    rcases Int.units_eq_one_or (Perm.sign τB) with h1B | hm1B
  · exact hsplit ▸ S.mul_mem (hAltA τA (Perm.mem_alternatingGroup.2 h1A))
      (hAltB τB (Perm.mem_alternatingGroup.2 h1B))
  · obtain ⟨hB2, hevB, -⟩ := odd_swap_mul_even eB hm1B
    exact hsplit ▸ S.mul_mem (hAltA τA (Perm.mem_alternatingGroup.2 h1A))
      (by simpa only [map_mul, ofSubtype_swap_eq, ← mul_assoc, Equiv.swap_mul_self, one_mul] using
        S.mul_mem (hswB hB2 (hodd_H (by rw [hsign, h1A, hm1B, one_mul]) _)) (hAltB _ hevB))
  · obtain ⟨hA2, hevA, -⟩ := odd_swap_mul_even eA hm1A
    exact hsplit ▸ S.mul_mem
      (by simpa only [map_mul, ofSubtype_swap_eq, ← mul_assoc, Equiv.swap_mul_self, one_mul] using
        S.mul_mem (hswA hA2 (hodd_H (by rw [hsign, hm1A, h1B, mul_one]) _)) (hAltA _ hevA))
      (hAltB τB (Perm.mem_alternatingGroup.2 h1B))
  · obtain ⟨hA2, -, hevA⟩ := odd_swap_mul_even eA hm1A
    obtain ⟨hB2, hevB, -⟩ := odd_swap_mul_even eB hm1B
    simpa only [map_mul, ofSubtype_swap_eq, mul_assoc,
      ← mul_assoc (Equiv.swap (eA ⟨0, by omega⟩ : Fin m) _), Equiv.swap_mul_self, one_mul,
      ← mul_assoc (Equiv.swap (eB ⟨0, by omega⟩ : Fin m) _), ← hsplit] using
      S.mul_mem (S.mul_mem (hAltA _ hevA) (hdbl hA2 hB2)) (hAltB _ hevB)

private theorem mem_swapBaseGen_spec {act : BaseAction} (hact : act.Valid) {testSet idx : List ℕ}
    (hlt : ∀ i < idx.length, idx.getD i 0 < act.base.length) (h2 : 2 ≤ idx.length)
    (hside : (⟨idx.getD 0 0, hlt 0 (by omega)⟩ : Fin act.base.length) ∈
        testSetFinset act.base testSet ↔
      (⟨idx.getD 1 0, hlt 1 (by omega)⟩ : Fin act.base.length) ∈ testSetFinset act.base testSet)
    (hmem : mem (restrictGroupRaw act.base act.group)
      (swapPerm (restrictGroupRaw act.base act.group).deg (idx.getD 0 0) (idx.getD 1 0)) = true) :
    ∃ (hd : (swapPerm (restrictGroupRaw act.base act.group).deg
          (idx.getD 0 0) (idx.getD 1 0)).deg =
        act.base.length)
      (hv : (swapPerm (restrictGroupRaw act.base act.group).deg
          (idx.getD 0 0) (idx.getD 1 0)).Valid),
      (swapPerm (restrictGroupRaw act.base act.group).deg (idx.getD 0 0) (idx.getD 1 0)).toPermAt
        hd hv ∈ (act.hom hact).range ∧
      (swapPerm (restrictGroupRaw act.base act.group).deg (idx.getD 0 0) (idx.getD 1 0)).toPermAt
        hd hv • testSetFinset act.base testSet = testSetFinset act.base testSet := by
  have hm := restrictGroupRaw_deg act.base act.group
  refine ⟨(swapPerm_deg _ _ _).trans hm, swapPerm_valid _ _ _,
    (BaseAction.range_hom_eq act hact).symm ▸
      (mem_eq_true_iff hm hact.restrictGroupRaw_valid ((swapPerm_deg _ _ _).trans hm)
        (swapPerm_valid _ _ _)).1 hmem, ?_⟩
  rw [show (swapPerm (restrictGroupRaw act.base act.group).deg
      (idx.getD 0 0) (idx.getD 1 0)).toPermAt
      _ _ = Equiv.swap ⟨idx.getD 0 0, hlt 0 (by omega)⟩ ⟨idx.getD 1 0, hlt 1 (by omega)⟩ from by
    dsimp only [restrictGroupRaw]; exact toPermAt_swapPerm (hlt 0 (by omega)) (hlt 1 (by omega))]
  exact swap_smul_finset_eq _ _ _ hside

private theorem mem_doubleSwapBaseGen_spec {m : ℕ} {A : Finset (Fin m)}
    {H : Subgroup (Perm (Fin m))} (hgiant : alternatingGroup (Fin m) ≤ H)
    {a₀ a₁ b₀ b₁ : ℕ} (ha₀ : a₀ < m) (ha₁ : a₁ < m) (hb₀ : b₀ < m) (hb₁ : b₁ < m)
    (ha_ne : a₀ ≠ a₁) (hb_ne : b₀ ≠ b₁)
    (ha_side : (⟨a₀, ha₀⟩ : Fin m) ∈ A ↔ ⟨a₁, ha₁⟩ ∈ A)
    (hb_side : (⟨b₀, hb₀⟩ : Fin m) ∈ A ↔ ⟨b₁, hb₁⟩ ∈ A) :
    let p := (swapPerm m a₀ a₁).comp (swapPerm m b₀ b₁)
    ∃ (hd : p.deg = m) (hv : p.Valid), p.toPermAt hd hv ∈ H ∧ p.toPermAt hd hv • A = A := by
  refine ⟨(FinPerm.comp_deg _ _).trans (swapPerm_deg _ _ _),
    FinPerm.comp_valid ((swapPerm_deg _ _ _).trans (swapPerm_deg _ _ _).symm)
      (swapPerm_valid _ _ _) (swapPerm_valid _ _ _), ?_, ?_⟩
  all_goals
    rw [FinPerm.toPermAt_comp (swapPerm_deg _ _ _) (swapPerm_deg _ _ _)
      (swapPerm_valid _ _ _) (swapPerm_valid _ _ _),
      toPermAt_swapPerm ha₀ ha₁, toPermAt_swapPerm hb₀ hb₁]
  · exact hgiant (by
      rw [Perm.mem_alternatingGroup, Perm.sign_mul,
        Perm.sign_swap (Fin.ne_of_val_ne ha_ne), Perm.sign_swap (Fin.ne_of_val_ne hb_ne)]
      decide)
  · rw [mul_smul, swap_smul_finset_eq _ _ _ hb_side, swap_smul_finset_eq _ _ _ ha_side]

private theorem mem_setwiseStabBaseGens_spec {act : BaseAction} (hact : act.Valid)
    (hG : AltQuotient.IsGiant (act.hom hact)) {testSet : List ℕ} (hnd : testSet.Nodup)
    (hsub : ∀ a ∈ testSet, a ∈ act.base) :
    let Gbase := restrictGroupRaw act.base act.group
    let comp := act.base.filter fun u => !decide (u ∈ testSet)
    ∀ p ∈ setwiseStabBaseGens Gbase (testSet.map act.base.idxOf) (comp.map act.base.idxOf),
      ∃ (hd : p.deg = act.base.length) (hv : p.Valid),
        p.toPermAt hd hv ∈ (act.hom hact).range ∧
          p.toPermAt hd hv • testSetFinset act.base testSet = testSetFinset act.base testSet := by
  intro Gbase comp p hp
  have hm : Gbase.deg = act.base.length := restrictGroupRaw_deg _ _
  have hcomp_sub : ∀ b ∈ comp, b ∈ act.base := fun b hb => (List.mem_filter.1 hb).1
  set idxA := testSet.map act.base.idxOf
  set idxB := comp.map act.base.idxOf
  obtain ⟨hA_nd, hidxA_lt⟩ := map_idxOf_props hnd hsub
  obtain ⟨hB_nd, hidxB_lt⟩ := map_idxOf_props (hact.base_nodup.filter _) hcomp_sub
  have hA_mem (i : ℕ) (hi : i < idxA.length) :
      (⟨idxA.getD i 0, hidxA_lt i hi⟩ : Fin act.base.length) ∈ testSetFinset act.base testSet := by
    have hi' : i < testSet.length := by simpa only [idxA, List.length_map] using hi
    simpa only [mem_testSetFinset, idxA, List.getD_eq_getElem _ _ hi, List.getElem_map,
      List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem (hsub _ (List.getElem_mem hi'))),
      List.getElem_idxOf] using List.getElem_mem hi'
  have hB_nmem (i : ℕ) (hi : i < idxB.length) :
      (⟨idxB.getD i 0, hidxB_lt i hi⟩ : Fin act.base.length) ∉ testSetFinset act.base testSet := by
    have hi' : i < comp.length := by simpa only [idxB, List.length_map] using hi
    have hcm := List.mem_filter.1 (List.getElem_mem hi')
    simpa only [mem_testSetFinset, idxB, List.getD_eq_getElem _ _ hi, List.getElem_map,
      List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hcm.1),
      List.getElem_idxOf, Bool.not_eq_true', decide_eq_false_iff_not] using hcm.2
  have hne {l : List ℕ} (hl : l.Nodup) (h2l : 2 ≤ l.length) : l.getD 0 0 ≠ l.getD 1 0 := by
    rw [List.getD_eq_getElem l 0 (by omega), List.getD_eq_getElem l 0 (by omega)]
    exact fun h => absurd (hl.getElem_inj_iff.1 h) (by omega)
  simp only [setwiseStabBaseGens, List.mem_append] at hp
  rcases hp with (((hp | hp) | hp) | hp) | hp
  · exact mem_subsetThreeCycles_spec (testSetFinset act.base testSet) ((isGiant_iff _).1 hG)
      hA_nd hidxA_lt True (fun i hi => iff_true_intro (hA_mem i hi)) (hm ▸ hp)
  · exact mem_subsetThreeCycles_spec (testSetFinset act.base testSet) ((isGiant_iff _).1 hG)
      hB_nd hidxB_lt False (fun i hi => iff_false_intro (hB_nmem i hi)) (hm ▸ hp)
  · split_ifs at hp with h2
    · obtain rfl := List.mem_singleton.1 hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simpa only [hm] using mem_doubleSwapBaseGen_spec ((isGiant_iff _).1 hG)
        (hidxA_lt 0 (lt_of_lt_of_le (by decide) h2.1))
        (hidxA_lt 1 (lt_of_lt_of_le (by decide) h2.1))
        (hidxB_lt 0 (lt_of_lt_of_le (by decide) h2.2))
        (hidxB_lt 1 (lt_of_lt_of_le (by decide) h2.2)) (hne hA_nd h2.1) (hne hB_nd h2.2)
        (iff_of_true (hA_mem 0 (lt_of_lt_of_le (by decide) h2.1))
          (hA_mem 1 (lt_of_lt_of_le (by decide) h2.1)))
        (iff_of_false (hB_nmem 0 (lt_of_lt_of_le (by decide) h2.2))
          (hB_nmem 1 (lt_of_lt_of_le (by decide) h2.2)))
    · cases hp
  · split_ifs at hp with h2
    · obtain rfl := List.mem_singleton.1 hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      exact mem_swapBaseGen_spec hact hidxA_lt h2.1
        (iff_of_true (hA_mem 0 (by omega)) (hA_mem 1 (by omega))) h2.2
    · cases hp
  · split_ifs at hp with h2
    · obtain rfl := List.mem_singleton.1 hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      exact mem_swapBaseGen_spec hact hidxB_lt h2.1
        (iff_of_false (hB_nmem 0 (by omega)) (hB_nmem 1 (by omega))) h2.2
    · cases hp

private theorem lift_in_range_spec {act : BaseAction} (hact : act.Valid) {p : FinPerm}
    (hp_deg : p.deg = act.base.length) (hp : p.Valid)
    (hmem : p.toPermAt hp_deg hp ∈ (act.hom hact).range) :
    ∃ (hd : (lift act.group act.base p).deg = act.group.deg)
      (hv : (lift act.group act.base p).Valid)
      (hG : (lift act.group act.base p).toPermAt hd hv ∈ act.group.toSubgroup hact.group_valid),
      act.hom hact ⟨(lift act.group act.base p).toPermAt hd hv, hG⟩ = p.toPermAt hp_deg hp := by
  obtain ⟨⟨σ, hσ⟩, hσp⟩ := hmem
  set r := FinPerm.ofEquivPerm σ
  have hrG : r.toPermAt (FinPerm.ofEquivPerm_deg σ) (FinPerm.ofEquivPerm_valid σ) ∈
      act.group.toSubgroupAt rfl hact.group_valid := by
    rw [PermGroupGen.toSubgroupAt_rfl]
    have hreq : r.toPermAt (FinPerm.ofEquivPerm_deg σ) (FinPerm.ofEquivPerm_valid σ) = σ := by
      ext i; rw [FinPerm.toPermAt_apply, FinPerm.ofEquivPerm_applyNat]
    rwa [hreq]
  have hmap : MapsWindowBy act.base r p := mapsWindowBy_iff.2 fun i hi => by
    calc r.applyNat (act.base.getD i 0)
        = (σ (windowReindex hact.base_nodup hact.base_lt ⟨i, hi⟩)).val := by
            rw [List.getD_eq_getElem _ _ hi,
              ← windowReindex_val hact.base_nodup hact.base_lt ⟨i, hi⟩]
            exact FinPerm.ofEquivPerm_applyNat σ _
      _ = act.base.getD (act.hom hact ⟨σ, hσ⟩ ⟨i, hi⟩).val 0 :=
            (BaseAction.hom_apply_getD act hact ⟨σ, hσ⟩ ⟨i, hi⟩).symm
      _ = act.base.getD (p.applyNat i) 0 := by
            rw [hσp, FinPerm.toPermAt_apply]
  obtain ⟨hl_deg, hl_val, hl_mem, hl_map⟩ := lift_spec rfl hact.group_valid hact.base_nodup
    hact.base_lt (FinPerm.ofEquivPerm_deg σ) (FinPerm.ofEquivPerm_valid σ) hrG hmap
  have hl_mem' : (lift act.group act.base p).toPermAt hl_deg hl_val ∈
      act.group.toSubgroup hact.group_valid := by
    rwa [PermGroupGen.toSubgroupAt_rfl] at hl_mem
  refine ⟨hl_deg, hl_val, hl_mem', ?_⟩
  ext j
  have h1 := BaseAction.hom_apply_getD act hact ⟨_, hl_mem'⟩ j
  rw [FinPerm.toPermAt_apply, windowReindex_val, ← List.getD_eq_getElem act.base 0 j.isLt,
    mapsWindowBy_iff.1 hl_map j.val j.isLt] at h1
  have hpj : p.applyNat j.val < act.base.length := by
    have := hp.applyNat_lt (by omega : j.val < p.deg); omega
  rw [List.getD_eq_getElem act.base 0 ((act.hom hact _ j).isLt),
    List.getD_eq_getElem act.base 0 hpj] at h1
  rw [FinPerm.toPermAt_apply]
  exact hact.base_nodup.getElem_inj_iff.1 h1

private theorem testSetStabilizerRaw_valid {act : BaseAction} (hact : act.Valid)
    (hG : AltQuotient.IsGiant (act.hom hact)) {testSet : List ℕ} (hnd : testSet.Nodup)
    (hsub : ∀ a ∈ testSet, a ∈ act.base) : (testSetStabilizerRaw act testSet).Valid := by
  intro g hg
  rcases List.mem_append.1 hg with hk | hl
  · have hv := kernel_valid hact.group_valid act.base g hk
    exact ⟨hv.1.trans (kernel_deg _ _), hv.2⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl
    obtain ⟨hpd, hpv, hpm, -⟩ := mem_setwiseStabBaseGens_spec hact hG hnd hsub p hp
    obtain ⟨hd, hv, -, -⟩ := lift_in_range_spec hact hpd hpv hpm
    exact ⟨hd, hv⟩

/-- `testSetStabilizer act testSet` is valid whenever `act.Valid`, `IsGiant (act.hom hact)`, and
`testSet` is a duplicate-free sublist of `act.base`. -/
theorem testSetStabilizer_valid {act : BaseAction} (hact : act.Valid)
    (hG : AltQuotient.IsGiant (act.hom hact)) {testSet : List ℕ} (hnd : testSet.Nodup)
    (hsub : ∀ a ∈ testSet, a ∈ act.base) : (testSetStabilizer act testSet).Valid :=
  generate_valid (testSetStabilizerRaw_valid hact hG hnd hsub)

private theorem toPermAt_swap_idx {base l : List ℕ} (hb : base.Nodup) (hl : l.Nodup)
    (hsub : ∀ a ∈ l, a ∈ base) (h2 : 2 ≤ l.length) :
    (swapPerm base.length ((l.map base.idxOf).getD 0 0)
        ((l.map base.idxOf).getD 1 0)).toPermAt (swapPerm_deg _ _ _) (swapPerm_valid _ _ _) =
      Equiv.swap (testSetEquiv hb hl hsub ⟨0, by omega⟩ : Fin base.length)
        (testSetEquiv hb hl hsub ⟨1, by omega⟩ : Fin base.length) := by
  have hlt := (map_idxOf_props hl hsub).2
  have hlen : (l.map base.idxOf).length = l.length := List.length_map _
  rw [toPermAt_swapPerm (hlt 0 (by omega)) (hlt 1 (by omega))]
  exact congrArg₂ Equiv.swap
    (Fin.ext (testSetEquiv_apply_val hb hl hsub ⟨0, by omega⟩).symm)
    (Fin.ext (testSetEquiv_apply_val hb hl hsub ⟨1, by omega⟩).symm)

private theorem toPermAt_threeCycle_idx {base l : List ℕ} (hb : base.Nodup) (hl : l.Nodup)
    (hsub : ∀ a ∈ l, a ∈ base) {j : ℕ} (hj : j + 2 < l.length) :
    (threeCyclePerm base.length ((l.map base.idxOf).getD 0 0) ((l.map base.idxOf).getD 1 0)
        ((l.map base.idxOf).getD (j + 2) 0)).toPermAt (threeCyclePerm_deg _ _ _ _)
        (threeCyclePerm_valid _ _ _ _) =
      Equiv.swap (testSetEquiv hb hl hsub ⟨0, by omega⟩ : Fin base.length)
        (testSetEquiv hb hl hsub ⟨1, by omega⟩ : Fin base.length) *
      Equiv.swap (testSetEquiv hb hl hsub ⟨0, by omega⟩ : Fin base.length)
        (testSetEquiv hb hl hsub ⟨j + 2, hj⟩ : Fin base.length) := by
  have hlt := (map_idxOf_props hl hsub).2
  have hlen : (l.map base.idxOf).length = l.length := List.length_map _
  rw [toPermAt_threeCyclePerm (hlt 0 (by omega)) (hlt 1 (by omega)) (hlt (j + 2) (by omega))]
  exact congrArg₂ (· * ·)
    (congrArg₂ Equiv.swap (Fin.ext (testSetEquiv_apply_val hb hl hsub ⟨0, by omega⟩).symm)
      (Fin.ext (testSetEquiv_apply_val hb hl hsub ⟨1, by omega⟩).symm))
    (congrArg₂ Equiv.swap (Fin.ext (testSetEquiv_apply_val hb hl hsub ⟨0, by omega⟩).symm)
      (Fin.ext (testSetEquiv_apply_val hb hl hsub ⟨j + 2, hj⟩).symm))

private theorem ker_hom_eq_kernel {act : BaseAction} (hact : act.Valid) :
    (kernel act.group act.base).toSubgroupAt (kernel_deg _ _) (kernel_valid hact.group_valid _) =
      (act.hom hact).ker.map (act.group.toSubgroup hact.group_valid).subtype := by
  rw [toSubgroupAt_kernel rfl hact.group_valid hact.base_nodup hact.base_lt,
    PermGroupGen.toSubgroupAt_rfl]
  ext σ; simp only [StringIso.mem_pointwiseStab, Subgroup.mem_map, MonoidHom.mem_ker]
  constructor
  · rintro ⟨hσ, hfix⟩
    refine ⟨⟨σ, hσ⟩, Equiv.ext fun j => ?_, rfl⟩
    have hj := BaseAction.hom_apply_getD act hact ⟨σ, hσ⟩ j
    rw [hfix _ (windowReindex hact.base_nodup hact.base_lt j).property, windowReindex_val,
      List.getD_eq_getElem _ _ ((act.hom hact _ j).isLt)] at hj
    exact Fin.ext (hact.base_nodup.getElem_inj_iff.1 hj)
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g.property, fun u hu => Fin.ext ?_⟩
    have hj := List.idxOf_lt_length_of_mem hu
    have hactj := BaseAction.hom_apply_getD act hact g ⟨act.base.idxOf u.val, hj⟩
    have hbe : (windowReindex hact.base_nodup hact.base_lt ⟨act.base.idxOf u.val, hj⟩).val = u :=
      Fin.ext (by rw [windowReindex_val, List.getElem_idxOf])
    rw [hg, Perm.coe_one, id_eq, hbe, List.getD_eq_getElem _ _ hj, List.getElem_idxOf] at hactj
    exact hactj.symm

private theorem swap_mem_setwiseStabBaseGens_map {act : BaseAction} (hact : act.Valid)
    {l : List ℕ} (hl : l.Nodup) (hsub : ∀ a ∈ l, a ∈ act.base) (h2 : 2 ≤ l.length)
    (hswH : Equiv.swap (testSetEquiv hact.base_nodup hl hsub ⟨0, by omega⟩ : Fin act.base.length)
      (testSetEquiv hact.base_nodup hl hsub ⟨1, by omega⟩ : Fin act.base.length) ∈
      (act.hom hact).range) :
    let sw := swapPerm (restrictGroupRaw act.base act.group).deg
      ((l.map act.base.idxOf).getD 0 0) ((l.map act.base.idxOf).getD 1 0)
    sw ∈ (if decide (2 ≤ (l.map act.base.idxOf).length) &&
      mem (restrictGroupRaw act.base act.group) sw then [sw] else []) := by
  rw [← toPermAt_swap_idx hact.base_nodup hl hsub h2] at hswH
  have hm := (mem_eq_true_iff (restrictGroupRaw_deg _ _) hact.restrictGroupRaw_valid
    (swapPerm_deg _ _ _) (swapPerm_valid _ _ _)).2 ((BaseAction.range_hom_eq act hact) ▸ hswH)
  simp only [restrictGroupRaw_deg, List.length_map, h2, hm, decide_true, Bool.and_self,
    ↓reduceIte, List.mem_singleton]

private theorem mem_subsetThreeCycles_idx {m : ℕ} {base l : List ℕ} {j : ℕ}
    (hj : j + 2 < l.length) :
    threeCyclePerm m ((l.map base.idxOf).getD 0 0) ((l.map base.idxOf).getD 1 0)
        ((l.map base.idxOf).getD (j + 2) 0) ∈
      subsetThreeCycles m (l.map base.idxOf) :=
  List.mem_map.2 ⟨j, List.mem_range.2
    (Nat.lt_sub_of_add_lt (by simpa only [List.length_map] using hj)), rfl⟩

private theorem testSetStabilizerRaw_le {act : BaseAction} (hact : act.Valid)
    (hG : AltQuotient.IsGiant (act.hom hact)) {testSet : List ℕ} (hnd : testSet.Nodup)
    (hsub : ∀ a ∈ testSet, a ∈ act.base) :
    (testSetStabilizerRaw act testSet).toSubgroup (testSetStabilizerRaw_valid hact hG hnd hsub) ≤
      (Perm.Certificates.stabA (act.hom hact) (testSetFinset act.base testSet)).map
        (act.group.toSubgroup hact.group_valid).subtype := by
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨g, hg, rfl⟩
  rcases List.mem_append.1 hg with hk | hl
  · obtain ⟨s, hs, hse⟩ := Subgroup.mem_map.1 (ker_hom_eq_kernel hact ▸
      (kernel act.group act.base).mem_toSubgroupAt_of_mem_gens (kernel_deg _ _)
        (kernel_valid hact.group_valid _) hk)
    exact ⟨s, (Perm.Certificates.mem_stabA _).2 (by rw [MonoidHom.mem_ker.1 hs, one_smul]), hse⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl
    obtain ⟨hpd, hpv, hpm, hfix⟩ := mem_setwiseStabBaseGens_spec hact hG hnd hsub p hp
    obtain ⟨_, _, hmemG, hhom⟩ := lift_in_range_spec hact hpd hpv hpm
    exact ⟨⟨_, hmemG⟩, (Perm.Certificates.mem_stabA _).2 (hhom ▸ hfix), rfl⟩

/-- **Exact setwise-stabilizer bridge:** for a giant `BaseAction` and duplicate-free
`testSet ⊆ act.base`, `testSetStabilizer act testSet` generates the exact subgroup
`Perm.Certificates.stabA (act.hom hact) (testSetFinset act.base testSet)`. -/
theorem toSubgroup_testSetStabilizer {act : BaseAction} (hact : act.Valid)
    (hG : AltQuotient.IsGiant (act.hom hact)) {testSet : List ℕ} (hnd : testSet.Nodup)
    (hsub : ∀ a ∈ testSet, a ∈ act.base) :
    (testSetStabilizer act testSet).toSubgroupAt (testSetStabilizer_deg act testSet)
        (testSetStabilizer_valid hact hG hnd hsub) =
      (Perm.Certificates.stabA (act.hom hact) (testSetFinset act.base testSet)).map
        (act.group.toSubgroup hact.group_valid).subtype := by
  have hraw := testSetStabilizerRaw_valid hact hG hnd hsub
  refine ((toSubgroupAt_generate rfl hraw).trans (PermGroupGen.toSubgroupAt_rfl _ hraw)).trans ?_
  set comp := act.base.filter fun u => !decide (u ∈ testSet)
  have hcomp_nd : comp.Nodup := hact.base_nodup.filter _
  have hcomp_sub : ∀ b ∈ comp, b ∈ act.base := fun _ hb => (List.mem_filter.1 hb).1
  refine le_antisymm (testSetStabilizerRaw_le hact hG hnd hsub) ?_
  let rawSub : Subgroup (act.group.toSubgroup hact.group_valid) :=
    ((testSetStabilizerRaw act testSet).toSubgroup hraw).subgroupOf _
  have hgen {p : FinPerm} (hp : p ∈ setwiseStabBaseGens (restrictGroupRaw act.base act.group)
      (testSet.map act.base.idxOf) (comp.map act.base.idxOf)) {hpd hpv} :
      p.toPermAt hpd hpv ∈ rawSub.map (act.hom hact) :=
    let ⟨hpd', hpv', hpm, _⟩ := mem_setwiseStabBaseGens_spec hact hG hnd hsub p hp
    let ⟨_, _, hmemG, hhom⟩ := lift_in_range_spec hact hpd' hpv' hpm
    ⟨⟨_, hmemG⟩, Subgroup.mem_subgroupOf.2 (PermGroupGen.mem_toSubgroup_of_mem_gens hraw
      (List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩))), hhom⟩
  let eB : Fin comp.length ≃ {x : Fin act.base.length // x ∉ testSetFinset act.base testSet} :=
    (testSetEquiv hact.base_nodup hcomp_nd hcomp_sub).trans (Equiv.subtypeEquivRight fun j => by
      simp only [mem_testSetFinset, comp, List.mem_filter, Bool.not_eq_true',
        decide_eq_false_iff_not, List.getD_eq_getElem act.base 0 j.isLt, List.getElem_mem j.isLt,
        true_and])
  rintro _ ⟨g, hg, rfl⟩
  have himg : act.hom hact g ∈ rawSub.map (act.hom hact) :=
    mem_of_setwiseStab_gens (testSetFinset act.base testSet) ((isGiant_iff _).1 hG)
      (testSetEquiv hact.base_nodup hnd hsub) eB
      (fun _ hj => toPermAt_threeCycle_idx hact.base_nodup hnd hsub hj ▸
        hgen (by simp only [setwiseStabBaseGens, restrictGroupRaw_deg, List.mem_append,
          mem_subsetThreeCycles_idx hj, true_or]))
      (fun _ hj => toPermAt_threeCycle_idx hact.base_nodup hcomp_nd hcomp_sub hj ▸
        hgen (by simp only [setwiseStabBaseGens, restrictGroupRaw_deg, List.mem_append,
          mem_subsetThreeCycles_idx hj, true_or, or_true]))
      (fun hA2 hB2 => toPermAt_swap_idx hact.base_nodup hnd hsub hA2 ▸
        toPermAt_swap_idx hact.base_nodup hcomp_nd hcomp_sub hB2 ▸
        FinPerm.toPermAt_comp (swapPerm_deg ..) (swapPerm_deg ..) (swapPerm_valid ..)
          (swapPerm_valid ..) ▸ hgen (by simp only [setwiseStabBaseGens, restrictGroupRaw_deg,
          List.length_map, hA2, hB2, decide_true, Bool.and_self, ↓reduceIte, List.mem_append,
          List.mem_singleton, true_or, or_true]))
      (fun hA2 hswH => toPermAt_swap_idx hact.base_nodup hnd hsub hA2 ▸
        hgen (List.mem_append_left _ (List.mem_append_right _
          (swap_mem_setwiseStabBaseGens_map hact hnd hsub hA2 hswH))))
      (fun hB2 hswH => toPermAt_swap_idx hact.base_nodup hcomp_nd hcomp_sub hB2 ▸
        hgen (List.mem_append_right _
          (swap_mem_setwiseStabBaseGens_map hact hcomp_nd hcomp_sub hB2 hswH)))
      ⟨g, rfl⟩ ((Perm.Certificates.mem_stabA _).1 hg)
  obtain ⟨r, hr, hrg⟩ := Subgroup.mem_map.1 himg
  have hkle : (kernel act.group act.base).toSubgroupAt (kernel_deg _ _)
      (kernel_valid hact.group_valid _) ≤ (testSetStabilizerRaw act testSet).toSubgroup hraw :=
    PermGroupGen.toSubgroupAt_eq_closure .. ▸ (Subgroup.closure_le _).2 fun _ ⟨_, hk', hke⟩ =>
      hke ▸ PermGroupGen.mem_toSubgroup_of_mem_gens hraw (List.mem_append_left _ hk')
  have hker : r⁻¹ * g ∈ rawSub := Subgroup.mem_subgroupOf.2 (hkle
    (ker_hom_eq_kernel hact ▸ Subgroup.mem_map_of_mem _ (K := (act.hom hact).ker) (x := r⁻¹ * g)
      (by rw [MonoidHom.mem_ker, map_mul, map_inv, hrg, inv_mul_cancel])))
  exact Subgroup.mem_subgroupOf.1
    (show g ∈ rawSub from by simpa only [mul_inv_cancel_left] using rawSub.mul_mem hr hker)

/-! ### 2. Concrete beard step, string automorphisms, and local certificates -/

/-- Concrete beard state on a test set `A`: current invariant window `window` and subgroup
generators `group` (with `gens.length ≤ deg ^ 2`). -/
@[ext] structure ConcreteBeardState where
  /-- Current invariant beard window `W ⊆ Fin group.deg`. -/
  window : List ℕ
  /-- Current subgroup `H ≤ stabA φ A`. -/
  group : PermGroupGen
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `ConcreteBeardState`. -/
enc_structure encConcreteBeardState : ConcreteBeardState where
  window : (encList encUnary),
  group : encPermGroupGen

/-- Result of one executable beard-enlargement step on `testSet` and `domain`. -/
@[ext] structure BeardEnlargeResult where
  /-- Whether `s.group` currently acts as a giant on `testSet`. -/
  isGiant : Bool
  /-- Whether no new affected points lie outside `s.window` (beard window stabilized). -/
  isStabilized : Bool
  /-- Newly discovered affected points in `domain \ s.window` (empty if not giant). -/
  newAffected : List ℕ
  /-- Enlarged window `s.window ++ newAffected`. -/
  nextWindow : List ℕ
  /-- Pointwise kernel of `s.group` on `testSet` (`gens.length ≤ deg ^ 2`), splitting every
  affected orbit by at least `|testSet|` when `isGiant = true` (`kernel_orbit`). -/
  psiAKernel : PermGroupGen
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `BeardEnlargeResult`. -/
enc_structure encBeardEnlargeResult : BeardEnlargeResult where
  isGiant : encBool,
  isStabilized : encBool,
  newAffected : (encList encUnary),
  nextWindow : (encList encUnary),
  psiAKernel : encPermGroupGen

/-- Initialize the concrete beard state `(∅, stabA φ A)` for a giant `BaseAction`. -/
@[expose] def beardInit (act : BaseAction) (testSet : List ℕ) : ConcreteBeardState :=
  ⟨[], testSetStabilizer act testSet⟩

/-- Execute one beard window-enlargement step: test giantness on `testSet`, collect newly
affected points in `domain \ s.window`, and compute `psiA.ker` with `≤ deg ^ 2` generators. -/
@[expose] def beardEnlarge (s : ConcreteBeardState) (testSet domain : List ℕ) :
    BeardEnlargeResult :=
  let gAct : BaseAction := ⟨s.group, testSet⟩
  let giant := gAct.isGiant
  let fresh :=
    if giant then (affectedPoints gAct domain).filter fun u => !decide (u ∈ s.window)
    else []
  ⟨giant, fresh.isEmpty, fresh, s.window ++ fresh, kernel s.group testSet⟩

/-- Test whether every generator of `G` preserves `window` setwise and preserves `str` on `window`,
deciding membership in `Perm.Certificates.autW`. -/
@[expose] def preservesStringOn (G : PermGroupGen) (window str : List ℕ) : Bool :=
  G.gens.all fun g =>
    window.all fun u =>
      decide (g.applyNat u ∈ window) && decide (str.getD (g.applyNat u) 0 = str.getD u 0)

/-- Extract the fullness certificate `K(A) = H(A)_(domain \ W(A))` with `≤ deg ^ 2` generators. -/
@[expose] def extractFullCert (s : ConcreteBeardState) (domain : List ℕ) : PermGroupGen :=
  kernel s.group (domain.filter fun u => !decide (u ∈ s.window))

/-- Extract the non-fullness certificate `M(A) = ψ_A(H(A))` with `≤ testSet.length ^ 2`
generators. -/
@[expose] def extractNonFullCert (s : ConcreteBeardState) (testSet : List ℕ) : PermGroupGen :=
  restrictGroup testSet s.group

/-- Verify a candidate fullness certificate `K` for `(act, str, testSet)`: valid generators with
`gens.length ≤ deg ^ 2`, contained in `act.group`, preserving `testSet` and `str`, and acting as
a giant on `testSet`. -/
@[expose] def verifyFullCert (act : BaseAction) (str testSet : List ℕ) (K : PermGroupGen) : Bool :=
  decide (K.deg = act.group.deg) && K.isValid && decide (K.gens.length ≤ act.group.deg ^ 2) &&
    (K.gens.all fun g => mem act.group g) &&
    (K.gens.all fun g => testSet.all fun u => decide (g.applyNat u ∈ testSet)) &&
    preservesStringOn K (List.range act.group.deg) str &&
    (BaseAction.mk K testSet).isGiant

/-- Verify a candidate non-fullness certificate `M` against the final beard state `s` on `testSet`:
valid generators with `gens.length ≤ testSet.length ^ 2`, non-giant, and containing
`restrictGroupRaw testSet s.group`. -/
@[expose] def verifyNonFullCert (s : ConcreteBeardState) (testSet : List ℕ) (M : PermGroupGen) :
    Bool :=
  decide (M.deg = testSet.length) && M.isValid && decide (M.gens.length ≤ testSet.length ^ 2) &&
    !Giant.isGiant M && ((restrictGroupRaw testSet s.group).gens.all fun g => mem M g)

/-- `beardInit` preserves the `≤ deg ^ 2` generator cap. -/
theorem beardInit_gens_length_le (act : BaseAction) (testSet : List ℕ) :
    (beardInit act testSet).group.gens.length ≤ act.group.deg ^ 2 :=
  testSetStabilizer_gens_length_le act testSet

/-- `(beardEnlarge s testSet domain).psiAKernel` satisfies `gens.length ≤ s.group.deg ^ 2`. -/
theorem beardEnlarge_psiAKernel_gens_length_le (s : ConcreteBeardState) (testSet domain : List ℕ) :
    (beardEnlarge s testSet domain).psiAKernel.gens.length ≤ s.group.deg ^ 2 :=
  kernel_gens_length_le s.group testSet

/-- `extractFullCert` unconditionally satisfies `gens.length ≤ s.group.deg ^ 2`. -/
theorem extractFullCert_gens_length_le (s : ConcreteBeardState) (domain : List ℕ) :
    (extractFullCert s domain).gens.length ≤ s.group.deg ^ 2 :=
  kernel_gens_length_le s.group _

/-- `extractNonFullCert` unconditionally satisfies `gens.length ≤ testSet.length ^ 2`. -/
theorem extractNonFullCert_gens_length_le (s : ConcreteBeardState) (testSet : List ℕ) :
    (extractNonFullCert s testSet).gens.length ≤ testSet.length ^ 2 :=
  restrictGroup_gens_length_le testSet s.group

/-- Exact bridge from `preservesStringOn` to `Perm.Certificates.autW`. -/
theorem preservesStringOn_eq_true_iff {G : PermGroupGen} (hG : G.Valid) {window str : List ℕ}
    (hw : ∀ u ∈ window, u < G.deg) :
    preservesStringOn G window str = true ↔
      G.toSubgroup hG ≤ Perm.Certificates.autW (⊤ : Subgroup (Perm (Fin G.deg)))
        {i : Fin G.deg | i.val ∈ window} (fun i : Fin G.deg => str.getD i.val 0) := by
  simp only [preservesStringOn, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rw [PermGroupGen.toSubgroup, Subgroup.closure_le]
  constructor
  · rintro hall _ ⟨g, hg, rfl⟩
    have hinv : StringIso.IsInvariant (Subgroup.closure {g.toPermAt (hG g hg).1 (hG g hg).2})
        {i : Fin G.deg | i.val ∈ window} := by
      rw [StringIso.isInvariant_closure_iff (Set.toFinite _)]
      rintro _ rfl u hu
      change (g.toPermAt (hG g hg).1 (hG g hg).2 u).val ∈ window
      rw [FinPerm.toPermAt_apply]
      exact (hall g hg u.val hu).1
    refine Perm.Certificates.mem_autW.2 ⟨Subgroup.mem_top _,
      by rw [← Set.image_smul]; exact hinv.image_eq (Subgroup.subset_closure rfl), fun i hi => ?_⟩
    simpa only [Perm.smul_def, FinPerm.toPermAt_apply] using (hall g hg i.val hi).2
  · intro hle g hg u hu
    have hmem := Perm.Certificates.mem_autW.1
      (hle ⟨g, hg, rfl⟩ : g.toPermAt (hG g hg).1 (hG g hg).2 ∈ _)
    have hsm : (g.toPermAt (hG g hg).1 (hG g hg).2) ⟨u, hw u hu⟩ ∈
        {i : Fin G.deg | i.val ∈ window} := by
      rw [← hmem.2.1]; exact Set.smul_mem_smul_set hu
    exact ⟨by simpa only [Set.mem_ofPred_eq, FinPerm.toPermAt_apply] using hsm,
      by simpa only [Perm.smul_def, FinPerm.toPermAt_apply] using hmem.2.2 ⟨u, hw u hu⟩ hu⟩

/-- Embedding of `stabA (act.hom hact) (testSetFinset act.base testSet)` into
`Equiv.Perm (Fin act.group.deg)`. -/
def stabAEmbed {act : BaseAction} (hact : act.Valid) (testSet : List ℕ) :
    Perm.Certificates.stabA (act.hom hact) (testSetFinset act.base testSet) →*
      Perm (Fin act.group.deg) :=
  (act.group.toSubgroup hact.group_valid).subtype.comp
    (Perm.Certificates.stabA (act.hom hact) (testSetFinset act.base testSet)).subtype

/-- Applying `stabAEmbed hact testSet` returns the underlying permutation on `Fin act.group.deg`. -/
@[simp, scoped grind =] theorem stabAEmbed_apply {act : BaseAction} (hact : act.Valid)
    (testSet : List ℕ)
    (s : Perm.Certificates.stabA (act.hom hact) (testSetFinset act.base testSet)) :
    stabAEmbed hact testSet s = (s.val : Perm (Fin act.group.deg)) := by
  rfl

/-- Unfolding equation expressing `stabAEmbed` as the composite of subgroup inclusions. -/
theorem stabAEmbed_eq {act : BaseAction} (hact : act.Valid) (testSet : List ℕ) :
    stabAEmbed hact testSet =
      (act.group.toSubgroup hact.group_valid).subtype.comp
        (Perm.Certificates.stabA (act.hom hact) (testSetFinset act.base testSet)).subtype := by
  rfl

/-- `stabAEmbed hact testSet` is injective. -/
theorem stabAEmbed_injective {act : BaseAction} (hact : act.Valid) (testSet : List ℕ) :
    Function.Injective (stabAEmbed hact testSet) :=
  Subtype.val_injective.comp Subtype.val_injective

/-- Mapping `⊤` along `stabAEmbed hact testSet` agrees with mapping `stabA` into
`Equiv.Perm (Fin act.group.deg)`, allowing `beardInit` and `toSubgroup_testSetStabilizer` to chain
directly into `beardEnlarge_spec`. -/
@[simp, scoped grind =] theorem map_top_stabAEmbed {act : BaseAction} (hact : act.Valid)
    (testSet : List ℕ) :
    (⊤ : Subgroup (Perm.Certificates.stabA (act.hom hact)
        (testSetFinset act.base testSet))).map (stabAEmbed hact testSet) =
      (Perm.Certificates.stabA (act.hom hact) (testSetFinset act.base testSet)).map
        (act.group.toSubgroup hact.group_valid).subtype := by
  rw [stabAEmbed_eq, ← Subgroup.map_map, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

private theorem stabAEmbed_baseAction_valid {act : BaseAction} (hact : act.Valid)
    {testSet : List ℕ} (hnd : testSet.Nodup) (hsub : ∀ a ∈ testSet, a ∈ act.base)
    {G : PermGroupGen} (hG_deg : G.deg = act.group.deg) (hG_val : G.Valid)
    {K : Subgroup (Perm.Certificates.stabA (act.hom hact) (testSetFinset act.base testSet))}
    (hK : G.toSubgroupAt hG_deg hG_val = K.map (stabAEmbed hact testSet)) :
    (BaseAction.mk G testSet).Valid :=
  ⟨hG_val, hnd, fun u hu => hG_deg.symm ▸ hact.base_lt u (hsub u hu), fun g hg u hu => by
    obtain ⟨s, -, hse⟩ := Subgroup.mem_map.1 (hK ▸ G.mem_toSubgroupAt_of_mem_gens hG_deg hG_val hg)
    have hj := List.idxOf_lt_length_of_mem (hsub u hu)
    have hactj := BaseAction.hom_apply_getD act hact s.val ⟨act.base.idxOf u, hj⟩
    rw [show (windowReindex hact.base_nodup hact.base_lt ⟨act.base.idxOf u, hj⟩).val =
        ⟨u, hact.base_lt u (hsub u hu)⟩ from
      Fin.ext (by rw [windowReindex_val, List.getElem_idxOf])] at hactj
    have hres : ((stabAEmbed hact testSet s) ⟨u, hact.base_lt u (hsub u hu)⟩).val ∈ testSet :=
      hactj ▸ (mem_testSetFinset act.base testSet _).1 (by
        simpa only [Perm.smul_def, (Perm.Certificates.mem_stabA (act.hom hact)).1 s.property] using
          Finset.smul_mem_smul_finset (a := act.hom hact s.val)
            ((mem_testSetFinset act.base testSet ⟨act.base.idxOf u, hj⟩).2 (by
              rwa [List.getD_eq_getElem _ _ hj, List.getElem_idxOf])))
    rwa [hse, FinPerm.toPermAt_apply] at hres⟩

private theorem restrictGroupRaw_eq_map_psiA {act : BaseAction} (hact : act.Valid)
    {testSet : List ℕ} (hnd : testSet.Nodup) (hsub : ∀ a ∈ testSet, a ∈ act.base)
    {G : PermGroupGen} (hG_deg : G.deg = act.group.deg) (hG_val : G.Valid)
    {K : Subgroup (Perm.Certificates.stabA (act.hom hact) (testSetFinset act.base testSet))}
    (hK : G.toSubgroupAt hG_deg hG_val = K.map (stabAEmbed hact testSet)) :
    ∃ hGA : (BaseAction.mk G testSet).Valid,
      (restrictGroupRaw testSet G).toSubgroupAt (restrictGroupRaw_deg testSet G)
          hGA.restrictGroupRaw_valid =
        (K.map (Perm.Certificates.psiA (act.hom hact) (testSetFinset act.base testSet))).map
          (Equiv.permCongrHom (testSetEquiv hact.base_nodup hnd hsub).symm).toMonoidHom := by
  let eA := testSetEquiv hact.base_nodup hnd hsub
  have hGA := stabAEmbed_baseAction_valid hact hnd hsub hG_deg hG_val hK
  refine ⟨hGA, ?_⟩
  rw [← BaseAction.range_hom_eq ⟨G, testSet⟩ hGA]
  let eG : Fin G.deg ≃ Fin act.group.deg := finCongr hG_deg
  have hact_eq (g : G.toSubgroup hG_val)
      (s : Perm.Certificates.stabA (act.hom hact) (testSetFinset act.base testSet))
      (heq : Equiv.permCongr eG g.val = stabAEmbed hact testSet s) :
      (BaseAction.mk G testSet).hom hGA g = Equiv.permCongr eA.symm
        (Perm.Certificates.psiA (act.hom hact) (testSetFinset act.base testSet) s) := by
    ext j
    have h1 := BaseAction.hom_apply_getD ⟨G, testSet⟩ hGA g j
    have h2 := BaseAction.hom_apply_getD act hact s.val (eA j).val
    have hbe_eq : ((windowReindex hGA.base_nodup hGA.base_lt j : Fin G.deg) : ℕ) =
        ((windowReindex hact.base_nodup hact.base_lt (eA j).val : Fin act.group.deg) : ℕ) := by
      rw [windowReindex_val, windowReindex_val]
      exact (List.getElem_idxOf _).symm
    have hval : (g.val (windowReindex hGA.base_nodup hGA.base_lt j)).val =
        ((stabAEmbed hact testSet s)
          (windowReindex hact.base_nodup hact.base_lt (eA j).val)).val := by
      rw [← heq, Equiv.permCongr_apply, finCongr_apply, Fin.val_cast]
      exact congrArg (fun x : Fin G.deg => (g.val x).val) (Fin.ext (by
        simp only [eG, finCongr_symm, finCongr_apply, Fin.val_cast, hbe_eq]))
    have hget := h1.trans (hval.trans h2.symm)
    rw [List.getD_eq_getElem testSet 0 (((BaseAction.mk G testSet).hom hGA g j).isLt)] at hget
    have hrhs : testSet[((Equiv.permCongr eA.symm (Perm.Certificates.psiA (act.hom hact)
        (testSetFinset act.base testSet) s)) j).val] =
        act.base.getD (act.hom hact s.val (eA j).val).val 0 := by
      simpa only [Equiv.permCongr_apply, Equiv.symm_symm, eA, testSetEquiv, Equiv.coe_fn_symm_mk,
        Perm.Certificates.psiA_apply_coe] using List.getElem_idxOf (List.idxOf_lt_length_of_mem
        ((mem_testSetFinset act.base testSet _).1 (Perm.Certificates.psiA (act.hom hact)
          (testSetFinset act.base testSet) s (eA j)).property))
    exact hnd.getElem_inj_iff.1 (hget.trans hrhs.symm)
  ext σ; simp only [MonoidHom.mem_range, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨g, rfl⟩
    have hg : Equiv.permCongr eG g.val ∈ G.toSubgroupAt hG_deg hG_val :=
      Subgroup.mem_map_of_mem (Equiv.permCongrHom eG).toMonoidHom g.property
    obtain ⟨s, hsK, hse⟩ := Subgroup.mem_map.1 (hK ▸ hg)
    exact ⟨_, ⟨s, hsK, rfl⟩, (hact_eq g s hse.symm).symm⟩
  · rintro ⟨_, ⟨s, hsK, rfl⟩, rfl⟩
    obtain ⟨g, hg, hge⟩ := Subgroup.mem_map.1
      (hK.symm ▸ Subgroup.mem_map_of_mem (stabAEmbed hact testSet) hsK)
    exact ⟨⟨g, hg⟩, hact_eq ⟨g, hg⟩ s hge⟩

/-- Exact bridge between `(BaseAction.mk G testSet).isGiant` and `Perm.Certificates.IsGiantOn`. -/
theorem isGiant_iff_isGiantOn {act : BaseAction} (hact : act.Valid)
    {testSet : List ℕ} (hnd : testSet.Nodup) (hsub : ∀ a ∈ testSet, a ∈ act.base)
    {G : PermGroupGen} (hG_deg : G.deg = act.group.deg) (hG_val : G.Valid)
    {K : Subgroup (Perm.Certificates.stabA (act.hom hact) (testSetFinset act.base testSet))}
    (hK : G.toSubgroupAt hG_deg hG_val = K.map (stabAEmbed hact testSet)) :
    (BaseAction.mk G testSet).isGiant = true ↔
      Perm.Certificates.IsGiantOn (act.hom hact) (testSetFinset act.base testSet) K := by
  obtain ⟨hGA, hmap⟩ := restrictGroupRaw_eq_map_psiA hact hnd hsub hG_deg hG_val hK
  rw [BaseAction.isGiant,
    Giant.isGiant_eq_true_iff (restrictGroupRaw_deg _ _) hGA.restrictGroupRaw_valid,
    hmap, Perm.Certificates.isGiantOn_iff]
  let e := (testSetEquiv hact.base_nodup hnd hsub).symm
  have halt : alternatingGroup (Fin testSet.length) =
      (alternatingGroup (testSetFinset act.base testSet)).map e.permCongrHom.toMonoidHom := by
    ext σ
    rw [Subgroup.mem_map_equiv, Perm.mem_alternatingGroup, Perm.mem_alternatingGroup,
      show Perm.sign (e.permCongrHom.symm σ) = Perm.sign σ from Perm.sign_permCongr e.symm σ]
  rw [halt, Subgroup.map_le_map_iff_of_injective e.permCongrHom.injective]

/-- Exact bridge between `isAffectedPoint ⟨G, testSet⟩` and `Perm.Certificates.aff`. -/
theorem isAffectedPoint_iff_mem_aff {act : BaseAction} (hact : act.Valid) {testSet : List ℕ}
    (hnd : testSet.Nodup) (hsub : ∀ a ∈ testSet, a ∈ act.base)
    {G : PermGroupGen} (hG_deg : G.deg = act.group.deg) (hG_val : G.Valid)
    {H : Subgroup (Perm.Certificates.stabA (act.hom hact) (testSetFinset act.base testSet))}
    (hH : G.toSubgroupAt hG_deg hG_val = H.map (stabAEmbed hact testSet))
    (u : Fin act.group.deg) :
    isAffectedPoint ⟨G, testSet⟩ u.val = true ↔
      u ∈ Perm.Certificates.aff (act.hom hact) (testSetFinset act.base testSet) H := by
  have hst : (stabilizer G u.val).toSubgroupAt ((stabilizer_deg _ _).trans hG_deg)
      (stabilizer_valid hG_val u.val) =
      (H ⊓ MulAction.stabilizer _ u).map (stabAEmbed hact testSet) := by
    rw [toSubgroupAt_stabilizer hG_deg hG_val u.isLt, hH]
    ext σ; simp only [Subgroup.mem_inf, Subgroup.mem_map, MulAction.mem_stabilizer_iff]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hfix⟩; exact ⟨a, ⟨ha, hfix⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hfix⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hfix⟩
  have hg' := isGiant_iff_isGiantOn hact hnd hsub ((stabilizer_deg _ _).trans hG_deg)
    (stabilizer_valid hG_val u.val) hst
  rw [isAffectedPoint, Bool.not_eq_true', Bool.eq_false_iff, Perm.Certificates.mem_aff,
    ← Perm.Certificates.isGiantOn_iff, ← hg', BaseAction.isGiant]

/-- Exact bridge between `kernel G testSet` and `H ⊓ (psiA φ A).ker`. -/
theorem toSubgroup_psiAKernel {act : BaseAction} (hact : act.Valid) {testSet : List ℕ}
    (hnd : testSet.Nodup) (hsub : ∀ a ∈ testSet, a ∈ act.base)
    {G : PermGroupGen} (hG_deg : G.deg = act.group.deg) (hG_val : G.Valid)
    {H : Subgroup (Perm.Certificates.stabA (act.hom hact) (testSetFinset act.base testSet))}
    (hH : G.toSubgroupAt hG_deg hG_val = H.map (stabAEmbed hact testSet)) :
    (kernel G testSet).toSubgroupAt ((kernel_deg _ _).trans hG_deg) (kernel_valid hG_val _) =
      (H ⊓ (Perm.Certificates.psiA (act.hom hact) (testSetFinset act.base testSet)).ker).map
        (stabAEmbed hact testSet) := by
  rw [toSubgroupAt_kernel hG_deg hG_val hnd (fun u hu => hact.base_lt u (hsub u hu)), hH]
  ext σ
  simp only [StringIso.mem_pointwiseStab, Subgroup.mem_map, Subgroup.mem_inf, MonoidHom.mem_ker]
  constructor
  · rintro ⟨⟨a, haH, rfl⟩, hfix⟩
    refine ⟨a, ⟨haH, ?_⟩, rfl⟩
    ext ⟨j, hj⟩
    have hactj := BaseAction.hom_apply_getD act hact a.val j
    have hju : (windowReindex hact.base_nodup hact.base_lt j).val.val ∈ testSet := by
      rw [windowReindex_val, ← List.getD_eq_getElem _ _ j.isLt]
      exact (mem_testSetFinset act.base testSet j).1 hj
    rw [show (a.val : Perm (Fin act.group.deg)) (windowReindex hact.base_nodup hact.base_lt j) =
        windowReindex hact.base_nodup hact.base_lt j from hfix _ hju, windowReindex_val,
      List.getD_eq_getElem _ _ ((act.hom hact a.val j).isLt)] at hactj
    rw [Perm.Certificates.psiA_apply_coe, Perm.coe_one, id_eq]
    exact hact.base_nodup.getElem_inj_iff.1 hactj
  · rintro ⟨a, ⟨haH, hker⟩, rfl⟩
    refine ⟨⟨a, haH, rfl⟩, fun u hu => ?_⟩
    have hji := List.idxOf_lt_length_of_mem (hsub u.val hu)
    have hjA : (⟨act.base.idxOf u.val, hji⟩ : Fin act.base.length) ∈
        testSetFinset act.base testSet := by
      rw [mem_testSetFinset, List.getD_eq_getElem _ _ hji, List.getElem_idxOf]; exact hu
    have hpsi := congrArg (fun p : Perm (testSetFinset act.base testSet) =>
      (p ⟨⟨act.base.idxOf u.val, hji⟩, hjA⟩).val) hker
    rw [Perm.Certificates.psiA_apply_coe, Perm.coe_one, id_eq] at hpsi
    have hactj := BaseAction.hom_apply_getD act hact a.val ⟨act.base.idxOf u.val, hji⟩
    have hbe : (windowReindex hact.base_nodup hact.base_lt ⟨act.base.idxOf u.val, hji⟩).val = u :=
      Fin.ext (by rw [windowReindex_val, List.getElem_idxOf])
    rw [hbe, hpsi, List.getD_eq_getElem _ _ hji, List.getElem_idxOf] at hactj
    exact Fin.ext hactj.symm

/-- **Exact beard-enlargement bridge:** `beardEnlarge s testSet (List.range act.group.deg)` decides
`IsGiantOn`, computes the exact `beardStep.window` (preserving `Nodup` and flagging stabilization),
and returns `psiAKernel` generating `H ⊓ (psiA φ A).ker` with `≤ deg ^ 2` generators. -/
theorem beardEnlarge_spec {act : BaseAction} (hact : act.Valid) {testSet : List ℕ}
    (hnd : testSet.Nodup) (hsub : ∀ a ∈ testSet, a ∈ act.base)
    {s : ConcreteBeardState} (hs_deg : s.group.deg = act.group.deg) (hs_val : s.group.Valid)
    {H : Subgroup (Perm.Certificates.stabA (act.hom hact) (testSetFinset act.base testSet))}
    (hH : s.group.toSubgroupAt hs_deg hs_val = H.map (stabAEmbed hact testSet))
    {L : Type*} (x : Fin act.group.deg → L) :
    let res := beardEnlarge s testSet (List.range act.group.deg)
    (res.isGiant = true ↔
      Perm.Certificates.IsGiantOn (act.hom hact) (testSetFinset act.base testSet) H) ∧
    (res.isStabilized = true ↔
      ¬ Perm.Certificates.IsGiantOn (act.hom hact) (testSetFinset act.base testSet) H ∨
        Perm.Certificates.aff (act.hom hact) (testSetFinset act.base testSet) H ⊆
          {i : Fin act.group.deg | i.val ∈ s.window}) ∧
    (s.window.Nodup → res.nextWindow.Nodup) ∧
    {i : Fin act.group.deg | i.val ∈ res.nextWindow} =
      (Perm.Certificates.beardStep (act.hom hact) (testSetFinset act.base testSet) x
        ⟨{i | i.val ∈ s.window}, H⟩).window ∧
    res.psiAKernel.toSubgroupAt ((kernel_deg _ _).trans hs_deg) (kernel_valid hs_val _) =
      (H ⊓ (Perm.Certificates.psiA (act.hom hact) (testSetFinset act.base testSet)).ker).map
        (stabAEmbed hact testSet) := by
  have hg_iff := isGiant_iff_isGiantOn hact hnd hsub hs_deg hs_val hH
  refine ⟨hg_iff, ?_, ?_, ?_, toSubgroup_psiAKernel hact hnd hsub hs_deg hs_val hH⟩
  · dsimp only [beardEnlarge]
    by_cases hg : (BaseAction.mk s.group testSet).isGiant = true
    · simp only [hg, ↓reduceIte, List.isEmpty_iff, List.filter_eq_nil_iff, affectedPoints,
        List.mem_filter, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not,
        hg_iff.1 hg, not_true_eq_false, false_or, Set.subset_def, Set.mem_ofPred_eq]
      refine ⟨fun h i hi => by_contra fun hni => h i.val ⟨i.isLt,
          (isAffectedPoint_iff_mem_aff hact hnd hsub hs_deg hs_val hH i).2 hi⟩ hni,
        fun h u ⟨hu, haff⟩ huw => huw (h ⟨u, hu⟩
          ((isAffectedPoint_iff_mem_aff hact hnd hsub hs_deg hs_val hH ⟨u, hu⟩).1 haff))⟩
    · simp only [hg, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, true_iff]
      exact Or.inl fun h => hg (hg_iff.2 h)
  · intro hwnd
    dsimp only [beardEnlarge]
    split_ifs
    · refine List.nodup_append.2 ⟨hwnd, (List.nodup_range.filter _).filter _,
        fun a ha b hb hab => ?_⟩
      have := (List.mem_filter.1 hb).2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact this (hab ▸ ha)
    · simpa only [List.append_nil] using hwnd
  · ext i
    simp only [beardEnlarge, Set.mem_ofPred_eq, Perm.Certificates.beardStep_window,
      Set.mem_union, List.mem_append]
    by_cases hg : (BaseAction.mk s.group testSet).isGiant = true
    · simp only [hg, ↓reduceIte, affectedPoints, List.mem_filter, List.mem_range, i.isLt,
        true_and, Bool.not_eq_true', decide_eq_false_iff_not,
        isAffectedPoint_iff_mem_aff hact hnd hsub hs_deg hs_val hH i, hg_iff.1 hg]
      tauto
    · simp only [hg, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, or_false, iff_self_or]
      exact fun h => absurd (hg_iff.2 h.1) hg

/-- Exact bridge from `extractFullCert` to `Perm.Certificates.certK`. -/
theorem toSubgroup_extractFullCert {act : BaseAction} (hact : act.Valid) {testSet : List ℕ}
    {s : ConcreteBeardState} (hs_deg : s.group.deg = act.group.deg) (hs_val : s.group.Valid)
    {L : Type*} {x : Fin act.group.deg → L}
    (hW : {i : Fin act.group.deg | i.val ∈ s.window} =
      Perm.Certificates.beardW (act.hom hact) (testSetFinset act.base testSet) x)
    (hH : s.group.toSubgroupAt hs_deg hs_val =
      (Perm.Certificates.beardH (act.hom hact) (testSetFinset act.base testSet) x).map
        (stabAEmbed hact testSet)) :
    (extractFullCert s (List.range act.group.deg)).toSubgroupAt
        ((kernel_deg _ _).trans hs_deg) (kernel_valid hs_val _) =
      (Perm.Certificates.certK (act.hom hact) (testSetFinset act.base testSet) x).map
        (stabAEmbed hact testSet) := by
  have hnd : ((List.range act.group.deg).filter fun u => !decide (u ∈ s.window)).Nodup :=
    List.nodup_range.filter _
  have hlt : ∀ u ∈ (List.range act.group.deg).filter (fun u => !decide (u ∈ s.window)),
      u < act.group.deg := fun u hu => List.mem_range.1 (List.mem_filter.1 hu).1
  dsimp only [extractFullCert]
  rw [toSubgroupAt_kernel hs_deg hs_val hnd hlt, hH, Perm.Certificates.certK_eq]
  ext σ
  simp only [StringIso.mem_pointwiseStab, Subgroup.mem_map, Subgroup.mem_inf,
    mem_fixingSubgroup_iff, Set.mem_ofPred_eq, List.mem_filter, List.mem_range,
    Bool.not_eq_true', decide_eq_false_iff_not, Set.mem_compl_iff, ← hW]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hfix⟩; exact ⟨a, ⟨ha, fun i hi => hfix i ⟨i.isLt, hi⟩⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hfix⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, fun i hi => hfix i hi.2⟩

/-- Exact bridge from `extractNonFullCert` to `Perm.Certificates.certM`. -/
theorem toSubgroup_extractNonFullCert {act : BaseAction} (hact : act.Valid) {testSet : List ℕ}
    (hnd : testSet.Nodup) (hsub : ∀ a ∈ testSet, a ∈ act.base)
    {s : ConcreteBeardState} (hs_deg : s.group.deg = act.group.deg) (hs_val : s.group.Valid)
    {L : Type*} {x : Fin act.group.deg → L}
    (hH : s.group.toSubgroupAt hs_deg hs_val =
      (Perm.Certificates.beardH (act.hom hact) (testSetFinset act.base testSet) x).map
        (stabAEmbed hact testSet)) :
    ∃ hval : (extractNonFullCert s testSet).Valid,
      (extractNonFullCert s testSet).toSubgroupAt (restrictGroup_deg _ _) hval =
        (Perm.Certificates.certM (act.hom hact) (testSetFinset act.base testSet) x).map
          (Equiv.permCongrHom (testSetEquiv hact.base_nodup hnd hsub).symm).toMonoidHom := by
  obtain ⟨hGA, hmap⟩ := restrictGroupRaw_eq_map_psiA hact hnd hsub hs_deg hs_val hH
  refine ⟨generate_valid hGA.restrictGroupRaw_valid, ?_⟩
  dsimp only [extractNonFullCert, restrictGroup]
  rw [toSubgroupAt_generate (restrictGroupRaw_deg _ _) hGA.restrictGroupRaw_valid, hmap,
    Perm.Certificates.certM_eq]

/-- **Unconditional soundness of `verifyFullCert`:** any accepted `K` is valid with
`gens.length ≤ deg ^ 2`, generates a subgroup of `Perm.Certificates.autG`, embeds into
`Perm.Certificates.stabA` as a giant (`Perm.Certificates.IsGiantOn`) on
`testSetFinset act.base testSet`, and certifies `Perm.Certificates.IsFull`. -/
theorem verifyFullCert_sound {act : BaseAction} (hact : act.Valid) {str testSet : List ℕ}
    (hnd : testSet.Nodup) (hsub : ∀ a ∈ testSet, a ∈ act.base) {K : PermGroupGen}
    (hv : verifyFullCert act str testSet K = true) :
    ∃ (hK_deg : K.deg = act.group.deg) (hK_val : K.Valid),
      K.gens.length ≤ act.group.deg ^ 2 ∧
      K.toSubgroupAt hK_deg hK_val ≤
        (Perm.Certificates.autG (G := act.group.toSubgroup hact.group_valid)
          (fun i => str.getD i.val 0)).map (act.group.toSubgroup hact.group_valid).subtype ∧
      K.toSubgroupAt hK_deg hK_val =
        ((K.toSubgroupAt hK_deg hK_val).comap (stabAEmbed hact testSet)).map
          (stabAEmbed hact testSet) ∧
      Perm.Certificates.IsGiantOn (act.hom hact) (testSetFinset act.base testSet)
        ((K.toSubgroupAt hK_deg hK_val).comap (stabAEmbed hact testSet)) ∧
      Perm.Certificates.IsFull (act.hom hact) (testSetFinset act.base testSet)
        (fun i => str.getD i.val 0) := by
  simp only [verifyFullCert, Bool.and_eq_true, decide_eq_true_eq, PermGroupGen.isValid_eq_true_iff,
    List.all_eq_true] at hv
  obtain ⟨⟨⟨⟨⟨⟨hK_deg, hK_val⟩, hK_len⟩, hmemG⟩, hstab⟩, hstr⟩, hgiant⟩ := hv
  have hK_le_G : K.toSubgroupAt hK_deg hK_val ≤ act.group.toSubgroup hact.group_valid := by
    rw [PermGroupGen.toSubgroupAt_eq_closure]
    apply (Subgroup.closure_le _).2
    rintro _ ⟨g, hg, rfl⟩
    have hm := (mem_eq_true_iff rfl hact.group_valid ((hK_val g hg).1.trans hK_deg)
      (hK_val g hg).2).1 (hmemG g hg)
    rwa [PermGroupGen.toSubgroupAt_rfl] at hm
  have hK_str : K.toSubgroup hK_val ≤ Perm.Certificates.autW ⊤
      {i : Fin K.deg | i.val ∈ List.range K.deg} (fun i : Fin K.deg => str.getD i.val 0) :=
    (preservesStringOn_eq_true_iff hK_val (fun _ h => List.mem_range.1 h)).1 (hK_deg ▸ hstr)
  have hK_autG : ∀ σ ∈ K.toSubgroupAt hK_deg hK_val,
      ∀ i : Fin act.group.deg, str.getD (σ i).val 0 = str.getD i.val 0 := by
    rintro _ ⟨τ, hτ, rfl⟩ i
    have h2 := (Perm.Certificates.mem_autW.1 (hK_str hτ)).2.2 (finCongr hK_deg.symm i)
      (List.mem_range.2 (finCongr hK_deg.symm i).isLt)
    change str.getD ((Equiv.permCongr (finCongr hK_deg) τ) i).val 0 = str.getD i.val 0
    simpa only [Perm.smul_def, Equiv.permCongr_apply, finCongr_apply, Fin.val_cast,
      finCongr_symm] using h2
  have hK_stab : K.toSubgroupAt hK_deg hK_val ≤ (stabAEmbed hact testSet).range := by
    rw [PermGroupGen.toSubgroupAt_eq_closure]
    apply (Subgroup.closure_le _).2
    rintro _ ⟨g, hg, rfl⟩
    have hgG := hK_le_G (K.mem_toSubgroupAt_of_mem_gens hK_deg hK_val hg)
    have hA_fix : act.hom hact ⟨_, hgG⟩ • testSetFinset act.base testSet =
        testSetFinset act.base testSet := by
      refine Finset.eq_of_subset_of_card_le (fun j hj => ?_) (Finset.card_smul_finset _ _).ge
      obtain ⟨i, hi, rfl⟩ := Finset.mem_smul_finset.1 hj
      rw [mem_testSetFinset, Perm.smul_def, BaseAction.hom_apply_getD, FinPerm.toPermAt_apply,
        windowReindex_val, ← List.getD_eq_getElem act.base 0 i.isLt]
      exact hstab g hg _ ((mem_testSetFinset act.base testSet i).1 hi)
    exact ⟨⟨⟨_, hgG⟩, (Perm.Certificates.mem_stabA (act.hom hact)).2 hA_fix⟩, rfl⟩
  let Ksub : Subgroup (Perm.Certificates.stabA (act.hom hact) (testSetFinset act.base testSet)) :=
    (K.toSubgroupAt hK_deg hK_val).comap (stabAEmbed hact testSet)
  have hKsub_map : K.toSubgroupAt hK_deg hK_val = Ksub.map (stabAEmbed hact testSet) := by
    ext σ
    simp only [Subgroup.mem_map, Ksub, Subgroup.mem_comap]
    refine ⟨fun h => ?_, fun ⟨_, ha, h⟩ => h ▸ ha⟩
    obtain ⟨a, ha⟩ := hK_stab h
    exact ⟨a, ha.symm ▸ h, ha⟩
  have hKg : Perm.Certificates.IsGiantOn (act.hom hact) (testSetFinset act.base testSet) Ksub :=
    (isGiant_iff_isGiantOn hact hnd hsub hK_deg hK_val hKsub_map).1 hgiant
  refine ⟨hK_deg, hK_val, hK_len, fun σ hσ =>
    ⟨⟨σ, hK_le_G hσ⟩, Perm.Certificates.mem_autG.2 (hK_autG σ hσ), rfl⟩,
    hKsub_map, hKg,
    (Perm.Certificates.isFull_iff_le _).2 (((Perm.Certificates.isGiantOn_iff _).1 hKg).trans
      (Subgroup.map_mono fun a ha => Perm.Certificates.mem_autW.2
        ⟨Subgroup.mem_top _, Set.smul_set_univ, fun i _ => hK_autG _ ha i⟩))⟩

/-- **Completeness of `verifyFullCert` on `extractFullCert`:** under `Perm.Certificates.Thresholds`,
when `beardH` is a giant on `testSet`, `extractFullCert` passes `verifyFullCert`. -/
theorem verifyFullCert_extractFullCert {act : BaseAction} (hact : act.Valid) {str testSet : List ℕ}
    (hnd : testSet.Nodup) (hsub : ∀ a ∈ testSet, a ∈ act.base) {Kthr : ℕ → ℕ}
    (hT : Perm.Certificates.Thresholds Kthr act.group.deg testSet.length)
    {s : ConcreteBeardState} (hs_deg : s.group.deg = act.group.deg) (hs_val : s.group.Valid)
    (hW : {i : Fin act.group.deg | i.val ∈ s.window} =
      Perm.Certificates.beardW (act.hom hact) (testSetFinset act.base testSet)
        (fun i => str.getD i.val 0))
    (hH : s.group.toSubgroupAt hs_deg hs_val =
      (Perm.Certificates.beardH (act.hom hact) (testSetFinset act.base testSet)
        (fun i => str.getD i.val 0)).map (stabAEmbed hact testSet))
    (hgiant : Perm.Certificates.IsGiantOn (act.hom hact) (testSetFinset act.base testSet)
      (Perm.Certificates.beardH (act.hom hact) (testSetFinset act.base testSet)
        (fun i => str.getD i.val 0))) :
    verifyFullCert act str testSet (extractFullCert s (List.range act.group.deg)) = true := by
  set K := extractFullCert s (List.range act.group.deg)
  have hK_deg : K.deg = act.group.deg := (kernel_deg _ _).trans hs_deg
  have hK_val : K.Valid := kernel_valid hs_val _
  have hK_eq := toSubgroup_extractFullCert hact hs_deg hs_val hW hH
  have hT' : Perm.Certificates.Thresholds Kthr (Fintype.card (Fin act.group.deg))
      (testSetFinset act.base testSet).card := by
    rwa [Fintype.card_fin, card_testSetFinset hact.base_nodup hnd hsub]
  have hcf := Perm.Certificates.cert_full (act.hom hact) (fun i => str.getD i.val 0) hT' hgiant
  have hK_autW : K.toSubgroup hK_val ≤ Perm.Certificates.autW ⊤
      {i : Fin K.deg | i.val ∈ List.range K.deg} (fun i : Fin K.deg => str.getD i.val 0) := by
    intro τ hτ
    have hτ' : Equiv.permCongr (finCongr hK_deg) τ ∈
        (Perm.Certificates.certK (act.hom hact) (testSetFinset act.base testSet)
          (fun i => str.getD i.val 0)).map (stabAEmbed hact testSet) :=
      hK_eq ▸ Subgroup.mem_map_of_mem (Equiv.permCongrHom (finCongr hK_deg)).toMonoidHom hτ
    obtain ⟨a, ha, hae⟩ := Subgroup.mem_map.1 hτ'
    have hax := Perm.Certificates.mem_autG.1 (hcf.1 (Subgroup.mem_map_of_mem _ ha))
    refine Perm.Certificates.mem_autW.2 ⟨Subgroup.mem_top _, by
      ext i; simp only [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_ofPred_eq, List.mem_range,
        Fin.isLt], fun i _ => ?_⟩
    have hi : str.getD ((stabAEmbed hact testSet a) (finCongr hK_deg i)).val 0 =
        str.getD (finCongr hK_deg i).val 0 := hax (finCongr hK_deg i)
    rw [hae, Equiv.permCongr_apply, Equiv.symm_apply_apply] at hi
    simpa only [Perm.smul_def, finCongr_apply, Fin.val_cast] using hi
  simp only [verifyFullCert, Bool.and_eq_true, decide_eq_true_eq, PermGroupGen.isValid_eq_true_iff,
    List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨hK_deg, hK_val⟩, hs_deg ▸ extractFullCert_gens_length_le s _⟩, fun g hg => ?_⟩,
    fun g hg u hu => ?_⟩,
    hK_deg ▸ (preservesStringOn_eq_true_iff hK_val (fun _ h => List.mem_range.1 h)).2 hK_autW⟩,
    (isGiant_iff_isGiantOn hact hnd hsub hK_deg hK_val hK_eq).2
      ((Perm.Certificates.isGiantOn_iff _).2 hcf.2)⟩
  · obtain ⟨a, -, hae⟩ := Subgroup.mem_map.1
      (hK_eq ▸ K.mem_toSubgroupAt_of_mem_gens hK_deg hK_val hg)
    exact (mem_eq_true_iff rfl hact.group_valid ((hK_val g hg).1.trans hK_deg) (hK_val g hg).2).2
      (by rw [PermGroupGen.toSubgroupAt_rfl]; exact hae ▸ a.val.property)
  · obtain ⟨hGA, -⟩ := restrictGroupRaw_eq_map_psiA hact hnd hsub hK_deg hK_val hK_eq
    exact hGA.base_invariant g hg u hu

/-- **Soundness of `verifyNonFullCert`:** any accepted non-fullness certificate `M` certifies
`¬ IsGiantOn` on the beard group `s.group`. -/
theorem verifyNonFullCert_sound {act : BaseAction} (hact : act.Valid) {testSet : List ℕ}
    (hnd : testSet.Nodup) (hsub : ∀ a ∈ testSet, a ∈ act.base)
    {s : ConcreteBeardState} (hs_deg : s.group.deg = act.group.deg) (hs_val : s.group.Valid)
    {H : Subgroup (Perm.Certificates.stabA (act.hom hact) (testSetFinset act.base testSet))}
    (hH : s.group.toSubgroupAt hs_deg hs_val = H.map (stabAEmbed hact testSet))
    {M : PermGroupGen} (hv : verifyNonFullCert s testSet M = true) :
    ¬ Perm.Certificates.IsGiantOn (act.hom hact) (testSetFinset act.base testSet) H := by
  simp only [verifyNonFullCert, Bool.and_eq_true, decide_eq_true_eq,
    PermGroupGen.isValid_eq_true_iff, Bool.not_eq_true', Bool.eq_false_iff, List.all_eq_true] at hv
  obtain ⟨⟨⟨⟨hM_deg, hM_val⟩, -⟩, hM_ng⟩, hM_sub⟩ := hv
  obtain ⟨hGA, -⟩ := restrictGroupRaw_eq_map_psiA hact hnd hsub hs_deg hs_val hH
  intro hgiant
  have hG_giant := (isGiant_iff_isGiantOn hact hnd hsub hs_deg hs_val hH).2 hgiant
  rw [BaseAction.isGiant, Giant.isGiant_eq_true_iff (restrictGroupRaw_deg _ _)
    hGA.restrictGroupRaw_valid] at hG_giant
  have hle : (restrictGroupRaw testSet s.group).toSubgroupAt (restrictGroupRaw_deg _ _)
      hGA.restrictGroupRaw_valid ≤ M.toSubgroupAt hM_deg hM_val := by
    rw [PermGroupGen.toSubgroupAt_eq_closure]
    apply (Subgroup.closure_le _).2
    rintro _ ⟨g, hg, rfl⟩
    exact (mem_eq_true_iff hM_deg hM_val ((hGA.restrictGroupRaw_valid g hg).1.trans
      (restrictGroupRaw_deg _ _)) (hGA.restrictGroupRaw_valid g hg).2).1 (hM_sub g hg)
  exact hM_ng ((Giant.isGiant_eq_true_iff hM_deg hM_val).2 (hG_giant.trans hle))

/-- **Completeness of `verifyNonFullCert` on `extractNonFullCert`:** whenever `H` is not a giant
on `testSet`, `extractNonFullCert` passes `verifyNonFullCert`. -/
theorem verifyNonFullCert_extractNonFullCert {act : BaseAction} (hact : act.Valid)
    {testSet : List ℕ} (hnd : testSet.Nodup) (hsub : ∀ a ∈ testSet, a ∈ act.base)
    {s : ConcreteBeardState} (hs_deg : s.group.deg = act.group.deg) (hs_val : s.group.Valid)
    {H : Subgroup (Perm.Certificates.stabA (act.hom hact) (testSetFinset act.base testSet))}
    (hH : s.group.toSubgroupAt hs_deg hs_val = H.map (stabAEmbed hact testSet))
    (hng : ¬ Perm.Certificates.IsGiantOn (act.hom hact) (testSetFinset act.base testSet) H) :
    verifyNonFullCert s testSet (extractNonFullCert s testSet) = true := by
  obtain ⟨hGA, -⟩ := restrictGroupRaw_eq_map_psiA hact hnd hsub hs_deg hs_val hH
  have hM_deg : (extractNonFullCert s testSet).deg = testSet.length := restrictGroup_deg _ _
  have hM_val : (extractNonFullCert s testSet).Valid := generate_valid hGA.restrictGroupRaw_valid
  have hM_eq : (extractNonFullCert s testSet).toSubgroupAt hM_deg hM_val =
      (restrictGroupRaw testSet s.group).toSubgroupAt (restrictGroupRaw_deg _ _)
        hGA.restrictGroupRaw_valid :=
    toSubgroupAt_generate (restrictGroupRaw_deg _ _) hGA.restrictGroupRaw_valid
  simp only [verifyNonFullCert, Bool.and_eq_true, decide_eq_true_eq,
    PermGroupGen.isValid_eq_true_iff, Bool.not_eq_true', Bool.eq_false_iff, List.all_eq_true]
  refine ⟨⟨⟨⟨hM_deg, hM_val⟩, extractNonFullCert_gens_length_le s testSet⟩, fun hgiant => ?_⟩,
    fun g hg => (mem_eq_true_iff hM_deg hM_val ((hGA.restrictGroupRaw_valid g hg).1.trans
      (restrictGroupRaw_deg _ _)) (hGA.restrictGroupRaw_valid g hg).2).2
      (hM_eq ▸ (restrictGroupRaw testSet s.group).mem_toSubgroupAt_of_mem_gens
        (restrictGroupRaw_deg _ _) hGA.restrictGroupRaw_valid hg)⟩
  have hG := (Giant.isGiant_eq_true_iff hM_deg hM_val).1 hgiant
  rw [hM_eq] at hG
  exact hng ((isGiant_iff_isGiantOn hact hnd hsub hs_deg hs_val hH).1
    ((Giant.isGiant_eq_true_iff (restrictGroupRaw_deg _ _) hGA.restrictGroupRaw_valid).2 hG))

/-- `beardInit` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_beardInit {γ : Type} {encIn : γ ↪ List Bool}
    {act : γ → BaseAction} {testSet : γ → List ℕ}
    (hact : ComputableInPolyTime act encIn encBaseAction)
    (htest : ComputableInPolyTime testSet encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => beardInit (act x) (testSet x))
      encIn encConcreteBeardState := by
  polytime [beardInit]

/-- `beardEnlarge` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_beardEnlarge {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → ConcreteBeardState} {testSet domain : γ → List ℕ}
    (hs : ComputableInPolyTime s encIn encConcreteBeardState)
    (htest : ComputableInPolyTime testSet encIn (encList encUnary))
    (hdom : ComputableInPolyTime domain encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => beardEnlarge (s x) (testSet x) (domain x))
      encIn encBeardEnlargeResult := by
  polytime [beardEnlarge]

/-- `preservesStringOn` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_preservesStringOn {γ : Type} {encIn : γ ↪ List Bool}
    {G : γ → PermGroupGen} {window str : γ → List ℕ}
    (hG : ComputableInPolyTime G encIn encPermGroupGen)
    (hw : ComputableInPolyTime window encIn (encList encUnary))
    (hstr : ComputableInPolyTime str encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => preservesStringOn (G x) (window x) (str x)) encIn encBool := by
  polytime [preservesStringOn]

/-- `extractFullCert` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_extractFullCert {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → ConcreteBeardState} {domain : γ → List ℕ}
    (hs : ComputableInPolyTime s encIn encConcreteBeardState)
    (hdom : ComputableInPolyTime domain encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => extractFullCert (s x) (domain x)) encIn encPermGroupGen := by
  polytime [extractFullCert]

/-- `extractNonFullCert` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_extractNonFullCert {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → ConcreteBeardState} {testSet : γ → List ℕ}
    (hs : ComputableInPolyTime s encIn encConcreteBeardState)
    (htest : ComputableInPolyTime testSet encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => extractNonFullCert (s x) (testSet x))
      encIn encPermGroupGen := by
  polytime [extractNonFullCert]

/-- `verifyFullCert` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_verifyFullCert {γ : Type} {encIn : γ ↪ List Bool}
    {act : γ → BaseAction} {str testSet : γ → List ℕ} {K : γ → PermGroupGen}
    (hact : ComputableInPolyTime act encIn encBaseAction)
    (hstr : ComputableInPolyTime str encIn (encList encUnary))
    (htest : ComputableInPolyTime testSet encIn (encList encUnary))
    (hK : ComputableInPolyTime K encIn encPermGroupGen) :
    ComputableInPolyTime (fun x => verifyFullCert (act x) (str x) (testSet x) (K x))
      encIn encBool := by
  have hle : ComputableInPolyTime (fun x => decide ((K x).gens.length ≤ (act x).group.deg ^ 2))
      encIn encBool := unary_le' (by fun_prop) ((unary_pow 2).comp (by fun_prop))
  polytime [verifyFullCert]

/-- `verifyNonFullCert` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_verifyNonFullCert {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → ConcreteBeardState} {testSet : γ → List ℕ} {M : γ → PermGroupGen}
    (hs : ComputableInPolyTime s encIn encConcreteBeardState)
    (htest : ComputableInPolyTime testSet encIn (encList encUnary))
    (hM : ComputableInPolyTime M encIn encPermGroupGen) :
    ComputableInPolyTime (fun x => verifyNonFullCert (s x) (testSet x) (M x)) encIn encBool := by
  have hle : ComputableInPolyTime (fun x => decide ((M x).gens.length ≤ (testSet x).length ^ 2))
      encIn encBool := unary_le' (by fun_prop) ((unary_pow 2).comp (by fun_prop))
  polytime [verifyNonFullCert]

end Cslib.Algorithms.GraphIsomorphism.Babai.Certificates
