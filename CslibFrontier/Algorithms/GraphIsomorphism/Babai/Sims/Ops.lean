/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Contracts
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.PermRep
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Sims.Construct
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Sims.Table
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.GroupTheory.Perm.StringIso
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import CslibFrontier.Foundations.Data.List.Finset
import Mathlib.Data.Finite.Perm
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Schreier-Sims Group Operations and Functional Models

This module is an **intermediate prerequisite step** toward Babai's quasipolynomial graph
isomorphism algorithm (`https://github.com/cslib-community/cslib-frontier/issues/23324`;
[Babai2017GraphIsomorphism]). It builds exact executable functional models and correctness
theorems for all eight computational permutation-group operations needed downstream over
`PermRep`, `Sims.Table`, `Sims.Construct`, and `Cslib.GroupTheory.StringIso`:

* `strongGenSet` / `generate`: quadratic-size (`≤ deg ^ 2`) strong generating sets for `Γ_k`
  and `G` (`mem_toSubgroupAt_strongGenSet_iff`, `toSubgroupAt_generate`, `generate_gens_length_le`).
* `prefixStabilizer` / `stabilizer` / `kernel`: prefix, single-point (`MulAction.stabilizer`),
  and window pointwise (`StringIso.pointwiseStab`) stabilizers with `≤ deg ^ 2` generators.
* `memTable` / `mem` and `lift`: sifting membership decision (`mem_eq_true_iff`) and preimage
  lifting for window-index permutations (`lift_spec`).
* `orbits` and `cosetStep` / `cosetRepsBounded` / `cosetReps`: window orbit partition reusing
  `orbitPoints` from `PermRep.lean` (`orbits_spec`), and bounded-index BFS left-coset enumeration
  returning exact `StringIso.IsLeftTransversal`s (`cosetStep_spec`,
  `cosetRepsBounded_isLeftTransversal`).
* `windowReindex`, `restrictPerm`, `restrictGroupRaw`, `restrictGroup`: ordered-window reindexing
  and domain restriction onto `Fin w.length` (`toSubgroupAt_map_eq_range`, `toPermAt_restrictPerm`,
  `toSubgroupAt_restrictGroupRaw`, `toSubgroupAt_restrictGroup`, `restrictGroup_gens_length_le`).

## Main definitions

* `Cslib.Algorithms.GraphIsomorphism.Babai.Sims.BaseOrder.windowFirst`, `BaseOrder.pointFirst`,
  `strongGenSet`, `generate`, `prefixStabilizer`, `stabilizer`, `kernel`, `memTable`, `mem`:
  window/point base orders, strong generating sets, stabilizers, kernel, and membership.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Sims.MapsWindowBy`, `liftStep`, `lift`,
  `IsOrbitPartition`, `orbitsStep`, `orbits`: window lifting and orbit partition.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Sims.CosetSearchState`, `encCosetSearchState`,
  `cosetCovered`, `cosetVisit`, `cosetStep`, `cosetInit`, `cosetRepsBounded`, `cosetReps`,
  `CosetSearchInv`, `cosetPot`: bounded-index left-coset BFS state, step, and enumeration.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Sims.windowReindex`, `restrictPerm`,
  `restrictGroupRaw`, `restrictGroup`: ordered-window reindexing and uncompressed/compressed
  domain restriction.

## Main results

* `Cslib.Algorithms.GraphIsomorphism.Babai.Sims.strongGenSet_gens_length_le`,
  `mem_toSubgroupAt_strongGenSet_iff`, `toSubgroupAt_generate`, `generate_gens_length_le`,
  `toSubgroupAt_stabilizer`, `stabilizer_gens_length_le`, `toSubgroupAt_kernel`,
  `kernel_gens_length_le`: exact subgroup specifications and `≤ deg ^ 2` generator caps.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Sims.memTable_eq_true_iff`, `mem_eq_true_iff`,
  `lift_spec`, `orbits_spec`: exact correctness of `mem`, `lift`, and `orbits`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Sims.cosetCovered_eq_true_iff`, `cosetInit_inv`,
  `cosetStep_spec`, `cosetRepsBounded_isLeftTransversal`, `cosetRepsBounded_length_eq_index`,
  `cosetReps_isLeftTransversal`: bounded-index BFS invariant, potential decrease, exact
  `StringIso.IsLeftTransversal` spec, and transversal cardinality equality.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Sims.toSubgroupAt_map_eq_range`, `restrictPerm_valid`,
  `toPermAt_restrictPerm`, `restrictGroupRaw_valid`, `toSubgroupAt_restrictGroupRaw`,
  `restrictGroup_valid`, `restrictGroup_gens_length_le`, `toSubgroupAt_restrictGroup`: shared
  homomorphism-image and domain-restriction correctness theorems.

## References

* Adapted from Troy Lee's Apache-2.0 Lean 4 formalization [Lee2026GraphIso]
  (`https://github.com/troyjlee/graph-iso-lean`, license: Apache-2.0, commit
  `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`), specifically lean/GraphIso/Sims/Ops.lean,
  lean/GraphIso/Sims/Orbits.lean, lean/GraphIso/Sims/Cosets.lean, lean/GraphIso/Sims/Oracle.lean,
  lean/GraphIso/Reductions/Restriction.lean, and lean/GraphIso/Reductions/RestrictionData.lean.
  Modifications (Apache-2.0 Section 4(b)): replaced WinData boolean masks with plain
  duplicate-free `List ℕ` windows, reused `orbitPoints` from `PermRep.lean` instead of duplicating
  `orbitBFS` and `Array Bool` masks, reused `Cslib.GroupTheory.StringIso.{pointwiseStab,
  IsInvariant, IsLeftTransversal}` and Mathlib's `MulAction.orbit` and `MulAction.stabilizer`,
  packaged coset BFS state in `CosetSearchState` (`encCosetSearchState`) with a total
  `Function.iterate`-ready `cosetStep` and bounded-index `cosetRepsBounded` entrypoint, minimized
  `@[expose]`, and added degenerate (`deg = 0, 1`), `S_3`, `A_4`, and non-member witnesses.
* [Babai2017GraphIsomorphism]: permutation-group subroutines for Babai's string isomorphism
  algorithm (`https://github.com/cslib-community/cslib-frontier/issues/23324`).
* [DixonMortimer1996]: strong generating sets, point/setwise stabilizers, orbits, and transversals.
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.Babai.Sims

open Equiv Turing.MultiTapeTM Cslib.GroupTheory

/-! ### 1. Window-first and point-first base orders -/

namespace BaseOrder

/-- Base order on `Fin n` listing the points of `w` first (in list order), followed by all
remaining points of `Fin n` in increasing order. -/
@[expose] def windowFirst (n : ℕ) (w : List ℕ) : BaseOrder :=
  ⟨n, w ++ (List.range n).filter fun i => !decide (i ∈ w)⟩

/-- Base order on `Fin n` placing a single point `u` first. -/
@[expose] def pointFirst (n u : ℕ) : BaseOrder :=
  windowFirst n [u]

/-- The degree of `BaseOrder.windowFirst n w` is `n`. -/
@[simp, scoped grind =] theorem windowFirst_deg (n : ℕ) (w : List ℕ) :
    (windowFirst n w).deg = n := rfl

/-- The degree of `BaseOrder.pointFirst n u` is `n`. -/
@[simp, scoped grind =] theorem pointFirst_deg (n u : ℕ) :
    (pointFirst n u).deg = n := rfl

/-- For any duplicate-free window `w` of points `< n`, `windowFirst n w` is a permutation of
`List.range n`. -/
theorem windowFirst_perm {n : ℕ} {w : List ℕ} (hnd : w.Nodup) (hw : ∀ u ∈ w, u < n) :
    (windowFirst n w).points.Perm (List.range n) := by
  have hin : ((List.range n).filter fun i => decide (i ∈ w)).Perm w := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) hnd).2 fun i => ?_
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hw i h, h⟩⟩
  exact (hin.symm.append_right _).trans (List.filter_append_perm _ _)

/-- `BaseOrder.windowFirst n w` is valid whenever `w` is duplicate-free with entries `< n`. -/
theorem windowFirst_valid {n : ℕ} {w : List ℕ} (hnd : w.Nodup) (hw : ∀ u ∈ w, u < n) :
    (windowFirst n w).Valid :=
  Valid.of_perm (windowFirst_perm hnd hw)

/-- For `i < w.length`, the `i`-th point of `windowFirst n w` is `w.getD i 0`. -/
@[scoped grind =] theorem windowFirst_point {n : ℕ} {w : List ℕ} {i : ℕ} (hi : i < w.length) :
    (windowFirst n w).point i = w.getD i 0 := by
  rw [windowFirst, point, List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
    List.getD_eq_getElem?_getD]

/-- `BaseOrder.pointFirst n u` is valid whenever `u < n`. -/
theorem pointFirst_valid {n u : ℕ} (hu : u < n) : (pointFirst n u).Valid :=
  windowFirst_valid (List.nodup_singleton u) fun _ h => List.mem_singleton.1 h ▸ hu

/-- The first point of `BaseOrder.pointFirst n u` is `u`. -/
@[simp, scoped grind =] theorem pointFirst_point_zero (n u : ℕ) :
    (pointFirst n u).point 0 = u := by
  rw [pointFirst, windowFirst_point (by simp only [List.length_singleton, Nat.zero_lt_one])]
  rfl

end BaseOrder

/-! ### 2. Strong generating sets, `generate`, `stabilizer`, `kernel`, and `mem` -/

/-- Extract the entries of `T` in rows `≥ k` as a concrete `PermGroupGen` of degree `T.deg`. -/
@[expose] def strongGenSet (T : SimsTable) (k : ℕ) : PermGroupGen :=
  ⟨T.deg, (T.entries.filter fun e => decide (k ≤ e.row)).map SimsEntry.perm⟩

/-- The degree of `strongGenSet T k` is `T.deg`. -/
@[simp, scoped grind =] theorem strongGenSet_deg (T : SimsTable) (k : ℕ) :
    (strongGenSet T k).deg = T.deg := rfl

/-- `strongGenSet T k` is a valid `PermGroupGen` for any well-formed table `T`. -/
theorem strongGenSet_valid {n : ℕ} {b : BaseOrder} {G : Subgroup (Perm (Fin n))} {T : SimsTable}
    (hT : TableWF b G T) (k : ℕ) : (strongGenSet T k).Valid := by
  intro g hg
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hg
  have hmem := (List.mem_filter.1 he).1
  exact ⟨(hT.perm_deg e hmem).trans hT.table_deg.symm, hT.perm_valid e hmem⟩

/-- `strongGenSet T k` has at most `T.deg ^ 2` generators (enforcing the Schreier-Sims cap). -/
theorem strongGenSet_gens_length_le {n : ℕ} {b : BaseOrder} {G : Subgroup (Perm (Fin n))}
    {T : SimsTable} (hT : TableWF b G T) (k : ℕ) :
    (strongGenSet T k).gens.length ≤ T.deg ^ 2 := by
  rw [strongGenSet, List.length_map]
  exact (List.length_filter_le _ _).trans hT.entries_length_le

/-- In a complete table `T`, `strongGenSet T k` generates the exact pointwise stabilizer of the
first `k` base points in `G`. -/
theorem mem_toSubgroupAt_strongGenSet_iff {n : ℕ} {b : BaseOrder} {G : Subgroup (Perm (Fin n))}
    {T : SimsTable} (hT : Complete b G T) (k : ℕ) (x : Perm (Fin n)) :
    x ∈ (strongGenSet T k).toSubgroupAt ((strongGenSet_deg T k).trans hT.wf.table_deg)
        (strongGenSet_valid hT.wf k) ↔
      x ∈ G ∧ ∀ i < k, act x (b.point i) = b.point i := by
  have hset : {σ : Perm (Fin n) | ∃ (g : FinPerm) (hg : g ∈ (strongGenSet T k).gens),
      σ = g.toPermAt ((strongGenSet_valid hT.wf k g hg).1.trans
          ((strongGenSet_deg T k).trans hT.wf.table_deg))
        (strongGenSet_valid hT.wf k g hg).2} = entrySet n T k := by
    ext σ
    rw [mem_entrySet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hg
      obtain ⟨he_mem, hk⟩ := List.mem_filter.1 he
      exact ⟨e.row, e.point, e.perm, of_decide_eq_true hk,
        (SimsTable.slot_eq_some_iff_mem hT.wf.nodup).2 he_mem,
        hT.wf.perm_deg e he_mem, hT.wf.perm_valid e he_mem, rfl⟩
    · rintro ⟨l, j, g, hl, hslot, -, -, rfl⟩
      exact ⟨g, List.mem_map.2 ⟨⟨l, j, g⟩,
        List.mem_filter.2 ⟨SimsTable.mem_entries_of_slot_eq_some hslot, decide_eq_true hl⟩, rfl⟩,
        rfl⟩
  rw [PermGroupGen.toSubgroupAt_eq_closure, hset, mem_closure_entrySet_iff hT.wf hT.closed,
    hT.gamma_iff]

/-- Compress `G` into a strong generating set of the same subgroup with at most `G.deg ^ 2`
generators. -/
@[expose] def generate (G : PermGroupGen) : PermGroupGen :=
  strongGenSet (buildTable (BaseOrder.standard G.deg) G) 0

/-- Strong generating set for the pointwise stabilizer of the first `k` points of base `b`. -/
@[expose] def prefixStabilizer (b : BaseOrder) (G : PermGroupGen) (k : ℕ) : PermGroupGen :=
  strongGenSet (buildTable b G) k

/-- Strong generating set for the point stabilizer of `u` in `G`. -/
@[expose] def stabilizer (G : PermGroupGen) (u : ℕ) : PermGroupGen :=
  prefixStabilizer (BaseOrder.pointFirst G.deg u) G 1

/-- Strong generating set for the pointwise stabilizer (kernel) of a window `w` in `G`. -/
@[expose] def kernel (G : PermGroupGen) (w : List ℕ) : PermGroupGen :=
  prefixStabilizer (BaseOrder.windowFirst G.deg w) G w.length

/-- Decide membership in a subgroup represented by a complete `SimsTable` via sifting. -/
@[expose] def memTable (b : BaseOrder) (T : SimsTable) (p : FinPerm) : Bool :=
  decide ((sift b T 0 p).row = b.deg)

/-- Decide membership of `p` in `⟨G⟩` via Schreier-Sims table construction and sifting. -/
@[expose] def mem (G : PermGroupGen) (p : FinPerm) : Bool :=
  memTable (BaseOrder.standard G.deg) (buildTable (BaseOrder.standard G.deg) G) p

section BasicOps

variable {n : ℕ} {G : PermGroupGen}

/-- Degree of `prefixStabilizer b G k` equals `b.deg`. -/
@[simp, scoped grind =] theorem prefixStabilizer_deg (b : BaseOrder) (G : PermGroupGen) (k : ℕ) :
    (prefixStabilizer b G k).deg = b.deg := by
  simp only [prefixStabilizer, strongGenSet_deg, buildTable_deg]

/-- `prefixStabilizer b G k` is valid whenever `b.deg = G.deg` and `G` is valid. -/
theorem prefixStabilizer_valid {b : BaseOrder} (hdeg : b.deg = G.deg) (hG : G.Valid) (k : ℕ) :
    (prefixStabilizer b G k).Valid := by
  intro g hg
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hg
  obtain ⟨hed, hev⟩ := buildTable_entries_valid hdeg hG e (List.mem_filter.1 he).1
  exact ⟨hed.trans (prefixStabilizer_deg b G k).symm, hev⟩

/-- `prefixStabilizer b G k` has at most `b.deg ^ 2` generators whenever `k > 0` or every base
point `< b.deg` lies below `b.deg` (holding for any `G`, including malformed inputs). -/
theorem prefixStabilizer_gens_length_le {b : BaseOrder} (G : PermGroupGen) (k : ℕ)
    (hb : k = 0 → ∀ r < b.deg, b.point r < b.deg) :
    (prefixStabilizer b G k).gens.length ≤ b.deg ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [prefixStabilizer, strongGenSet, List.length_map]
    exact (List.length_filter_le _ _).trans (buildTable_entries_length_le (hb rfl) G)
  · obtain ⟨hnd, hmem⟩ := buildTable_keys b G
    set L := (buildTable b G).entries.filter fun e => decide (k ≤ e.row)
    have hLnd : (L.map fun e => (e.row, e.point)).Nodup :=
      hnd.sublist (List.filter_sublist.map _)
    have hLmem : ∀ e ∈ L, k ≤ e.row ∧ e.row < b.deg ∧
        (e.point < b.deg ∨ e.point = b.point e.row) := fun e he => by
      obtain ⟨heT, hkr⟩ := List.mem_filter.1 he
      exact ⟨of_decide_eq_true hkr, hmem e heT⟩
    set Lin := L.filter fun e => decide (e.point < b.deg)
    set Lout := L.filter fun e => !decide (e.point < b.deg)
    have hsplit : L.length = Lin.length + Lout.length := by
      simpa only [Lin, Lout] using
        List.length_eq_length_filter_add (l := L) fun e => decide (e.point < b.deg)
    have hin_le : Lin.length ≤ (b.deg - k) * b.deg := by
      have hle := (hLnd.sublist (List.filter_sublist.map _)).length_le_card_of_subset
        (s := Finset.Ico k b.deg ×ˢ Finset.range b.deg) fun p hp => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
          obtain ⟨heL, hpt⟩ := List.mem_filter.1 he
          exact Finset.mem_product.2 ⟨Finset.mem_Ico.2 ⟨(hLmem e heL).1, (hLmem e heL).2.1⟩,
            Finset.mem_range.2 (of_decide_eq_true hpt)⟩
      simpa only [List.length_map, Finset.card_product, Nat.card_Ico, Finset.card_range] using hle
    have hout_le : Lout.length ≤ b.deg - k := by
      have hsub : (Lout.map fun e => (e.row, e.point)).Nodup :=
        hLnd.sublist (List.filter_sublist.map _)
      have hrow_nd : (Lout.map SimsEntry.row).Nodup := by
        rw [List.nodup_map_iff_inj_on hsub.of_map]
        intro a ha b' hb' hr
        have hpt (e : SimsEntry) (he : e ∈ Lout) : e.point = b.point e.row := by
          obtain ⟨heL, hnot⟩ := List.mem_filter.1 he
          exact (hLmem e heL).2.2.resolve_left
            (by simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hnot)
        exact (List.nodup_map_iff_inj_on hsub.of_map).1 hsub a ha b' hb'
          (Prod.ext hr ((hpt a ha).trans ((congrArg b.point hr).trans (hpt b' hb').symm)))
      have hle := hrow_nd.length_le_card_of_subset (s := Finset.Ico k b.deg) fun r hr => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
        have heL := (List.mem_filter.1 he).1
        exact Finset.mem_Ico.2 ⟨(hLmem e heL).1, (hLmem e heL).2.1⟩
      simpa only [List.length_map, Nat.card_Ico] using hle
    rw [prefixStabilizer, strongGenSet, List.length_map]
    change L.length ≤ b.deg ^ 2
    have hmul : (b.deg - k) * b.deg + (b.deg - k) ≤ b.deg ^ 2 := by
      cases hn : b.deg with
      | zero => simp only [Nat.zero_sub, zero_mul, Nat.add_zero, sq, le_refl]
      | succ m =>
        have hle1 : m + 1 - k ≤ m := by omega
        have h1 := Nat.mul_le_mul_right (m + 1) hle1
        nlinarith
    omega

/-- Membership characterization for `prefixStabilizer b G k`. -/
theorem mem_toSubgroupAt_prefixStabilizer_iff {b : BaseOrder} (hb_deg : b.deg = n) (hb : b.Valid)
    (hG_deg : G.deg = n) (hG : G.Valid) (k : ℕ) (x : Perm (Fin n)) :
    x ∈ (prefixStabilizer b G k).toSubgroupAt ((prefixStabilizer_deg b G k).trans hb_deg)
        (prefixStabilizer_valid (hb_deg.trans hG_deg.symm) hG k) ↔
      x ∈ G.toSubgroupAt hG_deg hG ∧ ∀ i < k, act x (b.point i) = b.point i :=
  mem_toSubgroupAt_strongGenSet_iff (complete_build hb_deg hb hG_deg hG) k x

/-- Degree of `generate G` equals `G.deg`. -/
@[simp, scoped grind =] theorem generate_deg (G : PermGroupGen) : (generate G).deg = G.deg := by
  simp only [generate, strongGenSet_deg, buildTable_deg, BaseOrder.standard_deg]

/-- `generate G` is valid for any valid `G`. -/
theorem generate_valid (hG : G.Valid) : (generate G).Valid :=
  prefixStabilizer_valid rfl hG 0

/-- `generate G` has at most `G.deg ^ 2` generators (unconditionally for any `G`). -/
theorem generate_gens_length_le (G : PermGroupGen) : (generate G).gens.length ≤ G.deg ^ 2 :=
  prefixStabilizer_gens_length_le G 0 fun _ _ hk => (BaseOrder.standard_valid G.deg).point_lt hk

/-- `generate G` generates the exact same subgroup as `G`. -/
theorem toSubgroupAt_generate (hG_deg : G.deg = n) (hG : G.Valid) :
    (generate G).toSubgroupAt ((generate_deg G).trans hG_deg) (generate_valid hG) =
      G.toSubgroupAt hG_deg hG := by
  ext x
  dsimp only [generate]
  rw [mem_toSubgroupAt_strongGenSet_iff
    (complete_build ((BaseOrder.standard_deg G.deg).trans hG_deg)
      (BaseOrder.standard_valid G.deg) hG_deg hG) 0]
  simp only [Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, and_true]

/-- Degree of `stabilizer G u` equals `G.deg`. -/
@[simp, scoped grind =] theorem stabilizer_deg (G : PermGroupGen) (u : ℕ) :
    (stabilizer G u).deg = G.deg := by
  simp only [stabilizer, prefixStabilizer_deg, BaseOrder.pointFirst_deg]

/-- `stabilizer G u` is valid for any valid `G` and any point `u`. -/
theorem stabilizer_valid (hG : G.Valid) (u : ℕ) : (stabilizer G u).Valid :=
  prefixStabilizer_valid rfl hG 1

/-- `stabilizer G u` has at most `G.deg ^ 2` generators (unconditionally for any `G` and `u`). -/
theorem stabilizer_gens_length_le (G : PermGroupGen) (u : ℕ) :
    (stabilizer G u).gens.length ≤ G.deg ^ 2 :=
  prefixStabilizer_gens_length_le G 1 fun h => absurd h Nat.one_ne_zero

/-- `stabilizer G u` generates the exact point stabilizer of `⟨u, hu⟩` in `G.toSubgroupAt`. -/
theorem toSubgroupAt_stabilizer (hG_deg : G.deg = n) (hG : G.Valid) {u : ℕ} (hu : u < n) :
    (stabilizer G u).toSubgroupAt ((stabilizer_deg G u).trans hG_deg) (stabilizer_valid hG u) =
      G.toSubgroupAt hG_deg hG ⊓ MulAction.stabilizer (Perm (Fin n)) (⟨u, hu⟩ : Fin n) := by
  ext x
  dsimp only [stabilizer]
  rw [mem_toSubgroupAt_prefixStabilizer_iff ((BaseOrder.pointFirst_deg G.deg u).trans hG_deg)
      (BaseOrder.pointFirst_valid (hG_deg.symm ▸ hu)) hG_deg hG 1,
    Subgroup.mem_inf, MulAction.mem_stabilizer_iff, Perm.smul_def]
  simp only [Nat.lt_one_iff, forall_eq, BaseOrder.pointFirst_point_zero, act_of_lt _ hu]
  exact and_congr_right fun _ => ⟨fun h => Fin.ext h, congrArg Fin.val⟩

/-- Degree of `kernel G w` equals `G.deg`. -/
@[simp, scoped grind =] theorem kernel_deg (G : PermGroupGen) (w : List ℕ) :
    (kernel G w).deg = G.deg := by
  simp only [kernel, prefixStabilizer_deg, BaseOrder.windowFirst_deg]

/-- `kernel G w` is valid for any valid `G` and any window `w`. -/
theorem kernel_valid (hG : G.Valid) (w : List ℕ) : (kernel G w).Valid :=
  prefixStabilizer_valid rfl hG w.length

/-- `kernel G w` has at most `G.deg ^ 2` generators (unconditionally for any `G` and `w`). -/
theorem kernel_gens_length_le (G : PermGroupGen) (w : List ℕ) :
    (kernel G w).gens.length ≤ G.deg ^ 2 :=
  prefixStabilizer_gens_length_le G w.length fun hlen _ hr => by
    have hw : w = [] := List.eq_nil_of_length_eq_zero hlen
    subst hw
    exact (BaseOrder.windowFirst_valid List.nodup_nil
      fun _ h => absurd h List.not_mem_nil).point_lt hr

/-- `kernel G w` generates the exact pointwise stabilizer `StringIso.pointwiseStab` of
`{i | i.val ∈ w}` in `G.toSubgroupAt`. -/
theorem toSubgroupAt_kernel (hG_deg : G.deg = n) (hG : G.Valid) {w : List ℕ} (hnd : w.Nodup)
    (hw : ∀ u ∈ w, u < n) :
    (kernel G w).toSubgroupAt ((kernel_deg G w).trans hG_deg) (kernel_valid hG w) =
      StringIso.pointwiseStab (G.toSubgroupAt hG_deg hG) {i | i.val ∈ w} := by
  ext x
  dsimp only [kernel]
  rw [mem_toSubgroupAt_prefixStabilizer_iff ((BaseOrder.windowFirst_deg G.deg w).trans hG_deg)
      (BaseOrder.windowFirst_valid hnd fun u hu => hG_deg.symm ▸ hw u hu) hG_deg hG w.length,
    StringIso.mem_pointwiseStab]
  refine and_congr_right fun _ => ⟨fun h u hu => ?_, fun h i hi => ?_⟩
  · obtain ⟨i, hi, hiu⟩ := List.getElem_of_mem (show u.val ∈ w from hu)
    have hact := h i hi
    rw [BaseOrder.windowFirst_point hi, List.getD_eq_getElem _ _ hi, hiu,
      act_of_lt _ u.isLt] at hact
    exact Fin.ext hact
  · rw [BaseOrder.windowFirst_point hi, List.getD_eq_getElem _ _ hi,
      act_of_lt _ (hw _ (List.getElem_mem hi)),
      h ⟨_, hw _ (List.getElem_mem hi)⟩ (List.getElem_mem hi)]

/-- `memTable b T p` decides membership in `G` for any complete table `T`. -/
theorem memTable_eq_true_iff {b : BaseOrder} {H : Subgroup (Perm (Fin n))} {T : SimsTable}
    (hT : Complete b H T) {p : FinPerm} (hp_deg : p.deg = n) (hp : p.Valid) :
    memTable b T p = true ↔ p.toPermAt hp_deg hp ∈ H := by
  rw [memTable, decide_eq_true_eq, hT.wf.base_deg]
  exact hT.sift_row_eq_iff_mem hp_deg hp

/-- `mem G p` decides membership of `p` in `G.toSubgroupAt hG_deg hG`. -/
theorem mem_eq_true_iff (hG_deg : G.deg = n) (hG : G.Valid) {p : FinPerm}
    (hp_deg : p.deg = n) (hp : p.Valid) :
    mem G p = true ↔ p.toPermAt hp_deg hp ∈ G.toSubgroupAt hG_deg hG :=
  memTable_eq_true_iff
    (complete_build ((BaseOrder.standard_deg G.deg).trans hG_deg)
      (BaseOrder.standard_valid G.deg) hG_deg hG) hp_deg hp

end BasicOps

/-! ### 3. Lifting a window-index permutation (`lift`) -/

/-- `r` restricts on the ordered window `w` to the index permutation `π'`: for every
`j < w.length`, `r` maps `w[j]` to `w[π'(j)]`. -/
def MapsWindowBy (w : List ℕ) (r π' : FinPerm) : Prop :=
  ∀ j < w.length, r.applyNat (w.getD j 0) = w.getD (π'.applyNat j) 0

/-- Characterization of `MapsWindowBy`. -/
theorem mapsWindowBy_iff {w : List ℕ} {r π' : FinPerm} :
    MapsWindowBy w r π' ↔ ∀ j < w.length, r.applyNat (w.getD j 0) = w.getD (π'.applyNat j) 0 :=
  Iff.rfl

/-- One row of the lift: multiply `cur` on the right by the row-`i` entry sending `w[i]` to
`cur⁻¹(w[π'(i)])`. -/
@[expose] def liftStep (T : SimsTable) (w : List ℕ) (π' : FinPerm) (cur : FinPerm) (i : ℕ) :
    FinPerm :=
  match T.slot i (cur.inv.applyNat (w.getD (π'.applyNat i) 0)) with
  | none => cur
  | some σ => cur.comp σ

/-- Lift a window-index permutation `π'` to an element of `G` restricting to `π'` on `w`. -/
@[expose] def lift (G : PermGroupGen) (w : List ℕ) (π' : FinPerm) : FinPerm :=
  let T := buildTable (BaseOrder.windowFirst G.deg w) G
  (List.range w.length).foldl (liftStep T w π') (FinPerm.id G.deg)

/-- `liftStep` preserves `cur.deg`. -/
@[simp, scoped grind =] theorem liftStep_deg (T : SimsTable) (w : List ℕ) (π' cur : FinPerm)
    (i : ℕ) : (liftStep T w π' cur i).deg = cur.deg := by
  unfold liftStep
  cases T.slot i (cur.inv.applyNat (w.getD (π'.applyNat i) 0)) <;> rfl

/-- `lift G w π'` always has degree `G.deg`. -/
@[simp, scoped grind =] theorem lift_deg (G : PermGroupGen) (w : List ℕ) (π' : FinPerm) :
    (lift G w π').deg = G.deg := by
  suffices ∀ (l : List ℕ) (cur : FinPerm),
      (l.foldl (liftStep (buildTable (BaseOrder.windowFirst G.deg w) G) w π') cur).deg = cur.deg
    from (this _ _).trans (FinPerm.id_deg G.deg)
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons _ _ ih => exact fun cur => (ih _).trans (liftStep_deg _ _ _ _ _)

private theorem liftStep_spec {n : ℕ} {H : Subgroup (Perm (Fin n))} {w : List ℕ} {T : SimsTable}
    {π' r cur : FinPerm} (hC : Complete (BaseOrder.windowFirst n w) H T)
    (hr_deg : r.deg = n) (hr : r.Valid) (hrH : r.toPermAt hr_deg hr ∈ H)
    (hmap : MapsWindowBy w r π')
    {i : ℕ} (hi : i < w.length) (hcur_deg : cur.deg = n) (hcur : cur.Valid)
    (hcurH : cur.toPermAt hcur_deg hcur ∈ H)
    (himg : ∀ j < i, act (cur.toPermAt hcur_deg hcur) (w.getD j 0) = w.getD (π'.applyNat j) 0) :
    let cur' := liftStep T w π' cur i
    ∃ (hdeg' : cur'.deg = n) (hv' : cur'.Valid),
      cur'.toPermAt hdeg' hv' ∈ H ∧
      ∀ j < i + 1, act (cur'.toPermAt hdeg' hv') (w.getD j 0) = w.getD (π'.applyNat j) 0 := by
  have hw : ∀ u ∈ w, u < n := fun u hu => hC.wf.base_valid.lt u (List.mem_append_left _ hu)
  have hlen : w.length ≤ n := Nat.le.intro (by
    simpa only [BaseOrder.windowFirst, List.length_append] using hC.wf.base_valid.length)
  have hwi : w.getD i 0 < n := List.getD_eq_getElem w 0 hi ▸ hw _ (List.getElem_mem hi)
  have hri : act (r.toPermAt hr_deg hr) (w.getD i 0) = w.getD (π'.applyNat i) 0 :=
    (act_toPermAt hr_deg hr hwi).trans (hmap i hi)
  set y := (cur.toPermAt hcur_deg hcur)⁻¹ * r.toPermAt hr_deg hr
  have hyi : act y ((BaseOrder.windowFirst n w).point i) =
      cur.inv.applyNat (w.getD (π'.applyNat i) 0) := by
    have hlt := hri ▸ act_lt (r.toPermAt hr_deg hr) hwi
    rw [BaseOrder.windowFirst_point hi, act_mul, hri,
      ← act_toPermAt ((FinPerm.inv_deg cur).trans hcur_deg) (FinPerm.inv_valid hcur) hlt,
      FinPerm.toPermAt_inv hcur_deg hcur]
  have hfix : ∀ j < i, act y ((BaseOrder.windowFirst n w).point j) =
      (BaseOrder.windowFirst n w).point j := fun j hj => by
    have hjw := lt_trans hj hi
    have hwj : w.getD j 0 < n := List.getD_eq_getElem w 0 hjw ▸ hw _ (List.getElem_mem hjw)
    rw [BaseOrder.windowFirst_point hjw, act_mul, (act_toPermAt hr_deg hr hwj).trans (hmap j hjw),
      ← himg j hj, act_inv_act]
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1
    ((hC.slot_isSome_iff (lt_of_lt_of_le hi hlen) _).2
      ⟨y, H.mul_mem (H.inv_mem hcurH) hrH, hfix, hyi⟩)
  have hstep : liftStep T w π' cur i = cur.comp σ := by unfold liftStep; rw [hσ]
  have hsi : act (σ.toPermAt (hC.wf.slot_deg hσ) (hC.wf.slot_valid hσ)) (w.getD i 0) =
      cur.inv.applyNat (w.getD (π'.applyNat i) 0) :=
    BaseOrder.windowFirst_point (n := n) hi ▸ hC.wf.slot_image hσ
  dsimp only
  rw [hstep]
  refine ⟨(FinPerm.comp_deg _ _).trans hcur_deg,
    FinPerm.comp_valid (hcur_deg.trans (hC.wf.slot_deg hσ).symm) hcur (hC.wf.slot_valid hσ), ?_,
    fun j hj => ?_⟩
  · rw [FinPerm.toPermAt_comp hcur_deg (hC.wf.slot_deg hσ) hcur (hC.wf.slot_valid hσ)]
    exact H.mul_mem hcurH (hC.wf.slot_mem hσ)
  · rw [FinPerm.toPermAt_comp hcur_deg (hC.wf.slot_deg hσ) hcur (hC.wf.slot_valid hσ), act_mul]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [← BaseOrder.windowFirst_point (n := n) (lt_trans hj hi), hC.wf.slot_fixes hσ hj,
        BaseOrder.windowFirst_point (lt_trans hj hi), himg j hj]
    · rw [hsi, ← hyi, BaseOrder.windowFirst_point hi, act_mul, hri, act_act_inv]

/-- **Correctness of `lift`:** whenever some `r ∈ ⟨G⟩` restricts to `π'` on `w`, `lift G w π'`
returns a valid element of `⟨G⟩` restricting to `π'` on `w`. -/
theorem lift_spec {n : ℕ} {G : PermGroupGen} {w : List ℕ} {π' r : FinPerm}
    (hG_deg : G.deg = n) (hG : G.Valid) (hnd : w.Nodup) (hw : ∀ u ∈ w, u < n)
    (hr_deg : r.deg = n) (hr : r.Valid) (hrG : r.toPermAt hr_deg hr ∈ G.toSubgroupAt hG_deg hG)
    (hmap : MapsWindowBy w r π') :
    ∃ (hdeg : (lift G w π').deg = n) (hv : (lift G w π').Valid),
      (lift G w π').toPermAt hdeg hv ∈ G.toSubgroupAt hG_deg hG ∧
      MapsWindowBy w (lift G w π') π' := by
  subst hG_deg
  have hC := complete_build rfl (BaseOrder.windowFirst_valid hnd hw) rfl hG
  have hfold : ∀ m ≤ w.length,
      let cur := (List.range m).foldl
        (liftStep (buildTable (BaseOrder.windowFirst G.deg w) G) w π') (FinPerm.id G.deg)
      ∃ (hdeg : cur.deg = G.deg) (hv : cur.Valid), cur.toPermAt hdeg hv ∈ G.toSubgroupAt rfl hG ∧
        ∀ j < m, act (cur.toPermAt hdeg hv) (w.getD j 0) = w.getD (π'.applyNat j) 0 := by
    intro m
    induction m with
    | zero =>
      exact fun _ => ⟨FinPerm.id_deg G.deg, FinPerm.id_valid G.deg,
        (FinPerm.toPermAt_id G.deg) ▸ Subgroup.one_mem _,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨hd, hv, hH, himg⟩ := ih (Nat.le_of_succ_le hm)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact liftStep_spec hC hr_deg hr hrG hmap hm hd hv hH himg
  obtain ⟨hdeg, hv, hH, himg⟩ := hfold w.length le_rfl
  refine ⟨hdeg, hv, hH, fun j hj => ?_⟩
  have hwj : w.getD j 0 < G.deg := List.getD_eq_getElem w 0 hj ▸ hw _ (List.getElem_mem hj)
  exact (act_toPermAt hdeg hv hwj).symm.trans (himg j hj)

/-! ### 4. Orbit partition of an invariant window (`orbits`, reusing `orbitPoints`) -/

/-- `os` is an exact `G`-orbit partition of the window `w`: `os.flatten` is a permutation of `w`,
each part is nonempty, and every point in a part `o ∈ os` has `o` as its exact `MulAction.orbit`. -/
def IsOrbitPartition {n : ℕ} (G : Subgroup (Perm (Fin n))) (w : List ℕ) (os : List (List ℕ)) :
    Prop :=
  os.flatten.Perm w ∧
    ∀ o ∈ os, o ≠ [] ∧
      ∀ (i : Fin n), i.val ∈ o →
        ∀ j : ℕ, j ∈ o ↔ ∃ hj : j < n, (⟨j, hj⟩ : Fin n) ∈ MulAction.orbit G i

/-- Characterization of `IsOrbitPartition`. -/
theorem isOrbitPartition_iff {n : ℕ} {G : Subgroup (Perm (Fin n))} {w : List ℕ}
    {os : List (List ℕ)} :
    IsOrbitPartition G w os ↔
      os.flatten.Perm w ∧
        ∀ o ∈ os, o ≠ [] ∧
          ∀ (i : Fin n), i.val ∈ o →
            ∀ j : ℕ, j ∈ o ↔ ∃ hj : j < n, (⟨j, hj⟩ : Fin n) ∈ MulAction.orbit G i :=
  Iff.rfl

/-- Add the orbit of `p` (computed by `orbitPoints` from `PermRep.lean`) unless `p` is already
covered. -/
@[expose] def orbitsStep (G : PermGroupGen) (parts : List (List ℕ)) (p : ℕ) : List (List ℕ) :=
  if parts.any fun o => decide (p ∈ o) then parts
  else orbitPoints G p :: parts

/-- Partition a window `w` into its `G`-orbits using `orbitPoints` from `PermRep.lean`. -/
@[expose] def orbits (G : PermGroupGen) (w : List ℕ) : List (List ℕ) :=
  w.foldl (orbitsStep G) []

private structure OrbitFoldInv {n : ℕ} (H : Subgroup (Perm (Fin n))) (w : List ℕ)
    (parts : List (List ℕ)) : Prop where
  nodup : parts.flatten.Nodup
  orbit : ∀ o ∈ parts, o ≠ [] ∧
    ∀ (i : Fin n), i.val ∈ o →
      ∀ j : ℕ, j ∈ o ↔ ∃ hj : j < n, (⟨j, hj⟩ : Fin n) ∈ MulAction.orbit H i
  sub : ∀ i ∈ parts.flatten, i ∈ w

private theorem orbitsStep_preserve {G : PermGroupGen} (hG : G.Valid) {w : List ℕ}
    (hw : ∀ u ∈ w, u < G.deg)
    (hinv : StringIso.IsInvariant (G.toSubgroup hG) {i | i.val ∈ w})
    {parts : List (List ℕ)} (hI : OrbitFoldInv (G.toSubgroup hG) w parts)
    {p : ℕ} (hpw : p ∈ w) :
    OrbitFoldInv (G.toSubgroup hG) w (orbitsStep G parts p) ∧
      p ∈ (orbitsStep G parts p).flatten ∧
      ∀ q ∈ parts.flatten, q ∈ (orbitsStep G parts p).flatten := by
  have hpn : p < G.deg := hw p hpw
  unfold orbitsStep
  by_cases hseen : (parts.any fun o => decide (p ∈ o)) = true
  · simp only [hseen, ↓reduceIte]
    obtain ⟨o, ho, hpo⟩ := List.any_eq_true.1 hseen
    exact ⟨hI, List.mem_flatten.2 ⟨o, ho, of_decide_eq_true hpo⟩, fun _ h => h⟩
  · simp only [hseen, Bool.false_eq_true, ↓reduceIte]
    have hnotseen : p ∉ parts.flatten := fun hf =>
      let ⟨o, ho, hpo⟩ := List.mem_flatten.1 hf
      hseen (List.any_eq_true.2 ⟨o, ho, decide_eq_true hpo⟩)
    have hiff := mem_orbitPoints_iff G hG hpn
    have hpo : p ∈ orbitPoints G p := (hiff p).2 ⟨hpn, MulAction.mem_orbit_self _⟩
    have hdisj : ∀ j ∈ orbitPoints G p, j ∉ parts.flatten := fun j hj hjf => by
      obtain ⟨hj_lt, hjp⟩ := (hiff j).1 hj
      obtain ⟨o', ho', hjo'⟩ := List.mem_flatten.1 hjf
      exact hnotseen (List.mem_flatten.2
        ⟨o', ho', ((hI.orbit o' ho').2 ⟨j, hj_lt⟩ hjo' p).2 ⟨hpn, MulAction.mem_orbit_symm.1 hjp⟩⟩)
    refine ⟨⟨?_, fun o' ho' => ?_, fun i hi => ?_⟩,
      List.flatten_cons ▸ List.mem_append_left _ hpo,
      fun _ h => List.flatten_cons ▸ List.mem_append_right _ h⟩
    · rw [List.flatten_cons]
      exact List.nodup_append.2 ⟨schreierOrbit_nodup_points G p, hI.nodup,
        fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
    · rcases List.mem_cons.1 ho' with rfl | ho'
      · refine ⟨List.ne_nil_of_mem hpo, fun i hi j => ?_⟩
        have hip : i ∈ MulAction.orbit (G.toSubgroup hG) ⟨p, hpn⟩ := ((hiff i.val).1 hi).2
        rw [hiff j, MulAction.orbit_eq_iff.2 hip]
      · exact hI.orbit o' ho'
    · rcases List.mem_append.1 (List.flatten_cons ▸ hi) with hi | hi
      · exact StringIso.orbit_subset_of_isInvariant hinv hpw ((hiff i).1 hi).2
      · exact hI.sub i hi

private theorem orbits_fold {G : PermGroupGen} (hG : G.Valid) {w : List ℕ}
    (hw : ∀ u ∈ w, u < G.deg)
    (hinv : StringIso.IsInvariant (G.toSubgroup hG) {i | i.val ∈ w}) :
    ∀ (l : List ℕ) (parts : List (List ℕ)), (∀ p ∈ l, p ∈ w) →
      OrbitFoldInv (G.toSubgroup hG) w parts →
      OrbitFoldInv (G.toSubgroup hG) w (l.foldl (orbitsStep G) parts) ∧
        (∀ p ∈ l, p ∈ (l.foldl (orbitsStep G) parts).flatten) ∧
        ∀ q ∈ parts.flatten, q ∈ (l.foldl (orbitsStep G) parts).flatten
  | [], _, _, hI => ⟨hI, fun _ h => absurd h List.not_mem_nil, fun _ h => h⟩
  | p :: l, parts, hl, hI => by
    obtain ⟨hI₁, hp₁, hsub₁⟩ := orbitsStep_preserve hG hw hinv hI (hl p List.mem_cons_self)
    obtain ⟨hI₂, hall, hsub₂⟩ :=
      orbits_fold hG hw hinv l _ (fun q hq => hl q (List.mem_cons_of_mem _ hq)) hI₁
    exact ⟨hI₂, fun q hq => (List.mem_cons.1 hq).elim (fun h => h ▸ hsub₂ p hp₁) (hall q),
      fun q hq => hsub₂ q (hsub₁ q hq)⟩

/-- **Correctness of `orbits`:** on any `G`-invariant duplicate-free window `w`, `orbits G w`
returns an exact orbit partition of `w` under `G.toSubgroupAt hG_deg hG`. -/
theorem orbits_spec {n : ℕ} {G : PermGroupGen} {w : List ℕ}
    (hG_deg : G.deg = n) (hG : G.Valid) (hnd : w.Nodup) (hw : ∀ u ∈ w, u < n)
    (hinv : StringIso.IsInvariant (G.toSubgroupAt hG_deg hG) {i | i.val ∈ w}) :
    IsOrbitPartition (G.toSubgroupAt hG_deg hG) w (orbits G w) := by
  subst hG_deg
  rw [PermGroupGen.toSubgroupAt_rfl] at hinv ⊢
  have hI₀ : OrbitFoldInv (G.toSubgroup hG) w [] :=
    ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h (by simp only [List.flatten_nil, List.not_mem_nil, not_false_eq_true])⟩
  obtain ⟨hI, hall, -⟩ := orbits_fold hG hw hinv w [] (fun _ h => h) hI₀
  exact ⟨(List.perm_ext_iff_of_nodup hI.nodup hnd).2 fun i => ⟨hI.sub i, hall i⟩, hI.orbit⟩

/-! ### 5. Bounded-index left-coset BFS step and enumeration (`cosetStep`, `cosetReps`) -/

/-- BFS state for enumerating left coset representatives of a subgroup `K ≤ G`. -/
@[ext] structure CosetSearchState where
  /-- Pairwise coset-distinct representatives discovered so far. -/
  reps : List FinPerm
  /-- Representatives still awaiting expansion by `G.gens`. -/
  queue : List FinPerm
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `CosetSearchState` with two framed `FinPerm` lists. -/
enc_structure encCosetSearchState : CosetSearchState where
  reps : (encList encFinPerm),
  queue : (encList encFinPerm)

/-- Test whether `x` lies in the left coset `r' • K` of some `r' ∈ reps`, by sifting
`(r')⁻¹ * x` in a complete table `TK` for `K`. -/
@[expose] def cosetCovered (b : BaseOrder) (TK : SimsTable) (reps : List FinPerm)
    (x : FinPerm) : Bool :=
  reps.any fun r' => memTable b TK (r'.inv.comp x)

/-- Visit candidate `g ∘ r`: record and enqueue it unless its left coset of `K` is already
covered by `st.reps`. -/
@[expose] def cosetVisit (b : BaseOrder) (TK : SimsTable) (r : FinPerm)
    (st : CosetSearchState) (g : FinPerm) : CosetSearchState :=
  let cand := g.comp r
  if cosetCovered b TK st.reps cand then st
  else ⟨cand :: st.reps, cand :: st.queue⟩

/-- One deterministic BFS step of left-coset enumeration: pop the head of `st.queue` and expand
`g ∘ r` for every `g ∈ G.gens`, acting as the identity once `st.queue = []`. Ready for
`ComputableInPolyTime.iterateWith_spec` and DFS trampoline stepping. -/
@[expose] def cosetStep (b : BaseOrder) (TK : SimsTable) (G : PermGroupGen)
    (st : CosetSearchState) : CosetSearchState :=
  match st.queue with
  | [] => st
  | r :: rest => G.gens.foldl (cosetVisit b TK r) ⟨st.reps, rest⟩

/-- Initial coset-search state seeded with `FinPerm.id n`. -/
@[expose] def cosetInit (n : ℕ) : CosetSearchState :=
  ⟨[FinPerm.id n], [FinPerm.id n]⟩

/-- Bounded-index BFS enumeration of left-coset representatives of `K` in `G`, performing `bound`
BFS steps (complete whenever `[G : K] ≤ bound`). -/
def cosetRepsBounded (G K : PermGroupGen) (bound : ℕ) : List FinPerm :=
  let b := BaseOrder.standard G.deg
  let TK := buildTable b K
  ((cosetStep b TK G)^[bound] (cosetInit G.deg)).reps

/-- Unfolding equation for `cosetRepsBounded` as a `bound`-step iteration of `cosetStep`. -/
theorem cosetRepsBounded_eq_iterate (G K : PermGroupGen) (bound : ℕ) :
    cosetRepsBounded G K bound =
      ((cosetStep (BaseOrder.standard G.deg)
          (buildTable (BaseOrder.standard G.deg) K) G)^[bound] (cosetInit G.deg)).reps := by
  rfl

/-- Complete BFS enumeration of left-coset representatives of `K` in `G` (using the universal
index bound `G.deg!`). -/
def cosetReps (G K : PermGroupGen) : List FinPerm :=
  cosetRepsBounded G K G.deg.factorial

/-- Unfolding equation relating `cosetReps` to `cosetRepsBounded`. -/
theorem cosetReps_eq_bounded (G K : PermGroupGen) :
    cosetReps G K = cosetRepsBounded G K G.deg.factorial := by rfl

/-- Termination potential for coset BFS with index bound `I`. -/
@[expose] def cosetPot (I : ℕ) (st : CosetSearchState) : ℕ :=
  st.queue.length + (I - st.reps.length)

private structure CosetBaseInv {n : ℕ} (G K : Subgroup (Perm (Fin n))) (st : CosetSearchState) :
    Prop where
  valid : ∀ r ∈ st.reps, ∃ (hd : r.deg = n) (hv : r.Valid), r.toPermAt hd hv ∈ G
  distinct : st.reps.Pairwise fun a b =>
    ∀ (ha_deg : a.deg = n) (ha : a.Valid) (hb_deg : b.deg = n) (hb : b.Valid),
      (a.toPermAt ha_deg ha)⁻¹ * b.toPermAt hb_deg hb ∉ K
  queue_sub : ∀ r ∈ st.queue, r ∈ st.reps
  queue_nodup : st.queue.Nodup

/-- Full BFS invariant for left-coset enumeration of `K ≤ G`. -/
structure CosetSearchInv {n : ℕ} (G : PermGroupGen) (hG_deg : G.deg = n) (hG : G.Valid)
    (K : Subgroup (Perm (Fin n))) (st : CosetSearchState) : Prop where
  /-- Every recorded representative is valid of degree `n` and lies in `⟨G⟩`. -/
  valid : ∀ r ∈ st.reps, ∃ (hd : r.deg = n) (hv : r.Valid),
    r.toPermAt hd hv ∈ G.toSubgroupAt hG_deg hG
  /-- Recorded representatives lie in pairwise distinct left cosets of `K`. -/
  distinct : st.reps.Pairwise fun a b =>
    ∀ (ha_deg : a.deg = n) (ha : a.Valid) (hb_deg : b.deg = n) (hb : b.Valid),
      (a.toPermAt ha_deg ha)⁻¹ * b.toPermAt hb_deg hb ∉ K
  /-- Every queued representative is already recorded in `st.reps`. -/
  queue_sub : ∀ r ∈ st.queue, r ∈ st.reps
  /-- Queue has no duplicate representatives. -/
  queue_nodup : st.queue.Nodup
  /-- Every already-expanded representative has all generator images covered by `st.reps`. -/
  closed : ∀ r ∈ st.reps, r ∉ st.queue → ∀ g (hg : g ∈ G.gens),
    ∀ (hr_deg : r.deg = n) (hr : r.Valid),
      ∃ r' ∈ st.reps, ∃ (hr'_deg : r'.deg = n) (hr' : r'.Valid),
        (r'.toPermAt hr'_deg hr')⁻¹ *
          (g.toPermAt ((hG g hg).1.trans hG_deg) (hG g hg).2 * r.toPermAt hr_deg hr) ∈ K
  /-- The identity permutation `FinPerm.id n` is recorded in `st.reps`. -/
  one : FinPerm.id n ∈ st.reps

section CosetProofs

/-- `cosetCovered b TK reps x` decides whether `x` lies in `r' • K` for some `r' ∈ reps`. -/
theorem cosetCovered_eq_true_iff {n : ℕ} {b : BaseOrder} {K : Subgroup (Perm (Fin n))}
    {TK : SimsTable} (hTK : Complete b K TK) {reps : List FinPerm}
    (hreps : ∀ r ∈ reps, r.deg = n ∧ r.Valid) {x : FinPerm} (hx_deg : x.deg = n) (hx : x.Valid) :
    cosetCovered b TK reps x = true ↔
      ∃ r', ∃ (hr' : r' ∈ reps),
        (r'.toPermAt (hreps r' hr').1 (hreps r' hr').2)⁻¹ * x.toPermAt hx_deg hx ∈ K := by
  have hmem (r' : FinPerm) (hr' : r' ∈ reps) :
      memTable b TK (r'.inv.comp x) = true ↔
        (r'.toPermAt (hreps r' hr').1 (hreps r' hr').2)⁻¹ * x.toPermAt hx_deg hx ∈ K := by
    have hinv_d := (FinPerm.inv_deg r').trans (hreps r' hr').1
    have hinv_v := FinPerm.inv_valid (hreps r' hr').2
    rw [memTable_eq_true_iff hTK ((FinPerm.comp_deg _ _).trans hinv_d)
        (FinPerm.comp_valid (hinv_d.trans hx_deg.symm) hinv_v hx),
      FinPerm.toPermAt_comp hinv_d hx_deg hinv_v hx,
      FinPerm.toPermAt_inv (hreps r' hr').1 (hreps r' hr').2]
  simp only [cosetCovered, List.any_eq_true]
  exact exists_congr fun r' =>
    ⟨fun ⟨hr', h⟩ => ⟨hr', (hmem r' hr').1 h⟩, fun ⟨hr', h⟩ => ⟨hr', (hmem r' hr').2 h⟩⟩

private theorem length_le_index {n : ℕ} {G K : Subgroup (Perm (Fin n))} {reps : List FinPerm}
    (hv : ∀ r ∈ reps, ∃ (hd : r.deg = n) (hv : r.Valid), r.toPermAt hd hv ∈ G)
    (hd : reps.Pairwise fun a b =>
      ∀ (ha_deg : a.deg = n) (ha : a.Valid) (hb_deg : b.deg = n) (hb : b.Valid),
        (a.toPermAt ha_deg ha)⁻¹ * b.toPermAt hb_deg hb ∉ K)
    (hK : K ≤ G) : reps.length ≤ Nat.card G / Nat.card K := by
  rw [Nat.le_div_iff_mul_le Nat.card_pos]
  let f : Fin reps.length × K → G := fun p =>
    let hrm := hv reps[p.1.val] (List.getElem_mem p.1.isLt)
    ⟨reps[p.1.val].toPermAt hrm.1 hrm.2.1 * p.2, G.mul_mem hrm.2.2 (hK p.2.property)⟩
  have hf : Function.Injective f := by
    rintro ⟨i, κ⟩ ⟨j, κ'⟩ h
    simp only [f, Subtype.mk.injEq] at h
    obtain ⟨hid, hiv, -⟩ := hv reps[i.val] (List.getElem_mem i.isLt)
    obtain ⟨hjd, hjv, -⟩ := hv reps[j.val] (List.getElem_mem j.isLt)
    have hij : (reps[i.val].toPermAt hid hiv)⁻¹ * reps[j.val].toPermAt hjd hjv ∈ K := by
      have he : (reps[i.val].toPermAt hid hiv)⁻¹ * reps[j.val].toPermAt hjd hjv =
          (κ : Perm (Fin n)) * (κ' : Perm (Fin n))⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_inv_cancel_right]
      exact he ▸ K.mul_mem κ.property (K.inv_mem κ'.property)
    have hij' : i = j := by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact List.pairwise_iff_getElem.1 hd i j i.isLt j.isLt hlt hid hiv hjd hjv hij
      · refine List.pairwise_iff_getElem.1 hd j i j.isLt i.isLt hlt hjd hjv hid hiv ?_
        simpa only [mul_inv_rev, inv_inv] using K.inv_mem hij
    subst hij'
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
  have hcard := Nat.card_le_card_of_injective f hf
  rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin] at hcard

private theorem cosetVisit_spec {n : ℕ} {b : BaseOrder} {G K : Subgroup (Perm (Fin n))}
    {TK : SimsTable} (hTK : Complete b K TK) {r g : FinPerm}
    (hr_deg : r.deg = n) (hr : r.Valid) (hrG : r.toPermAt hr_deg hr ∈ G)
    (hg_deg : g.deg = n) (hg : g.Valid) (hgG : g.toPermAt hg_deg hg ∈ G)
    {st : CosetSearchState} (hst : CosetBaseInv G K st) :
    let st' := cosetVisit b TK r st g
    CosetBaseInv G K st' ∧
      (∃ r' ∈ st'.reps, ∃ (hr'_deg : r'.deg = n) (hr' : r'.Valid),
        (r'.toPermAt hr'_deg hr')⁻¹ * (g.toPermAt hg_deg hg * r.toPermAt hr_deg hr) ∈ K) ∧
      ∃ new : List FinPerm, st'.reps = new ++ st.reps ∧ st'.queue = new ++ st.queue := by
  have hx_deg : (g.comp r).deg = n := (FinPerm.comp_deg _ _).trans hg_deg
  have hx : (g.comp r).Valid := FinPerm.comp_valid (hg_deg.trans hr_deg.symm) hg hr
  have hden := FinPerm.toPermAt_comp hg_deg hr_deg hg hr
  have hreps : ∀ r' ∈ st.reps, r'.deg = n ∧ r'.Valid :=
    fun r' hr' => ⟨(hst.valid r' hr').1, (hst.valid r' hr').2.1⟩
  have hcov := cosetCovered_eq_true_iff hTK hreps hx_deg hx
  dsimp only [cosetVisit]
  by_cases hc : cosetCovered b TK st.reps (g.comp r) = true
  · simp only [hc, ↓reduceIte]
    obtain ⟨r', hr', hK⟩ := hcov.1 hc
    exact ⟨hst, ⟨r', hr', (hreps r' hr').1, (hreps r' hr').2, hden ▸ hK⟩, [], rfl, rfl⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hnot : ∀ r', ∀ (hr' : r' ∈ st.reps),
        (r'.toPermAt (hreps r' hr').1 (hreps r' hr').2)⁻¹ * (g.comp r).toPermAt hx_deg hx ∉ K :=
      fun r' hr' hK => hc (hcov.2 ⟨r', hr', hK⟩)
    refine ⟨⟨fun r' hr' => (List.mem_cons.1 hr').elim
        (fun h => h ▸ ⟨hx_deg, hx, hden ▸ G.mul_mem hgG hrG⟩) (hst.valid r'),
      List.pairwise_cons.2 ⟨fun a ha _ _ _ _ hK =>
        hnot a ha (by simpa only [mul_inv_rev, inv_inv] using K.inv_mem hK), hst.distinct⟩,
      fun r' hr' => (List.mem_cons.1 hr').elim (fun h => h ▸ List.mem_cons_self)
        (fun h => List.mem_cons_of_mem _ (hst.queue_sub r' h)),
      List.nodup_cons.2 ⟨fun h => hnot _ (hst.queue_sub _ h)
        (by rw [inv_mul_cancel]; exact K.one_mem), hst.queue_nodup⟩⟩,
      ⟨g.comp r, List.mem_cons_self, hx_deg, hx, by rw [← hden, inv_mul_cancel]; exact K.one_mem⟩,
      [g.comp r], rfl, rfl⟩

private theorem coset_fold {n : ℕ} {b : BaseOrder} {G K : Subgroup (Perm (Fin n))}
    {TK : SimsTable} (hTK : Complete b K TK) {r : FinPerm}
    (hr_deg : r.deg = n) (hr : r.Valid) (hrG : r.toPermAt hr_deg hr ∈ G) :
    ∀ (l : List FinPerm) (hl : ∀ g ∈ l, ∃ (hd : g.deg = n) (hv : g.Valid), g.toPermAt hd hv ∈ G)
      (st : CosetSearchState), CosetBaseInv G K st →
      let st' := l.foldl (cosetVisit b TK r) st
      CosetBaseInv G K st' ∧
        (∀ g (hg : g ∈ l), ∃ r' ∈ st'.reps, ∃ (hr'_deg : r'.deg = n) (hr' : r'.Valid),
          (r'.toPermAt hr'_deg hr')⁻¹ *
            (g.toPermAt (hl g hg).1 (hl g hg).2.1 * r.toPermAt hr_deg hr) ∈ K) ∧
        ∃ new : List FinPerm, st'.reps = new ++ st.reps ∧ st'.queue = new ++ st.queue
  | [], _, st, hst => ⟨hst, fun _ h => absurd h List.not_mem_nil, [], rfl, rfl⟩
  | g :: l, hl, st, hst => by
    obtain ⟨hg_deg, hg, hgG⟩ := hl g List.mem_cons_self
    obtain ⟨h₁, hcov, new₁, hr₁, hq₁⟩ := cosetVisit_spec hTK hr_deg hr hrG hg_deg hg hgG hst
    obtain ⟨h₂, hcovs, new₂, hr₂, hq₂⟩ :=
      coset_fold hTK hr_deg hr hrG l (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')) _ h₁
    rw [List.foldl_cons]
    refine ⟨h₂, fun g' hg' => ?_, new₂ ++ new₁, by rw [hr₂, hr₁, List.append_assoc],
      by rw [hq₂, hq₁, List.append_assoc]⟩
    rcases List.mem_cons.1 hg' with rfl | hg'
    · obtain ⟨r', hr', hd', hv', hK⟩ := hcov
      exact ⟨r', hr₂ ▸ List.mem_append_right _ hr', hd', hv', hK⟩
    · exact hcovs g' hg'

/-- **One active BFS coset step** preserves `CosetSearchInv` and strictly decreases `cosetPot`. -/
theorem cosetStep_spec {n : ℕ} {b : BaseOrder} {G : PermGroupGen} {K : Subgroup (Perm (Fin n))}
    {TK : SimsTable} (hG_deg : G.deg = n) (hG : G.Valid) (hTK : Complete b K TK)
    (hK : K ≤ G.toSubgroupAt hG_deg hG) {st : CosetSearchState}
    (hI : CosetSearchInv G hG_deg hG K st) {r : FinPerm} {rest : List FinPerm}
    (hq : st.queue = r :: rest) :
    CosetSearchInv G hG_deg hG K (cosetStep b TK G st) ∧
      cosetPot (Nat.card (G.toSubgroupAt hG_deg hG) / Nat.card K) (cosetStep b TK G st) + 1 ≤
        cosetPot (Nat.card (G.toSubgroupAt hG_deg hG) / Nat.card K) st := by
  obtain ⟨reps, queue⟩ := st
  simp only at hq
  subst hq
  have hrr := hI.queue_sub r List.mem_cons_self
  obtain ⟨hr_deg, hr, hrG⟩ := hI.valid r hrr
  have h₀ : CosetBaseInv (G.toSubgroupAt hG_deg hG) K ⟨reps, rest⟩ :=
    ⟨hI.valid, hI.distinct, fun q hq => hI.queue_sub q (List.mem_cons_of_mem _ hq),
      (List.nodup_cons.1 hI.queue_nodup).2⟩
  obtain ⟨h₁, hcov, new, hr', hq'⟩ := coset_fold hTK hr_deg hr hrG G.gens
    (fun g hg => ⟨(hG g hg).1.trans hG_deg, (hG g hg).2,
      G.mem_toSubgroupAt_of_mem_gens hG_deg hG hg⟩) _ h₀
  refine ⟨⟨h₁.valid, h₁.distinct, h₁.queue_sub, h₁.queue_nodup, ?_, ?_⟩, ?_⟩
  · intro q hq hqn g hg hq_deg hq_v
    simp only [cosetStep, hr'] at hq ⊢
    simp only [cosetStep, hq'] at hqn
    rcases List.mem_append.1 hq with hq | hq
    · exact absurd (List.mem_append_left _ hq) hqn
    · by_cases hqr : q = r
      · subst hqr
        obtain ⟨r'', hr'', hd'', hv'', hK'⟩ := hcov g hg
        exact ⟨r'', hr' ▸ hr'', hd'', hv'', hK'⟩
      · have hnot : q ∉ r :: rest := by
          rw [List.mem_cons, not_or]
          exact ⟨hqr, fun h => hqn (List.mem_append_right _ h)⟩
        obtain ⟨r'', hr'', hd'', hv'', hK'⟩ := hI.closed q hq hnot g hg hq_deg hq_v
        exact ⟨r'', List.mem_append_right _ hr'', hd'', hv'', hK'⟩
  · simp only [cosetStep, hr']
    exact List.mem_append_right _ hI.one
  · have hlen := length_le_index h₁.valid h₁.distinct hK
    simp only [cosetPot, cosetStep, hr', hq', List.length_append, List.length_cons] at hlen ⊢
    omega

/-- Iterating `cosetStep` for at least `cosetPot [G : K] st` rounds preserves `CosetSearchInv`
and empties the BFS queue. -/
theorem iterate_cosetStep_spec {n : ℕ} {b : BaseOrder} {G : PermGroupGen}
    {K : Subgroup (Perm (Fin n))} {TK : SimsTable} (hG_deg : G.deg = n) (hG : G.Valid)
    (hTK : Complete b K TK) (hK : K ≤ G.toSubgroupAt hG_deg hG) :
    ∀ (m : ℕ) (st : CosetSearchState), CosetSearchInv G hG_deg hG K st →
      cosetPot (Nat.card (G.toSubgroupAt hG_deg hG) / Nat.card K) st ≤ m →
      CosetSearchInv G hG_deg hG K ((cosetStep b TK G)^[m] st) ∧
        ((cosetStep b TK G)^[m] st).queue = []
  | 0, st, hI, hm => by
    have hq0 : st.queue.length = 0 := by simp only [cosetPot] at hm; omega
    exact ⟨hI, List.eq_nil_of_length_eq_zero hq0⟩
  | m + 1, st, hI, hm => by
    rw [Function.iterate_succ_apply]
    rcases hq : st.queue with _ | ⟨r, rest⟩
    · have hfix : cosetStep b TK G st = st := by simp only [cosetStep, hq]
      rw [hfix, Function.iterate_fixed hfix]
      exact ⟨hI, hq⟩
    · obtain ⟨hI', hpot⟩ := cosetStep_spec hG_deg hG hTK hK hI hq
      exact iterate_cosetStep_spec hG_deg hG hTK hK m _ hI' (by omega)

/-- Every permutation returned by `cosetRepsBounded G K bound` is valid of degree `n`, for any
`K` and `bound`. -/
theorem cosetRepsBounded_valid {n : ℕ} {G K : PermGroupGen} {bound : ℕ}
    (hG_deg : G.deg = n) (hG : G.Valid) :
    ∀ r ∈ cosetRepsBounded G K bound, r.deg = n ∧ r.Valid := by
  let P (st : CosetSearchState) : Prop :=
    (∀ x ∈ st.reps, x.deg = n ∧ x.Valid) ∧ ∀ x ∈ st.queue, x.deg = n ∧ x.Valid
  have hvisit : ∀ b TK {r g : FinPerm} (hr : r.deg = n ∧ r.Valid) (hg : g.deg = n ∧ g.Valid) acc,
      P acc → P (cosetVisit b TK r acc g) := fun b TK {r g} hr hg acc ⟨ha1, ha2⟩ => by
    have hcv : (g.comp r).deg = n ∧ (g.comp r).Valid :=
      ⟨(FinPerm.comp_deg _ _).trans hg.1, FinPerm.comp_valid (hg.1.trans hr.1.symm) hg.2 hr.2⟩
    dsimp only [cosetVisit]
    split_ifs
    · exact ⟨ha1, ha2⟩
    · exact ⟨fun x hx => (List.mem_cons.1 hx).elim (fun h => h ▸ hcv) (ha1 x),
        fun x hx => (List.mem_cons.1 hx).elim (fun h => h ▸ hcv) (ha2 x)⟩
  have hstep : ∀ b TK st, P st → P (cosetStep b TK G st) := fun b TK st ⟨hr, hq⟩ => by
    rcases hqu : st.queue with _ | ⟨r, rest⟩
    · simp only [cosetStep, hqu]
      exact ⟨hr, hq⟩
    · simp only [cosetStep, hqu]
      have hfold : ∀ (l : List FinPerm), (∀ g ∈ l, g.deg = n ∧ g.Valid) → ∀ acc, P acc →
          P (l.foldl (cosetVisit b TK r) acc) := fun l => by
        induction l with
        | nil => exact fun _ _ h => h
        | cons g gs ih =>
          intro hl acc hacc
          exact ih (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')) _
            (hvisit b TK (hq r (hqu ▸ List.mem_cons_self)) (hl g List.mem_cons_self) acc hacc)
      exact hfold G.gens (fun g hg => ⟨(hG g hg).1.trans hG_deg, (hG g hg).2⟩) ⟨st.reps, rest⟩
        ⟨hr, fun x hx => hq x (hqu ▸ List.mem_cons_of_mem _ hx)⟩
  have hiter : ∀ m b TK st, P st → P ((cosetStep b TK G)^[m] st) := fun m => by
    induction m with
    | zero => exact fun _ _ _ h => h
    | succ m ih =>
      exact fun b TK st h => Function.iterate_succ_apply' _ _ _ ▸ hstep b TK _ (ih _ _ _ h)
  have hinit : ∀ x ∈ [FinPerm.id G.deg], x.deg = n ∧ x.Valid := fun x hx =>
    List.mem_singleton.1 hx ▸ ⟨(FinPerm.id_deg _).trans hG_deg, FinPerm.id_valid _⟩
  rw [cosetRepsBounded_eq_iterate]
  exact (hiter bound _ _ (cosetInit G.deg) ⟨hinit, hinit⟩).1

/-- Every permutation returned by `cosetReps G K` is valid of degree `n`. -/
theorem cosetReps_valid {n : ℕ} {G K : PermGroupGen} (hG_deg : G.deg = n) (hG : G.Valid) :
    ∀ r ∈ cosetReps G K, r.deg = n ∧ r.Valid :=
  cosetRepsBounded_valid hG_deg hG

/-- The initial state `cosetInit G.deg` satisfies `CosetSearchInv`. -/
theorem cosetInit_inv {n : ℕ} {G : PermGroupGen} (hG_deg : G.deg = n) (hG : G.Valid)
    (K : Subgroup (Perm (Fin n))) : CosetSearchInv G hG_deg hG K (cosetInit G.deg) := by
  subst hG_deg
  refine ⟨fun r hr => ?_, List.pairwise_singleton _ _, fun _ h => h, List.nodup_singleton _,
    fun _ hr hrq => absurd hr hrq, List.mem_singleton_self _⟩
  rw [List.mem_singleton.1 hr]
  exact ⟨FinPerm.id_deg _, FinPerm.id_valid _, (FinPerm.toPermAt_id _).symm ▸ Subgroup.one_mem _⟩

/-- **Exact bounded-index left transversal:** whenever `[G : K] ≤ bound`, `cosetRepsBounded G K
bound` returns an exact `StringIso.IsLeftTransversal` of `K` in `G`. -/
theorem cosetRepsBounded_isLeftTransversal {n : ℕ} {G K : PermGroupGen} {bound : ℕ}
    (hG_deg : G.deg = n) (hG : G.Valid) (hK_deg : K.deg = n) (hK : K.Valid)
    (hle : K.toSubgroupAt hK_deg hK ≤ G.toSubgroupAt hG_deg hG)
    (hbound : Nat.card (G.toSubgroupAt hG_deg hG) / Nat.card (K.toSubgroupAt hK_deg hK) ≤ bound) :
    StringIso.IsLeftTransversal (G.toSubgroupAt hG_deg hG) (K.toSubgroupAt hK_deg hK)
      fun i : Fin (cosetRepsBounded G K bound).length =>
        ((cosetRepsBounded G K bound)[i.val]).toPermAt
          (cosetRepsBounded_valid hG_deg hG _ (List.getElem_mem i.isLt)).1
          (cosetRepsBounded_valid hG_deg hG _ (List.getElem_mem i.isLt)).2 := by
  set b := BaseOrder.standard G.deg
  set TK := buildTable b K
  have hTK := complete_build ((BaseOrder.standard_deg G.deg).trans hG_deg)
    (BaseOrder.standard_valid G.deg) hK_deg hK
  have hpot : cosetPot (Nat.card (G.toSubgroupAt hG_deg hG) /
      Nat.card (K.toSubgroupAt hK_deg hK)) (cosetInit G.deg) ≤ bound := by
    have hpos : 1 ≤ Nat.card (G.toSubgroupAt hG_deg hG) / Nat.card (K.toSubgroupAt hK_deg hK) :=
      Nat.div_pos (Subgroup.card_le_of_le hle) Nat.card_pos
    simp only [cosetPot, cosetInit, List.length_singleton]
    omega
  obtain ⟨hI, hq⟩ := iterate_cosetStep_spec hG_deg hG hTK hle bound (cosetInit G.deg)
    (cosetInit_inv hG_deg hG _) hpot
  have hreps_eq := cosetRepsBounded_eq_iterate G K bound
  refine ⟨⟨fun i => (hI.valid _ (hreps_eq ▸ List.getElem_mem i.isLt)).2.2, fun x hx => ?_⟩, ?_⟩
  · let C : Set (Perm (Fin n)) :=
      {c | ∃ r ∈ ((cosetStep b TK G)^[bound] (cosetInit G.deg)).reps,
        ∃ (hd : r.deg = n) (hv : r.Valid),
          (r.toPermAt hd hv)⁻¹ * c ∈ K.toSubgroupAt hK_deg hK}
    have hC : ∀ s ∈ {σ : Perm (Fin n) | ∃ (g : FinPerm) (hg : g ∈ G.gens),
        σ = g.toPermAt ((hG g hg).1.trans hG_deg) (hG g hg).2}, ∀ c ∈ C, s * c ∈ C := by
      rintro _ ⟨g, hg, rfl⟩ c ⟨r, hr, hd, hv, hrc⟩
      obtain ⟨r', hr', hd', hv', hK'⟩ := hI.closed r hr (hq ▸ List.not_mem_nil) g hg hd hv
      refine ⟨r', hr', hd', hv', ?_⟩
      have he : (r'.toPermAt hd' hv')⁻¹ *
          (g.toPermAt ((hG g hg).1.trans hG_deg) (hG g hg).2 * c) =
          ((r'.toPermAt hd' hv')⁻¹ *
            (g.toPermAt ((hG g hg).1.trans hG_deg) (hG g hg).2 * r.toPermAt hd hv)) *
          ((r.toPermAt hd hv)⁻¹ * c) := by group
      exact he ▸ Subgroup.mul_mem _ hK' hrc
    have h1 : (1 : Perm (Fin n)) ∈ C :=
      ⟨FinPerm.id n, hI.one, FinPerm.id_deg n, FinPerm.id_valid n,
        by rw [FinPerm.toPermAt_id, inv_one, one_mul]; exact Subgroup.one_mem _⟩
    rw [PermGroupGen.toSubgroupAt_eq_closure, ← Subgroup.mem_toSubmonoid,
      Subgroup.closure_toSubmonoid_of_finite] at hx
    have hmul : ∀ c ∈ C, x * c ∈ C := by
      induction hx using Submonoid.closure_induction with
      | mem s hs => exact hC s hs
      | one => intro c hc; rwa [one_mul]
      | mul a b _ _ iha ihb => intro c hc; rw [mul_assoc]; exact iha _ (ihb c hc)
    obtain ⟨r, hr, hd, hv, hrx⟩ := mul_one x ▸ hmul 1 h1
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (hreps_eq.symm ▸ hr)
    exact ⟨⟨idx, hidx⟩, hrx⟩
  · intro i j hij
    by_contra hne
    have hpw := List.pairwise_iff_getElem.1 (hreps_eq ▸ hI.distinct)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hpw i.val j.val i.isLt j.isLt hlt _ _ _ _ hij
    · exact hpw j.val i.val j.isLt i.isLt hlt _ _ _ _
        (by simpa only [mul_inv_rev, inv_inv] using Subgroup.inv_mem _ hij)

/-- Length of a `cosetRepsBounded` left transversal equals the subgroup index `[G : K]`. -/
theorem cosetRepsBounded_length_eq_index {n : ℕ} {G K : PermGroupGen} {bound : ℕ}
    (hG_deg : G.deg = n) (hG : G.Valid) (hK_deg : K.deg = n) (hK : K.Valid)
    (hle : K.toSubgroupAt hK_deg hK ≤ G.toSubgroupAt hG_deg hG)
    (hbound : Nat.card (G.toSubgroupAt hG_deg hG) / Nat.card (K.toSubgroupAt hK_deg hK) ≤ bound) :
    (cosetRepsBounded G K bound).length =
      Nat.card (G.toSubgroupAt hG_deg hG) / Nat.card (K.toSubgroupAt hK_deg hK) := by
  set Gsub := G.toSubgroupAt hG_deg hG
  set Ksub := K.toSubgroupAt hK_deg hK
  set rs := cosetRepsBounded G K bound
  have htr := cosetRepsBounded_isLeftTransversal hG_deg hG hK_deg hK hle hbound
  let f : Fin rs.length → Gsub ⧸ Ksub.subgroupOf Gsub := fun i =>
    QuotientGroup.mk ⟨rs[i.val].toPermAt
      (cosetRepsBounded_valid hG_deg hG _ (List.getElem_mem i.isLt)).1
      (cosetRepsBounded_valid hG_deg hG _ (List.getElem_mem i.isLt)).2, htr.mem i⟩
  have hbij : Function.Bijective f :=
    ⟨fun i j hij => htr.distinct i j (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 hij)),
     fun q => by
       obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
       obtain ⟨i, hi⟩ := htr.cover g.val g.property
       exact ⟨i, QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 hi)⟩⟩
  have hcard : rs.length = Nat.card (Gsub ⧸ Ksub.subgroupOf Gsub) := by
    simpa only [Nat.card_fin] using Nat.card_congr (Equiv.ofBijective f hbij)
  have hmul : Nat.card Gsub = Nat.card (Gsub ⧸ Ksub.subgroupOf Gsub) * Nat.card Ksub := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Ksub.subgroupOf Gsub),
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv]
  rw [hmul, Nat.mul_div_cancel _ Nat.card_pos]
  exact hcard

/-- **Complete left transversal:** `cosetReps G K` returns an exact `StringIso.IsLeftTransversal`
of `K` in `G`. -/
theorem cosetReps_isLeftTransversal {n : ℕ} {G K : PermGroupGen}
    (hG_deg : G.deg = n) (hG : G.Valid) (hK_deg : K.deg = n) (hK : K.Valid)
    (hle : K.toSubgroupAt hK_deg hK ≤ G.toSubgroupAt hG_deg hG) :
    StringIso.IsLeftTransversal (G.toSubgroupAt hG_deg hG) (K.toSubgroupAt hK_deg hK)
      fun i : Fin (cosetReps G K).length =>
        ((cosetReps G K)[i.val]).toPermAt
          (cosetReps_valid hG_deg hG _ (List.getElem_mem i.isLt)).1
          (cosetReps_valid hG_deg hG _ (List.getElem_mem i.isLt)).2 := by
  have hcard : Nat.card (G.toSubgroupAt hG_deg hG) ≤ n.factorial := by
    have hle_top := Subgroup.card_le_of_le (le_top : G.toSubgroupAt hG_deg hG ≤ ⊤)
    rwa [Subgroup.card_top, Nat.card_perm, Nat.card_eq_fintype_card (α := Fin n),
      Fintype.card_fin] at hle_top
  exact cosetRepsBounded_isLeftTransversal hG_deg hG hK_deg hK hle
    (hG_deg.symm ▸ (Nat.div_le_self _ _).trans hcard)

end CosetProofs

/-! ### 6. Window reindexing and domain restriction -/

/-- If `f` sends every generator of `G` to a valid permutation of degree `m` denoting its image
under a homomorphism `φ : G.toSubgroupAt hG_deg hG →* Perm (Fin m)`, then `⟨m, G.gens.map f⟩` is
valid and generates `φ.range`. -/
theorem toSubgroupAt_map_eq_range {n m : ℕ} {G : PermGroupGen}
    (hG_deg : G.deg = n) (hG : G.Valid) (φ : G.toSubgroupAt hG_deg hG →* Perm (Fin m))
    (f : FinPerm → FinPerm)
    (hf : ∀ g (hg : g ∈ G.gens), ∃ (hd : (f g).deg = m) (hv : (f g).Valid),
      (f g).toPermAt hd hv =
        φ ⟨g.toPermAt ((hG g hg).1.trans hG_deg) (hG g hg).2,
          G.mem_toSubgroupAt_of_mem_gens hG_deg hG hg⟩) :
    ∃ hraw : (⟨m, G.gens.map f⟩ : PermGroupGen).Valid,
      (⟨m, G.gens.map f⟩ : PermGroupGen).toSubgroupAt rfl hraw = φ.range := by
  have hraw : (⟨m, G.gens.map f⟩ : PermGroupGen).Valid := fun g' hg' => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hg'
    exact ⟨(hf g hg).1, (hf g hg).2.1⟩
  refine ⟨hraw, ?_⟩
  rw [PermGroupGen.toSubgroupAt_eq_closure]
  set S : Set (Perm (Fin n)) := {σ | ∃ (g : FinPerm) (hg : g ∈ G.gens),
    σ = g.toPermAt ((hG g hg).1.trans hG_deg) (hG g hg).2}
  have htop : Subgroup.closure (((↑) : G.toSubgroupAt hG_deg hG → Perm (Fin n)) ⁻¹' S) = ⊤ :=
    (G.toSubgroupAt_eq_closure hG_deg hG).symm ▸ Subgroup.closure_closure_coe_preimage
  rw [MonoidHom.range_eq_map, ← htop, MonoidHom.map_closure]
  refine congrArg Subgroup.closure (Set.ext fun π => ?_)
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage]
  exact ⟨fun ⟨_, hg', h⟩ => let ⟨g, hg, he⟩ := List.mem_map.1 hg'
      ⟨⟨_, G.mem_toSubgroupAt_of_mem_gens hG_deg hG hg⟩, ⟨g, hg, rfl⟩,
        (hf g hg).2.2.symm.trans (he ▸ h.symm)⟩,
    fun ⟨⟨_, _⟩, ⟨g, hg, rfl⟩, h⟩ => ⟨f g, List.mem_map.2 ⟨g, hg, rfl⟩, h.symm.trans
      (hf g hg).2.2.symm⟩⟩

/-- Reindexing equivalence `Fin w.length ≃ {i : Fin n | i.val ∈ w}` in list order. -/
def windowReindex {n : ℕ} {w : List ℕ} (hnd : w.Nodup) (hlt : ∀ u ∈ w, u < n) :
    Fin w.length ≃ {i : Fin n | i.val ∈ w} where
  toFun j := ⟨⟨w[j.val], hlt _ (List.getElem_mem j.isLt)⟩, List.getElem_mem j.isLt⟩
  invFun u := ⟨w.idxOf u.val.val, List.idxOf_lt_length_of_mem u.property⟩
  left_inv j := Fin.ext (hnd.idxOf_getElem j.val j.isLt)
  right_inv u := Subtype.ext (Fin.ext (List.getElem_idxOf (List.idxOf_lt_length_of_mem u.property)))

/-- Evaluation formula for `windowReindex` as `w[j.val]`. -/
@[simp, scoped grind =] theorem windowReindex_val {n : ℕ} {w : List ℕ} (hnd : w.Nodup)
    (hlt : ∀ u ∈ w, u < n) (j : Fin w.length) :
    ((windowReindex hnd hlt j : Fin n) : ℕ) = w[j.val] := by rfl

/-- Concrete restriction of `p` to the ordered window `w`: `j ↦ w.idxOf (p.applyNat w[j])`. -/
@[expose] def restrictPerm (w : List ℕ) (p : FinPerm) : FinPerm :=
  ⟨w.length, w.map fun u => w.idxOf (p.applyNat u)⟩

/-- Degree of `restrictPerm w p` equals `w.length`. -/
@[simp, scoped grind =] theorem restrictPerm_deg (w : List ℕ) (p : FinPerm) :
    (restrictPerm w p).deg = w.length := rfl

/-- Evaluation of `restrictPerm w p` at `j < w.length`. -/
@[scoped grind =] theorem restrictPerm_applyNat {w : List ℕ} {p : FinPerm} {j : ℕ}
    (hj : j < w.length) :
    (restrictPerm w p).applyNat j = w.idxOf (p.applyNat (w.getD j 0)) := by
  rw [restrictPerm, FinPerm.applyNat,
    List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hj), List.getElem_map,
    List.getD_eq_getElem _ _ hj]

/-- Uncompressed restriction of the generators of `G` onto the ordered window `w`. -/
@[expose] def restrictGroupRaw (w : List ℕ) (G : PermGroupGen) : PermGroupGen :=
  ⟨w.length, G.gens.map (restrictPerm w)⟩

/-- Degree of `restrictGroupRaw w G` equals `w.length`. -/
@[simp, scoped grind =] theorem restrictGroupRaw_deg (w : List ℕ) (G : PermGroupGen) :
    (restrictGroupRaw w G).deg = w.length := rfl

/-- Restricted generating set on `Fin w.length`, compressed by `Sims.generate` to `≤ w.length ^ 2`.
-/
@[expose] def restrictGroup (w : List ℕ) (G : PermGroupGen) : PermGroupGen :=
  generate (restrictGroupRaw w G)

/-- Degree of `restrictGroup w G` equals `w.length`. -/
@[simp, scoped grind =] theorem restrictGroup_deg (w : List ℕ) (G : PermGroupGen) :
    (restrictGroup w G).deg = w.length := generate_deg _

/-- Unconditional Schreier-Sims generator cap on `restrictGroup`. -/
theorem restrictGroup_gens_length_le (w : List ℕ) (G : PermGroupGen) :
    (restrictGroup w G).gens.length ≤ w.length ^ 2 := generate_gens_length_le _

/-- `restrictPerm w p` is valid whenever `p` is valid of degree `n` and leaves `w` invariant. -/
theorem restrictPerm_valid {n : ℕ} {w : List ℕ} (hnd : w.Nodup) (hlt : ∀ u ∈ w, u < n)
    {p : FinPerm} (hp_deg : p.deg = n) (hp : p.Valid) (hmap : ∀ u ∈ w, p.applyNat u ∈ w) :
    (restrictPerm w p).Valid := by
  refine ⟨by simp only [restrictPerm, List.length_map], hnd.map_on fun u hu v hv heq => ?_,
    fun y hy => ?_⟩
  · have hpa : p.applyNat u = p.applyNat v := by
      have hcongr := congrArg (fun k => w.getD k 0) heq
      rwa [List.getD_eq_getElem w 0 (List.idxOf_lt_length_of_mem (hmap u hu)),
        List.getD_eq_getElem w 0 (List.idxOf_lt_length_of_mem (hmap v hv)),
        List.getElem_idxOf, List.getElem_idxOf] at hcongr
    exact congrArg Fin.val ((p.toPermAt hp_deg hp).injective (a₁ := ⟨u, hlt u hu⟩)
      (a₂ := ⟨v, hlt v hv⟩) (Fin.ext (by simpa only [FinPerm.toPermAt_apply] using hpa)))
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
    exact List.idxOf_lt_length_of_mem (hmap u hu)

/-- `restrictPerm w p` denotes `StringIso.restrictHom hW (windowReindex hnd hlt) ⟨p, hpG⟩`. -/
theorem toPermAt_restrictPerm {n : ℕ} {G : Subgroup (Perm (Fin n))} {w : List ℕ}
    (hnd : w.Nodup) (hlt : ∀ u ∈ w, u < n)
    (hW : StringIso.IsInvariant G {i : Fin n | i.val ∈ w})
    {p : FinPerm} (hp_deg : p.deg = n) (hp : p.Valid) (hpG : p.toPermAt hp_deg hp ∈ G)
    (hv : (restrictPerm w p).Valid) :
    (restrictPerm w p).toPermAt (restrictPerm_deg w p) hv =
      StringIso.restrictHom hW (windowReindex hnd hlt) ⟨p.toPermAt hp_deg hp, hpG⟩ := by
  symm
  rw [StringIso.restrictHom_eq_iff]
  intro j
  apply Fin.ext
  have hmem : p.applyNat w[j.val] ∈ w := by
    have h := hW.apply_mem hpG (u := ⟨w[j.val], hlt _ (List.getElem_mem j.isLt)⟩)
      (List.getElem_mem j.isLt)
    simpa only [Set.mem_ofPred_eq, FinPerm.toPermAt_apply] using h
  rw [FinPerm.toPermAt_apply, windowReindex_val, windowReindex_val,
    ← List.getD_eq_getElem w 0 ((restrictPerm w p).toPermAt (restrictPerm_deg w p) hv j).isLt,
    FinPerm.toPermAt_apply, restrictPerm_applyNat j.isLt, List.getD_eq_getElem w 0 j.isLt,
    List.getD_eq_getElem w 0 (List.idxOf_lt_length_of_mem hmem), List.getElem_idxOf]

private theorem restrictGroupRaw_spec {n : ℕ} {G : PermGroupGen} {w : List ℕ}
    (hG_deg : G.deg = n) (hG : G.Valid) (hnd : w.Nodup) (hlt : ∀ u ∈ w, u < n)
    (hW : StringIso.IsInvariant (G.toSubgroupAt hG_deg hG) {i : Fin n | i.val ∈ w}) :
    ∃ hraw : (restrictGroupRaw w G).Valid,
      (restrictGroupRaw w G).toSubgroupAt (restrictGroupRaw_deg w G) hraw =
        (StringIso.restrictHom hW (windowReindex hnd hlt)).range :=
  toSubgroupAt_map_eq_range hG_deg hG (StringIso.restrictHom hW (windowReindex hnd hlt))
    (restrictPerm w) fun g hg =>
      let hv := restrictPerm_valid hnd hlt ((hG g hg).1.trans hG_deg) (hG g hg).2 fun u hu => by
        have hm := hW.apply_mem (G.mem_toSubgroupAt_of_mem_gens hG_deg hG hg)
          (u := ⟨u, hlt u hu⟩) hu
        simpa only [Set.mem_ofPred_eq, FinPerm.toPermAt_apply] using hm
      ⟨rfl, hv, toPermAt_restrictPerm hnd hlt hW _ _ _ hv⟩

/-- `restrictGroupRaw w G` is valid whenever `w` is duplicate-free, `< n`, and `G`-invariant. -/
theorem restrictGroupRaw_valid {n : ℕ} {G : PermGroupGen} {w : List ℕ}
    (hG_deg : G.deg = n) (hG : G.Valid) (hnd : w.Nodup) (hlt : ∀ u ∈ w, u < n)
    (hW : StringIso.IsInvariant (G.toSubgroupAt hG_deg hG) {i : Fin n | i.val ∈ w}) :
    (restrictGroupRaw w G).Valid :=
  (restrictGroupRaw_spec hG_deg hG hnd hlt hW).1

/-- `restrictGroupRaw w G` generates `(StringIso.restrictHom hW (windowReindex hnd hlt)).range`. -/
theorem toSubgroupAt_restrictGroupRaw {n : ℕ} {G : PermGroupGen} {w : List ℕ}
    (hG_deg : G.deg = n) (hG : G.Valid) (hnd : w.Nodup) (hlt : ∀ u ∈ w, u < n)
    (hW : StringIso.IsInvariant (G.toSubgroupAt hG_deg hG) {i : Fin n | i.val ∈ w}) :
    (restrictGroupRaw w G).toSubgroupAt (restrictGroupRaw_deg w G)
        (restrictGroupRaw_valid hG_deg hG hnd hlt hW) =
      (StringIso.restrictHom hW (windowReindex hnd hlt)).range :=
  (restrictGroupRaw_spec hG_deg hG hnd hlt hW).2

/-- `restrictGroup w G` is valid whenever `w` is duplicate-free, `< n`, and `G`-invariant. -/
theorem restrictGroup_valid {n : ℕ} {G : PermGroupGen} {w : List ℕ}
    (hG_deg : G.deg = n) (hG : G.Valid) (hnd : w.Nodup) (hlt : ∀ u ∈ w, u < n)
    (hW : StringIso.IsInvariant (G.toSubgroupAt hG_deg hG) {i : Fin n | i.val ∈ w}) :
    (restrictGroup w G).Valid :=
  generate_valid (restrictGroupRaw_valid hG_deg hG hnd hlt hW)

/-- `restrictGroup w G` generates `(StringIso.restrictHom hW (windowReindex hnd hlt)).range`. -/
theorem toSubgroupAt_restrictGroup {n : ℕ} {G : PermGroupGen} {w : List ℕ}
    (hG_deg : G.deg = n) (hG : G.Valid) (hnd : w.Nodup) (hlt : ∀ u ∈ w, u < n)
    (hW : StringIso.IsInvariant (G.toSubgroupAt hG_deg hG) {i : Fin n | i.val ∈ w}) :
    (restrictGroup w G).toSubgroupAt (restrictGroup_deg w G)
        (restrictGroup_valid hG_deg hG hnd hlt hW) =
      (StringIso.restrictHom hW (windowReindex hnd hlt)).range :=
  (toSubgroupAt_generate (G := restrictGroupRaw w G) rfl
    (restrictGroupRaw_valid hG_deg hG hnd hlt hW)).trans
    (toSubgroupAt_restrictGroupRaw hG_deg hG hnd hlt hW)

/-! ### 7. Boundary, `S_3`, `A_4`, and non-member witnesses -/

/-- Degenerate `deg = 0` and `deg = 1` boundary witnesses covering all eight operations. -/
private example :
    let g0 : PermGroupGen := ⟨0, []⟩
    let g1 : PermGroupGen := ⟨1, []⟩
    (generate g0).gens.length = 0 ∧
      (generate g1).gens.length = 1 ∧
      (stabilizer g1 0).gens.length = 0 ∧
      (kernel g0 []).gens.length = 0 ∧
      (kernel g1 [0]).gens.length = 0 ∧
      mem g0 (FinPerm.id 0) = true ∧
      mem g1 (FinPerm.id 1) = true ∧
      (lift g0 [] (FinPerm.id 0)).img = [] ∧
      (lift g1 [0] (FinPerm.id 1)).img = [0] ∧
      orbits g0 [] = [] ∧
      (orbits g1 [0]).flatten.Perm [0] ∧
      (cosetReps g0 g0).length = 1 ∧
      (cosetReps g1 g1).length = 1 := by
  intro g0 g1
  have horb1 : (orbits g1 [0]).flatten.Perm [0] :=
    (orbits_spec (n := 1) (G := g1) rfl (fun _ h => absurd h List.not_mem_nil)
      (List.nodup_singleton 0) (fun u hu => List.mem_singleton.1 hu ▸ Nat.zero_lt_one)
      (StringIso.isInvariant_iff.2 fun g _ u _ =>
        List.mem_singleton.2 (Nat.lt_one_iff.1 (g u).isLt))).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, horb1, ?_, ?_⟩ <;>
    (simp only [generate, stabilizer, prefixStabilizer, kernel, mem, lift, cosetReps_eq_bounded,
      cosetRepsBounded_eq_iterate, buildTable, buildState_eq_iterate]; decide)

/-- Nontrivial `S_3` (`deg = 3`) witness: `memTable` (with non-member witness for `⟨(1 2)⟩`),
`strongGenSet` (size `3 ≤ 9`), `liftStep`, and bounded-index `cosetStep`
(`[S_3 : ⟨(1 2)⟩] = 3`). -/
private example :
    let swap01 : FinPerm := ⟨3, [1, 0, 2]⟩
    let swap12 : FinPerm := ⟨3, [0, 2, 1]⟩
    let cyc012 : FinPerm := ⟨3, [1, 2, 0]⟩
    let s3 : PermGroupGen := ⟨3, [swap01, swap12]⟩
    let k12 : PermGroupGen := ⟨3, [swap12]⟩
    let b3 := BaseOrder.standard 3
    let tS3 := ((buildStep b3)^[25] (buildInit b3 s3)).table
    let tK12 := ((buildStep b3)^[15] (buildInit b3 k12)).table
    memTable b3 tS3 cyc012 = true ∧
      memTable b3 tK12 swap12 = true ∧
      memTable b3 tK12 swap01 = false ∧
      (strongGenSet tS3 1).gens.length = 3 ∧
      (strongGenSet tS3 1).gens.length ≤ 3 ^ 2 ∧
      ((List.range 2).foldl (liftStep tS3 [0, 1] ⟨2, [1, 0]⟩) (FinPerm.id 3)).img = [1, 0, 2] ∧
      ((cosetStep b3 tK12 s3)^[3] (cosetInit 3)).reps.length = 3 ∧
      ((cosetStep b3 tK12 s3)^[3] (cosetInit 3)).queue = [] := by
  decide

/-- Nontrivial `A_4` (`deg = 4`, order 12) witness with exact membership and odd-permutation
non-member witness: `(0 1 2)` and `(0 1)(2 3)` drain the worklist in 51 steps to
`9 = 4 + 3 + 1 + 1 ≤ 16` table entries, accepting `(1 2 3)` and rejecting `(0 1)`. -/
private example :
    let cyc012 : FinPerm := ⟨4, [1, 2, 0, 3]⟩
    let dbl : FinPerm := ⟨4, [1, 0, 3, 2]⟩
    let cyc123 : FinPerm := ⟨4, [0, 2, 3, 1]⟩
    let swap01 : FinPerm := ⟨4, [1, 0, 2, 3]⟩
    let a4 : PermGroupGen := ⟨4, [cyc012, dbl]⟩
    let b4 := BaseOrder.standard 4
    let st := (buildStep b4)^[51] (buildInit b4 a4)
    st.pending = [] ∧
      st.table.entries.length = 9 ∧
      (strongGenSet st.table 0).gens.length ≤ 4 ^ 2 ∧
      memTable b4 st.table cyc123 = true ∧
      memTable b4 st.table swap01 = false := by
  decide

end Cslib.Algorithms.GraphIsomorphism.Babai.Sims
