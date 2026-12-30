/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash.Overflow
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash.PhysCommon

/-!
# Global Rehash: Gradual-Migration Invariants and Forest Framing

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, gradual global-rehash migration). Defines the pure Phase A and Phase B round
invariants and the `physSig` forest-and-overflow memory invariant supporting
`GlobalRehash.exists_migrateGlobal_phys`, together with their step-preservation,
two-bucket pool-capacity, `PrePassLvl1Mode`, and `coreView` framing lemmas.

## Main definitions

* `MgEnv`, `MgTree`, `MgOvf`, `mgH1d`, `MgEnv.gAlt`, `MgEnv.So`, `MgEnv.Ao`, `MgEnv.An`,
  `MgEnv.br`, `MgEnv.pX`, `MgEnv.rX`, `MgEnv.vD'`, `MgEnv.tV`, `MgEnv.valOf`, `MgEnv.budget`,
  `mgOvfSet`, `mgOldOvf`, `mgTot`: migration environment, per-root tree/overflow maps, and
  round-indexed value and total-count helpers.
* `MgPhaseBInv`, `MgPhaseAInv`: pure Phase B (also serving as the round-boundary invariant at
  `i = P.numNodes 1`) and Phase A invariants for gradual migration.
* `MgRootRep`, `MgForestRep`: per-root and full-forest `physSig` memory invariants coupling
  `RootSubtreeRep`, `NodeStoreSem`, `SharedRootPoolRep`, and `OverflowRep`.

## Main results

* `mg_pool_cap_of_sum`, `mg_tot_upd_tree`, `mg_Ao_bounds`: two-bucket root-pool capacity,
  total-count update, and old-root load lemmas.
* `mg_round_init`, `mg_round_to_phaseA`, `mg_phaseA_ovf_room`, `mg_phaseA_erase_bd`,
  `mg_phaseA_step_skip`, `mg_phaseA_step_push`, `mg_phaseA_trig_push`, `mg_phaseA_trig_skip`,
  `mg_phaseB_step_pop`, `mg_round_exit`: pure invariant transitions across all
  `2 ^ bridgeStepBits P` rounds.
* `mg_cond_iff`, `mg_del_mode`, `mg_ins_mode`: trigger-skip equivalence and `PrePassLvl1Mode`
  witnesses for Phase A delete and Phase B insert.
* `mg_forest_init`, `mg_forest_of_harvest`, `mg_forest_of_pool`, `mg_forest_of_rehash`,
  `mg_forest_next_rd`: `MgForestRep` initialization and framing across harvest, overflow pool,
  level-`1` rehash, and round advance.

## Implementation notes

* During Phase A of round `r`, a Feistel swap can temporarily place the same `PrimId 1` in both
  `ovf u₁` (for the arriving key) and `tree u₁` (for the not-yet-deleted departing key), so
  `MgPhaseAInv` keeps disjointness only between `tree u` restricted to `bridgeRound ≠ r` and
  `ovf u` restricted to `bridgeRound < r`; full disjointness is restored in `MgPhaseBInv` once
  all `P.numNodes 1` roots finish Phase A.
* Minor unfolding and read-back helpers `mg_tV_of_lt`, `mg_budget_le_cap`, and `mg_readRootCount_eq`
  are exported for `GlobalRehash.Migrate`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash

open Cslib.WordRAM (AddressSpaceStore)
open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Layout RootStorage
open SubtreeHarvest SubtreePrePass SubtreeRebuild SubtreeRehash SubtreeSample SubtreeSpace
open TreeSchedule.SeedAssignment (mem_activeAt_iff primSetAt_congr_ancestors)
open scoped BigOperators

/-! ## Section 1: Pure Migration Invariants -/

/-- One-slot headroom in the doubled root value pool from total tree-plus-overflow count `< cap`. -/
theorem mg_pool_cap_of_sum {P : TreeSchedule} {cnts : ℕ → ℕ}
    (tL ov : Fin (P.numNodes 1) → ℕ)
    (ht : ∀ u, cnts u.val + P.branchFactor 1 * P.nLow 2 = tL u)
    (ho : ∀ u, cnts (P.numNodes 1 + u.val) = ov u)
    (hsum : (∑ u, (tL u + ov u)) + 1 ≤ P.cap) :
    (∑ u ∈ Finset.range (2 * P.numNodes 1), cnts u) + 1 ≤ P.rootValPoolCap := by
  let u0 : Fin (P.numNodes 1) := ⟨0, P.numNodes_pos 1⟩
  let ov' := Function.update ov u0 (ov u0 + 1)
  have hov : ∑ u, ov' u = (∑ u, ov u) + 1 := by
    have hu := Finset.sum_update_of_mem (Finset.mem_univ u0) ov (ov u0 + 1)
    rw [Finset.sdiff_singleton_eq_erase] at hu
    have ha := Finset.add_sum_erase Finset.univ ov (Finset.mem_univ u0)
    dsimp only [ov']
    omega
  have hcons := bridge_two_bucket_pool_conservation tL ov'
    (fun u => by
      have := ht u
      omega)
    (by
      rw [Finset.sum_add_distrib, hov, ← Nat.add_assoc, ← Finset.sum_add_distrib]
      exact hsum)
  rw [Finset.sum_add_distrib, hov, ← Nat.add_assoc, ← Finset.sum_add_distrib] at hcons
  have hsplit : ∑ u ∈ Finset.range (2 * P.numNodes 1), cnts u =
      ∑ u : Fin (P.numNodes 1), ((tL u - P.branchFactor 1 * P.nLow 2) + ov u) := by
    rw [Nat.two_mul, Finset.sum_range_add,
      ← Fin.sum_univ_eq_sum_range cnts,
      ← Fin.sum_univ_eq_sum_range (fun i => cnts (P.numNodes 1 + i)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h1 := ht u
    have h2 := ho u
    omega
  omega

/-- Per-root level-`1` primitive-ID sets held in the active root subtrees. -/
abbrev MgTree (P : TreeSchedule) := Fin (P.numNodes 1) → Finset (P.PrimId 1)

/-- Per-root overflow stacks of `(PrimId 1, value)` entries. -/
abbrev MgOvf (P : TreeSchedule) := Fin (P.numNodes 1) → List (P.PrimId 1 × Fin P.valBound)

/-- Primitive-ID set stored in an overflow stack list. -/
abbrev mgOvfSet {P : TreeSchedule} (l : List (P.PrimId 1 × Fin P.valBound)) :
    Finset (P.PrimId 1) := (l.map Prod.fst).toFinset

/-- Total count of keys across all level-`1` root subtrees and overflow stacks. -/
abbrev mgTot {P : TreeSchedule} (tree : MgTree P) (ovf : MgOvf P) : ℕ :=
  ∑ u, ((tree u).card + (ovf u).length)

/-- Updating one root's tree set changes `mgTot` by the cardinality difference. -/
theorem mg_tot_upd_tree {P : TreeSchedule} (tree : MgTree P) (ovf : MgOvf P)
    (u : Fin (P.numNodes 1)) (A' : Finset (P.PrimId 1)) :
    mgTot (Function.update tree u A') ovf + (tree u).card = mgTot tree ovf + A'.card := by
  dsimp only [mgTot]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun v _ =>
      Function.apply_update (fun _ (s : Finset (P.PrimId 1)) => s.card) tree u A' v,
    Finset.sum_update_of_mem (Finset.mem_univ u), Finset.sdiff_singleton_eq_erase]
  have ha := Finset.add_sum_erase Finset.univ (fun v => (tree v).card) (Finset.mem_univ u)
  omega

private theorem mi_tot_upd_ovf {P : TreeSchedule} (tree : MgTree P) (ovf : MgOvf P)
    (u : Fin (P.numNodes 1)) (l' : List (P.PrimId 1 × Fin P.valBound)) :
    mgTot tree (Function.update ovf u l') + (ovf u).length = mgTot tree ovf + l'.length := by
  dsimp only [mgTot]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun v _ =>
      Function.apply_update (fun _ (l : List (P.PrimId 1 × Fin P.valBound)) => l.length)
        ovf u l' v,
    Finset.sum_update_of_mem (Finset.mem_univ u), Finset.sdiff_singleton_eq_erase]
  have ha := Finset.add_sum_erase Finset.univ (fun v => (ovf v).length) (Finset.mem_univ u)
  omega

private theorem mi_ovfSet_card {P : TreeSchedule} {l : List (P.PrimId 1 × Fin P.valBound)}
    (hnd : (l.map Prod.fst).Nodup) : (mgOvfSet l).card = l.length := by
  rw [List.toFinset_card_of_nodup hnd, List.length_map]

private theorem mi_ovfSet_append {P : TreeSchedule} (l : List (P.PrimId 1 × Fin P.valBound))
    (pv : P.PrimId 1 × Fin P.valBound) : mgOvfSet (l ++ [pv]) = insert pv.1 (mgOvfSet l) := by
  simp only [mgOvfSet, List.map_append, List.map_cons, List.map_nil, List.toFinset_append,
    List.toFinset_cons, List.toFinset_nil, Finset.union_insert, Finset.union_empty]

section PureInv

variable {U V n R p_min q_min p_max q_max : ℕ}
  {h : ValidRegime U V n R p_min q_min p_max q_max}

/-- Shorthand for `1 ≤ (canonicalSchedule h).depth`. -/
abbrev mgH1d (h : ValidRegime U V n R p_min q_min p_max q_max) :
    1 ≤ (canonicalSchedule h).depth := Nat.one_le_of_lt (canonicalSchedule h).two_le_depth

/-- Fixed parameters and goodness certificates for one gradual-migration execution. -/
structure MgEnv (h : ValidRegime U V n R p_min q_min p_max q_max) where
  /-- Sampling and trigger context. -/
  c : GlobalSampleCtx h
  /-- Candidate inserted value (`< V` in insert mode). -/
  insVal : ℕ
  /-- Post-trigger padded dictionary. -/
  d' : (canonicalSchedule h).PaddedDict
  /-- Dictionary-update contract relating `c`, `insVal`, and `d'`. -/
  hd' : GlobalRehashDictMode c insVal d'
  /-- Sampled alternate level-`0` hash seed. -/
  s0' : (canonicalSchedule h).NodeSeed 0
  /-- Sampled bridge-router seed. -/
  θ : BridgeSeed (canonicalSchedule h) (bridgeStepBits (canonicalSchedule h))
  /-- `s0'` is good on the post-trigger level-`0` primitive set. -/
  top_good : (canonicalSchedule h).IsGoodNodeSeed 0 s0' (primSetZero (canonicalSchedule h) c.S')
  /-- `θ` is a good bridge seed between the old and new level-`1` primitive-ID families. -/
  br_good :
    let P := canonicalSchedule h
    let h1d := Nat.one_le_of_lt P.two_le_depth
    IsGoodBridgeSeed P (bridgeStepBits P) θ
      (fun u => c.st.seeds.primSetAt (P.paddedDom c.d) 1 h1d u)
      (fun u => (replaceSeedRow c.st.seeds 0 (fun _ => s0')).primSetAt c.S' 1 h1d u)

/-- Seed assignment replacing `E.c.st.seeds`'s level-`0` row with `E.s0'`. -/
noncomputable abbrev MgEnv.gAlt (E : MgEnv h) : (canonicalSchedule h).SeedAssignment :=
  replaceSeedRow E.c.st.seeds 0 (fun _ => E.s0')

/-- Pre-trigger padded key domain `P.paddedDom E.c.d`. -/
abbrev MgEnv.So (E : MgEnv h) : Finset (Fin (canonicalSchedule h).paddedUniv) :=
  (canonicalSchedule h).paddedDom E.c.d

/-- Old level-`1` primitive-ID set at root `u` under `E.c.st.seeds`. -/
noncomputable abbrev MgEnv.Ao (E : MgEnv h) (u : Fin ((canonicalSchedule h).numNodes 1)) :
    Finset ((canonicalSchedule h).PrimId 1) :=
  E.c.st.seeds.primSetAt E.So 1 (mgH1d h) u

/-- New level-`1` primitive-ID set at root `u` under `E.gAlt`. -/
noncomputable abbrev MgEnv.An (E : MgEnv h) (u : Fin ((canonicalSchedule h).numNodes 1)) :
    Finset ((canonicalSchedule h).PrimId 1) :=
  E.gAlt.primSetAt E.c.S' 1 (mgH1d h) u

/-- Bridge-round index of a level-`1` primitive ID under `E.θ`. -/
noncomputable abbrev MgEnv.br (E : MgEnv h) (p : (canonicalSchedule h).PrimId 1) : ℕ :=
  (bridgeRound (canonicalSchedule h) (bridgeStepBits (canonicalSchedule h)) E.θ p).val

/-- Level-`1` primitive ID of the trigger key `E.c.x`. -/
abbrev MgEnv.pX (E : MgEnv h) : (canonicalSchedule h).PrimId 1 :=
  prim1OfPaddedKey (canonicalSchedule h) E.c.x

/-- Bridge-round index of the trigger key `E.c.x`. -/
noncomputable abbrev MgEnv.rX (E : MgEnv h) : ℕ := E.br E.pX

private abbrev miVD (E : MgEnv h) (y : Fin (canonicalSchedule h).paddedUniv) :
    Fin (canonicalSchedule h).valBound := (E.c.d y).getD ⟨0, (canonicalSchedule h).val_pos⟩

/-- Totalized post-trigger dictionary value map. -/
abbrev MgEnv.vD' (E : MgEnv h) (y : Fin (canonicalSchedule h).paddedUniv) :
    Fin (canonicalSchedule h).valBound := (E.d' y).getD ⟨0, (canonicalSchedule h).val_pos⟩

/-- Value assigned to primitive ID `p` at root `u` in round `rd` (new if `E.br p < rd`, else
old). -/
noncomputable def MgEnv.tV (E : MgEnv h) (rd : ℕ)
    (u : Fin ((canonicalSchedule h).numNodes 1)) (p : (canonicalSchedule h).PrimId 1) :
    Fin (canonicalSchedule h).valBound :=
  if E.br p < rd then E.vD' (liftPrimOne E.gAlt u p) else miVD E (liftPrimOne E.c.st.seeds u p)

/-- Round-`rd` value map on padded keys at root `u`. -/
noncomputable abbrev MgEnv.valOf (E : MgEnv h) (rd : ℕ)
    (u : Fin ((canonicalSchedule h).numNodes 1)) (y : Fin (canonicalSchedule h).paddedUniv) :
    Fin (canonicalSchedule h).valBound :=
  E.tV rd u (prim1OfPaddedKey (canonicalSchedule h) y)

/-- Total-key budget at round `rd`: `cap - 1` before an insert trigger is pushed, else `cap`. -/
noncomputable def MgEnv.budget (E : MgEnv h) (rd : ℕ) : ℕ :=
  if E.c.opMode = 1 ∧ rd ≤ E.rX then (canonicalSchedule h).cap - 1 else (canonicalSchedule h).cap

/-- Overflow-stack primitive IDs originating from rounds strictly before `rd`. -/
noncomputable abbrev mgOldOvf (E : MgEnv h) (rd : ℕ)
    (l : List ((canonicalSchedule h).PrimId 1 × Fin (canonicalSchedule h).valBound)) :
    Finset ((canonicalSchedule h).PrimId 1) :=
  (mgOvfSet l).filter fun p => E.br p < rd

/-- Once `E.br p < rd`, `E.tV rd u p` returns the post-trigger value under `E.gAlt`. -/
theorem mg_tV_of_lt (E : MgEnv h) {rd : ℕ} (u : Fin ((canonicalSchedule h).numNodes 1))
    {p : (canonicalSchedule h).PrimId 1} (hlt : E.br p < rd) :
    E.tV rd u p = E.vD' (liftPrimOne E.gAlt u p) :=
  ite_eq_left hlt

/-- Every old level-`1` primitive-ID set `E.Ao u` lies in `[nLow 1, nHigh 1]`. -/
theorem mg_Ao_bounds (E : MgEnv h) (u : Fin ((canonicalSchedule h).numNodes 1)) :
    (canonicalSchedule h).nLow 1 ≤ (E.Ao u).card ∧
      (E.Ao u).card ≤ (canonicalSchedule h).nHigh 1 := by
  dsimp only [MgEnv.Ao]
  rw [card_primSetAt_one_eq]
  exact E.c.st.seeds.load_bounds_of_allGoodSeeds E.c.wf_pad.goodSeeds (mgH1d h) u

private theorem mi_An_bounds (E : MgEnv h) (u : Fin ((canonicalSchedule h).numNodes 1)) :
    (canonicalSchedule h).nLow 1 ≤ (E.An u).card ∧
      (E.An u).card ≤ (canonicalSchedule h).nHigh 1 := by
  dsimp only [MgEnv.An]
  rw [card_primSetAt_one_eq]
  refine card_activeAt_one_bounds_of_good ?_ u
  dsimp only [MgEnv.gAlt]
  rw [replaceSeedRow_seed_self]
  exact E.top_good

/-- The round-`rd` total-key budget never exceeds `P.cap`. -/
theorem mg_budget_le_cap (E : MgEnv h) (rd : ℕ) :
    E.budget rd ≤ (canonicalSchedule h).cap := by
  dsimp only [MgEnv.budget]
  split_ifs <;> omega

/-- Pure Phase B invariant after draining roots `< i` at bridge step `rd` (also the round-boundary
invariant when `i = P.numNodes 1`). -/
structure MgPhaseBInv (E : MgEnv h) (rd i : ℕ)
    (tree : MgTree (canonicalSchedule h)) (ovf : MgOvf (canonicalSchedule h)) : Prop where
  /-- Each overflow stack has distinct primitive IDs. -/
  nodup : ∀ u, ((ovf u).map Prod.fst).Nodup
  /-- Every overflow entry came from a round strictly below `rd`. -/
  ovf_lt : ∀ u p, p ∈ mgOvfSet (ovf u) → E.br p < rd
  /-- Each root's tree set and overflow stack are disjoint. -/
  disj : ∀ u, Disjoint (tree u) (mgOvfSet (ovf u))
  /-- Each root's tree-plus-overflow union equals `curBridgeSet` at step `rd`. -/
  union_eq : ∀ u, tree u ∪ mgOvfSet (ovf u) =
    curBridgeSet (canonicalSchedule h) (bridgeStepBits (canonicalSchedule h)) E.θ E.Ao E.An u rd
  /-- Every root `< i` is either drained or filled to `nHigh 1`. -/
  drained : ∀ u, u.val < i → ovf u = [] ∨ (tree u).card = (canonicalSchedule h).nHigh 1
  /-- Every root's tree load lies in `[nLow 1 - 2 * delta 1, nHigh 1]`. -/
  tree_bd : ∀ u,
    (canonicalSchedule h).nLow 1 - 2 * (canonicalSchedule h).delta 1 ≤ (tree u).card ∧
    (tree u).card ≤ (canonicalSchedule h).nHigh 1
  /-- Total tree-plus-overflow count stays within `E.budget rd`. -/
  tot_le : mgTot tree ovf ≤ E.budget rd
  /-- Every overflow entry carries its post-trigger value under `E.gAlt`. -/
  ovf_val : ∀ u pv, pv ∈ ovf u → pv.2 = E.vD' (liftPrimOne E.gAlt u pv.1)

/-- Pure Phase A invariant after clearing round-`rd` departures from roots `< i`. -/
structure MgPhaseAInv (E : MgEnv h) (rd i : ℕ)
    (tree : MgTree (canonicalSchedule h)) (ovf : MgOvf (canonicalSchedule h)) : Prop where
  /-- Each overflow stack has distinct primitive IDs. -/
  nodup : ∀ u, ((ovf u).map Prod.fst).Nodup
  /-- Non-round-`rd` tree entries are disjoint from pre-round-`rd` overflow entries. -/
  disj_old : ∀ u, Disjoint ((tree u).filter fun p => E.br p ≠ rd) (mgOldOvf E rd (ovf u))
  /-- Non-round-`rd` tree plus pre-round-`rd` overflow equals `curBridgeSet \ roundSlice Ao`. -/
  union_old : ∀ u, (tree u).filter (fun p => E.br p ≠ rd) ∪ mgOldOvf E rd (ovf u) =
    curBridgeSet (canonicalSchedule h) (bridgeStepBits (canonicalSchedule h)) E.θ E.Ao E.An u rd \
      roundSlice (canonicalSchedule h) (bridgeStepBits (canonicalSchedule h)) E.θ (E.Ao u) rd
  /-- Pre-round-`rd` overflow size is at most `2 * (delta 1 / 4)`. -/
  old_le : ∀ u, (mgOldOvf E rd (ovf u)).card ≤ 2 * ((canonicalSchedule h).delta 1 / 4)
  /-- Remaining round-`rd` tree entries belong to `roundSlice Ao`. -/
  dep_sub : ∀ u, roundSlice (canonicalSchedule h) (bridgeStepBits (canonicalSchedule h)) E.θ
      (tree u) rd ⊆
    roundSlice (canonicalSchedule h) (bridgeStepBits (canonicalSchedule h)) E.θ (E.Ao u) rd
  /-- Every root `< i` has no remaining round-`rd` tree entries. -/
  dep_done : ∀ u, u.val < i →
    roundSlice (canonicalSchedule h) (bridgeStepBits (canonicalSchedule h)) E.θ (tree u) rd = ∅
  /-- Every overflow entry comes from a round `≤ rd`. -/
  ovf_le : ∀ u p, p ∈ mgOvfSet (ovf u) → E.br p ≤ rd
  /-- Round-`rd` overflow entries are precisely the already-evicted surviving `E.An` arrivals. -/
  arr_iff : ∀ v p, p ∈ roundSlice (canonicalSchedule h) (bridgeStepBits (canonicalSchedule h)) E.θ
      (mgOvfSet (ovf v)) rd ↔
    p ∈ roundSlice (canonicalSchedule h) (bridgeStepBits (canonicalSchedule h)) E.θ (E.An v) rd ∧
      liftPrimOne E.gAlt v p ∈ E.So ∧
      p ∉ tree (E.c.st.seeds.nodeAt 1 (mgH1d h) (liftPrimOne E.gAlt v p))
  /-- Every root's tree load lies in `[nLow 1 - 2 * delta 1, nHigh 1]`. -/
  tree_bd : ∀ u,
    (canonicalSchedule h).nLow 1 - 2 * (canonicalSchedule h).delta 1 ≤ (tree u).card ∧
    (tree u).card ≤ (canonicalSchedule h).nHigh 1
  /-- Total tree-plus-overflow count stays within `E.budget rd`. -/
  tot_le : mgTot tree ovf ≤ E.budget rd
  /-- Every overflow entry carries its post-trigger value under `E.gAlt`. -/
  ovf_val : ∀ u pv, pv ∈ ovf u → pv.2 = E.vD' (liftPrimOne E.gAlt u pv.1)

/-- Initial round-`0` boundary invariant on `E.Ao` with empty overflow stacks. -/
theorem mg_round_init (E : MgEnv h) :
    MgPhaseBInv E 0 ((canonicalSchedule h).numNodes 1) E.Ao (fun _ => []) := by
  have hSo_le : E.So.card ≤ E.budget 0 := by
    dsimp only [MgEnv.budget]
    rcases E.c.trigger with ⟨hop, hxn, hS', hhi⟩ | ⟨hop, _, _, _⟩
    · rw [ite_eq_left ⟨hop, Nat.zero_le _⟩]
      rw [hS', Finset.card_insert_of_notMem hxn] at hhi
      exact Nat.le_sub_one_of_lt hhi
    · rw [ite_eq_right fun hc => by omega]
      obtain ⟨_, hhi⟩ := E.c.wf_pad.goodSeeds.1
      exact hhi
  refine ⟨fun _ => List.nodup_nil, fun _ _ hp => by simp only [mgOvfSet, List.map_nil,
      List.toFinset_nil, Finset.notMem_empty] at hp,
    fun _ => Finset.disjoint_empty_right _,
    fun u => by simp only [mgOvfSet, List.map_nil, List.toFinset_nil, Finset.union_empty,
      curBridgeSet_zero],
    fun _ _ => Or.inl rfl,
    fun u => ⟨(Nat.sub_le _ _).trans (mg_Ao_bounds E u).1, (mg_Ao_bounds E u).2⟩, ?_,
    fun _ _ hp => absurd hp List.not_mem_nil⟩
  have hsum := sum_card_curBridgeSet_le (bridgeStepBits (canonicalSchedule h)) E.θ
    E.c.st.seeds E.c.st.seeds E.So E.So 0
  simp only [curBridgeSet_zero, Finset.union_self] at hsum
  simpa only [mgTot, List.length_nil, Nat.add_zero] using hsum.trans hSo_le

/-- Enter Phase A of round `rd` from the completed round-`rd` boundary invariant. -/
theorem mg_round_to_phaseA {E : MgEnv h} {rd : ℕ} {tree ovf}
    (hrd : rd ≤ 2 ^ bridgeStepBits (canonicalSchedule h))
    (hI : MgPhaseBInv E rd ((canonicalSchedule h).numNodes 1) tree ovf) :
    MgPhaseAInv E rd 0 tree ovf := by
  let P := canonicalSchedule h
  have hold_eq (u : Fin (P.numNodes 1)) : mgOldOvf E rd (ovf u) = mgOvfSet (ovf u) :=
    Finset.filter_true_of_mem fun p hp => hI.ovf_lt u p hp
  refine ⟨hI.nodup, fun u => by
      rw [hold_eq u]
      exact (hI.disj u).mono_left (Finset.filter_subset _ _),
    fun u => ?_, fun u => ?_, fun u p hp => ?_, fun _ hu => absurd hu (Nat.not_lt_zero _),
    fun u p hp => (hI.ovf_lt u p hp).le, fun v p => ?_, hI.tree_bd, hI.tot_le, hI.ovf_val⟩
  · rw [hold_eq u]
    ext p
    have hu := Finset.ext_iff.mp (hI.union_eq u) p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, roundSlice,
      curBridgeSet] at hu ⊢
    constructor
    · rintro (⟨ht, hne⟩ | ho)
      · exact ⟨hu.mp (Or.inl ht), fun ⟨_, he⟩ => hne he⟩
      · exact ⟨hu.mp (Or.inr ho), fun ⟨_, he⟩ => Nat.ne_of_lt (hI.ovf_lt u p ho) he⟩
    · rintro ⟨hc, hnr⟩
      have hne : E.br p ≠ rd := fun he => hc.elim
        (fun ⟨hA, _⟩ => hnr ⟨hA, he⟩) (fun ⟨_, hlt⟩ => Nat.ne_of_lt hlt he)
      exact (hu.mpr hc).elim (fun ht => Or.inl ⟨ht, hne⟩) Or.inr
  · rw [hold_eq u, mi_ovfSet_card (hI.nodup u)]
    rcases hI.drained u u.isLt with hnil | hfull
    · simp only [hnil, List.length_nil, Nat.zero_le]
    · have hcb := (card_curBridgeSet_bounds (Ao := E.Ao) (An := E.An) u
        (E.br_good u).1 (E.br_good u).2 (mg_Ao_bounds E u) (mi_An_bounds E u) hrd).2
      have hcu : (tree u).card + (ovf u).length =
          (curBridgeSet P (bridgeStepBits P) E.θ E.Ao E.An u rd).card := by
        rw [← hI.union_eq u, Finset.card_union_of_disjoint (hI.disj u),
          mi_ovfSet_card (hI.nodup u)]
      dsimp only [P] at hcu
      omega
  · obtain ⟨ht, hbr⟩ := Finset.mem_filter.mp hp
    have hc := Eq.mp (congrArg (p ∈ ·) (hI.union_eq u)) (Finset.mem_union_left _ ht)
    simp only [curBridgeSet, Finset.mem_union, Finset.mem_filter] at hc
    exact Finset.mem_filter.mpr ⟨hc.elim And.left fun ⟨_, hlt⟩ =>
      absurd hbr (Nat.ne_of_lt hlt), hbr⟩
  · constructor
    · intro hp
      obtain ⟨ho, hbr⟩ := Finset.mem_filter.mp hp
      exact absurd hbr (Nat.ne_of_lt (hI.ovf_lt v p ho))
    · rintro ⟨hpA, hyS, hnt⟩
      have hbr := (Finset.mem_filter.mp hpA).2
      let y := liftPrimOne E.gAlt v p
      let u0 := E.c.st.seeds.nodeAt 1 (mgH1d h) y
      have hpAo : p ∈ E.Ao u0 := (grMem_primSetAt_one_iff _ _ _ _ _).mpr (by
        have hly := liftPrimOne_prim1OfPaddedKey E.c.st.seeds (mgH1d h) (rfl : _ = u0)
        rw [grPrim1_lift] at hly
        rwa [hly])
      have hc : p ∈ curBridgeSet P (bridgeStepBits P) E.θ E.Ao E.An u0 rd :=
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpAo, hbr.ge⟩)
      rcases Finset.mem_union.mp (Eq.mpr (congrArg (p ∈ ·) (hI.union_eq u0)) hc) with ht | ho
      · exact absurd ht hnt
      · exact absurd hbr (Nat.ne_of_lt (hI.ovf_lt u0 p ho))

/-- Every overflow stack has strict room below `2 * delta 1` throughout Phase A. -/
theorem mg_phaseA_ovf_room {E : MgEnv h} {rd i : ℕ} {tree ovf}
    (hrd : rd < 2 ^ bridgeStepBits (canonicalSchedule h))
    (hI : MgPhaseAInv E rd i tree ovf) (v : Fin ((canonicalSchedule h).numNodes 1)) :
    (ovf v).length < 2 * (canonicalSchedule h).delta 1 := by
  let P := canonicalSchedule h
  have hsub : mgOvfSet (ovf v) ⊆
      mgOldOvf E rd (ovf v) ∪ roundSlice P (bridgeStepBits P) E.θ (E.An v) rd := by
    intro p hp
    rcases Nat.lt_or_eq_of_le (hI.ovf_le v p hp) with hlt | heq
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hlt⟩)
    · exact Finset.mem_union_right _ ((hI.arr_iff v p).mp (Finset.mem_filter.mpr ⟨hp, heq⟩)).1
  have hc := (mi_ovfSet_card (hI.nodup v)).symm.trans_le
    ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
  have hold := hI.old_le v
  have hrs := card_roundSlice_lt_delta (A := E.An v) (E.br_good v).2
    ((mi_An_bounds E v).2.trans_lt (canonical_nHigh_one_lt_quarter_delta_mul_steps h)) hrd
  dsimp only [P] at hc
  omega

/-- Deleting a round-`rd` key from `tree u₁` keeps its load in `[nLow 1 - 2 * delta 1, nHigh 1]`. -/
theorem mg_phaseA_erase_bd {E : MgEnv h} {rd i : ℕ} {tree ovf}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)} {p : (canonicalSchedule h).PrimId 1}
    (hrd : rd < 2 ^ bridgeStepBits (canonicalSchedule h))
    (hI : MgPhaseAInv E rd i tree ovf) (hbr : E.br p = rd) :
    (canonicalSchedule h).nLow 1 - 2 * (canonicalSchedule h).delta 1 ≤
      ((tree u₁).erase p).card ∧ ((tree u₁).erase p).card ≤ (canonicalSchedule h).nHigh 1 := by
  have hsub : (tree u₁).filter (fun q => E.br q ≠ rd) ⊆ (tree u₁).erase p := fun q hq => by
    obtain ⟨ht, hne⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_erase.mpr ⟨fun he => hne ((congrArg E.br he).trans hbr), ht⟩
  have hcu : ((tree u₁).filter fun q => E.br q ≠ rd).card + (mgOldOvf E rd (ovf u₁)).card =
      (curBridgeSet (canonicalSchedule h) (bridgeStepBits (canonicalSchedule h)) E.θ E.Ao E.An
          u₁ rd \
        roundSlice (canonicalSchedule h) (bridgeStepBits (canonicalSchedule h)) E.θ
          (E.Ao u₁) rd).card := by
    rw [← hI.union_old u₁, Finset.card_union_of_disjoint (hI.disj_old u₁)]
  have hge := card_curBridgeSet_sdiff_dep_ge (Ao := E.Ao) (An := E.An)
    (((canonicalSchedule h).nLow_le_nHigh 1).trans
      (canonical_nHigh_one_lt_quarter_delta_mul_steps h).le) u₁
    (E.br_good u₁).1 (E.br_good u₁).2 (mg_Ao_bounds E u₁).1 (mi_An_bounds E u₁).1 hrd
  have hold := hI.old_le u₁
  have hle := Finset.card_le_card hsub
  exact ⟨by omega, (Finset.card_le_card (Finset.erase_subset _ _)).trans (hI.tree_bd u₁).2⟩

private theorem mi_filter_ne_erase {E : MgEnv h} {rd : ℕ}
    {tree : MgTree (canonicalSchedule h)} {u₁ u : Fin ((canonicalSchedule h).numNodes 1)}
    {p : (canonicalSchedule h).PrimId 1} (hbr : E.br p = rd) :
    (Function.update tree u₁ ((tree u₁).erase p) u).filter (fun q => E.br q ≠ rd) =
      (tree u).filter (fun q => E.br q ≠ rd) :=
  (Function.forall_update_iff tree (a := u₁) (b := (tree u₁).erase p)
    (fun w A => A.filter (fun q => E.br q ≠ rd) = (tree w).filter fun q => E.br q ≠ rd)).mpr
    ⟨by
      ext q
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, ht⟩, hn⟩ => ⟨ht, hn⟩,
        fun ⟨ht, hn⟩ => ⟨⟨fun he => hn ((congrArg E.br he).trans hbr), ht⟩, hn⟩⟩,
     fun _ _ => rfl⟩ u

private theorem mi_ovf_push_props {E : MgEnv h} {rd i : ℕ} {tree ovf}
    {v : Fin ((canonicalSchedule h).numNodes 1)}
    {pv : (canonicalSchedule h).PrimId 1 × Fin (canonicalSchedule h).valBound}
    (hI : MgPhaseAInv E rd i tree ovf) (hnm : pv.1 ∉ mgOvfSet (ovf v))
    (hbr : E.br pv.1 = rd) (hval : pv.2 = E.vD' (liftPrimOne E.gAlt v pv.1)) :
    let ovf' := Function.update ovf v (ovf v ++ [pv])
    (∀ u, ((ovf' u).map Prod.fst).Nodup) ∧
    (∀ u, mgOldOvf E rd (ovf' u) = mgOldOvf E rd (ovf u)) ∧
    (∀ u q, q ∈ mgOvfSet (ovf' u) → E.br q ≤ rd) ∧
    (∀ u q, q ∈ ovf' u → q.2 = E.vD' (liftPrimOne E.gAlt u q.1)) :=
  ⟨(Function.forall_update_iff ovf (a := v) (b := ovf v ++ [pv])
      (fun _ l => (l.map Prod.fst).Nodup)).mpr
      ⟨by
        rw [List.map_append, List.map_cons, List.map_nil, ← List.concat_eq_append,
          List.nodup_concat]
        exact ⟨mt List.mem_toFinset.mpr hnm, hI.nodup v⟩, fun u _ => hI.nodup u⟩,
    (Function.forall_update_iff ovf (a := v) (b := ovf v ++ [pv])
      (fun u l => mgOldOvf E rd l = mgOldOvf E rd (ovf u))).mpr
      ⟨by
        dsimp only [mgOldOvf]
        rw [mi_ovfSet_append, Finset.filter_insert, ite_eq_right (by omega)],
       fun _ _ => rfl⟩,
    (Function.forall_update_iff ovf (a := v) (b := ovf v ++ [pv])
      (fun _ l => ∀ q ∈ mgOvfSet l, E.br q ≤ rd)).mpr
      ⟨fun q hq => by
        rw [mi_ovfSet_append, Finset.mem_insert] at hq
        exact hq.elim (fun he => ((congrArg E.br he).trans hbr).le) (hI.ovf_le v q),
       fun u _ => hI.ovf_le u⟩,
    (Function.forall_update_iff ovf (a := v) (b := ovf v ++ [pv])
      (fun u l => ∀ q ∈ l, q.2 = E.vD' (liftPrimOne E.gAlt u q.1))).mpr
      ⟨fun q hq => by
        rw [List.mem_append, List.mem_singleton] at hq
        exact hq.elim (hI.ovf_val v q) fun he => by
          rw [he]
          exact hval,
       fun u _ => hI.ovf_val u⟩⟩

private theorem mi_phaseA_lift_eq_iff (E : MgEnv h)
    {u₁ w : Fin ((canonicalSchedule h).numNodes 1)} {p q : (canonicalSchedule h).PrimId 1} :
    (E.c.st.seeds.nodeAt 1 (mgH1d h) (liftPrimOne E.gAlt w q) = u₁ ∧ q = p) ↔
      liftPrimOne E.gAlt w q = liftPrimOne E.c.st.seeds u₁ p := by
  constructor
  · rintro ⟨hn, rfl⟩
    have hl := liftPrimOne_prim1OfPaddedKey E.c.st.seeds (mgH1d h) hn
    rw [grPrim1_lift] at hl
    exact hl.symm
  · intro he
    have hc := primCoordAt_one_liftPrimOne E.c.st.seeds (mgH1d h) u₁ p
    exact ⟨(congrArg (E.c.st.seeds.nodeAt 1 (mgH1d h)) he).trans (congrArg Prod.fst hc),
      (grPrim1_lift E.gAlt w q).symm.trans
        ((congrArg (prim1OfPaddedKey _) he).trans (grPrim1_lift E.c.st.seeds u₁ p))⟩

private theorem mi_phaseA_erase_props {E : MgEnv h} {rd : ℕ} {tree ovf}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)} {p : (canonicalSchedule h).PrimId 1}
    (hrd : rd < 2 ^ bridgeStepBits (canonicalSchedule h))
    (hI : MgPhaseAInv E rd u₁.val tree ovf) (hbr : E.br p = rd) :
    let P := canonicalSchedule h
    let tree' := Function.update tree u₁ ((tree u₁).erase p)
    (∀ u, roundSlice P (bridgeStepBits P) E.θ (tree' u) rd ⊆
      roundSlice P (bridgeStepBits P) E.θ (E.Ao u) rd) ∧
    (∀ u, u.val < u₁.val → roundSlice P (bridgeStepBits P) E.θ (tree' u) rd = ∅) ∧
    (∀ u, P.nLow 1 - 2 * P.delta 1 ≤ (tree' u).card ∧ (tree' u).card ≤ P.nHigh 1) :=
  ⟨(Function.forall_update_iff tree (a := u₁) (b := (tree u₁).erase p)
      (fun u A => roundSlice (canonicalSchedule h) (bridgeStepBits (canonicalSchedule h))
          E.θ A rd ⊆
        roundSlice (canonicalSchedule h) (bridgeStepBits (canonicalSchedule h))
          E.θ (E.Ao u) rd)).mpr
      ⟨(Finset.filter_subset_filter _ (Finset.erase_subset _ _)).trans (hI.dep_sub u₁),
       fun u _ => hI.dep_sub u⟩,
    fun u hu => by
      rw [Function.update_of_ne (fun he => Nat.ne_of_lt hu (congrArg Fin.val he))]
      exact hI.dep_done u hu,
    (Function.forall_update_iff tree (a := u₁) (b := (tree u₁).erase p)
      (fun _ A => (canonicalSchedule h).nLow 1 - 2 * (canonicalSchedule h).delta 1 ≤ A.card ∧
        A.card ≤ (canonicalSchedule h).nHigh 1)).mpr
      ⟨mg_phaseA_erase_bd hrd hI hbr, fun u _ => hI.tree_bd u⟩⟩

/-- Phase A step when the evicted round-`rd` key is the delete trigger (not pushed to overflow). -/
theorem mg_phaseA_step_skip {E : MgEnv h} {rd : ℕ} {tree ovf}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)} {p : (canonicalSchedule h).PrimId 1}
    (hrd : rd < 2 ^ bridgeStepBits (canonicalSchedule h))
    (hI : MgPhaseAInv E rd u₁.val tree ovf) (hbr : E.br p = rd)
    (hop : E.c.opMode = 2) (hyx : liftPrimOne E.c.st.seeds u₁ p = E.c.x) :
    MgPhaseAInv E rd u₁.val (Function.update tree u₁ ((tree u₁).erase p)) ovf := by
  have hx_not : E.c.x ∉ E.c.S' := by
    rcases E.c.trigger with ⟨h1, _, _, _⟩ | ⟨_, _, hS', _⟩
    · omega
    · rw [hS']
      exact Finset.notMem_erase _ _
  obtain ⟨hdsub, hddone, htbd⟩ := mi_phaseA_erase_props hrd hI hbr
  have hce : ((tree u₁).erase p).card ≤ (tree u₁).card := Finset.card_erase_le
  have htot := mg_tot_upd_tree tree ovf u₁ ((tree u₁).erase p)
  have htle := hI.tot_le
  refine ⟨hI.nodup,
    fun u => by
      rw [mi_filter_ne_erase hbr]
      exact hI.disj_old u,
    fun u => by
      rw [mi_filter_ne_erase hbr]
      exact hI.union_old u,
    hI.old_le, hdsub, hddone, hI.ovf_le, fun w q => ?_, htbd, by omega, hI.ovf_val⟩
  rw [hI.arr_iff w q]
  refine and_congr_right fun hqA => and_congr_right fun _ => not_congr ?_
  by_cases hn : E.c.st.seeds.nodeAt 1 (mgH1d h) (liftPrimOne E.gAlt w q) = u₁
  · rw [hn, Function.update_self, Finset.mem_erase]
    have hqp : q ≠ p := fun he => hx_not (Eq.mp (congrArg (· ∈ E.c.S')
      (((mi_phaseA_lift_eq_iff E).mp ⟨hn, he⟩).trans hyx))
      ((grMem_primSetAt_one_iff _ _ _ _ _).mp (Finset.mem_filter.mp hqA).1))
    exact ⟨fun ht => ⟨hqp, ht⟩, And.right⟩
  · rw [Function.update_of_ne hn]

private theorem mi_phaseA_push_arr {E : MgEnv h} {rd : ℕ} {tree ovf}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)} {p : (canonicalSchedule h).PrimId 1}
    {val : Fin (canonicalSchedule h).valBound}
    (hI : MgPhaseAInv E rd u₁.val tree ovf) (hpt : p ∈ tree u₁) (hbr : E.br p = rd)
    (hyS : liftPrimOne E.c.st.seeds u₁ p ∈ E.So)
    (hyS' : liftPrimOne E.c.st.seeds u₁ p ∈ E.c.S') :
    let y := liftPrimOne E.c.st.seeds u₁ p
    let v := E.gAlt.nodeAt 1 (mgH1d h) y
    p ∉ mgOvfSet (ovf v) ∧
    ∀ w q, q ∈ roundSlice (canonicalSchedule h) (bridgeStepBits (canonicalSchedule h)) E.θ
        (mgOvfSet (Function.update ovf v (ovf v ++ [(p, val)]) w)) rd ↔
      q ∈ roundSlice (canonicalSchedule h) (bridgeStepBits (canonicalSchedule h)) E.θ
          (E.An w) rd ∧
        liftPrimOne E.gAlt w q ∈ E.So ∧
        q ∉ Function.update tree u₁ ((tree u₁).erase p)
          (E.c.st.seeds.nodeAt 1 (mgH1d h) (liftPrimOne E.gAlt w q)) := by
  intro y v
  have hly : liftPrimOne E.gAlt v p = y := by
    have hl := liftPrimOne_prim1OfPaddedKey E.gAlt (mgH1d h) (rfl : _ = v)
    rwa [grPrim1_lift] at hl
  have hny : E.c.st.seeds.nodeAt 1 (mgH1d h) y = u₁ :=
    congrArg Prod.fst (primCoordAt_one_liftPrimOne E.c.st.seeds (mgH1d h) u₁ p)
  refine ⟨fun hmem => ?_, fun w q => ?_⟩
  · obtain ⟨_, _, hnt⟩ := (hI.arr_iff v p).mp (Finset.mem_filter.mpr ⟨hmem, hbr⟩)
    rw [hly, hny] at hnt
    exact hnt hpt
  · have hwp : (w = v ∧ q = p) ↔
        (E.c.st.seeds.nodeAt 1 (mgH1d h) (liftPrimOne E.gAlt w q) = u₁ ∧ q = p) := by
      rw [mi_phaseA_lift_eq_iff]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact hly
      · intro he
        have hw : w = v := (congrArg Prod.fst
          (primCoordAt_one_liftPrimOne E.gAlt (mgH1d h) w q)).symm.trans
          (congrArg (E.gAlt.nodeAt 1 (mgH1d h)) he)
        exact ⟨hw, ((mi_phaseA_lift_eq_iff E).mpr he).2⟩
    by_cases hcase : w = v ∧ q = p
    · obtain ⟨rfl, rfl⟩ := hcase
      rw [Function.update_self, hly, hny, Function.update_self]
      refine ⟨fun _ => ⟨Finset.mem_filter.mpr
          ⟨(grMem_primSetAt_one_iff _ _ _ _ _).mpr (by rwa [hly]), hbr⟩,
          hyS, Finset.notMem_erase _ _⟩,
        fun _ => Finset.mem_filter.mpr ⟨by
          rw [mi_ovfSet_append]
          exact Finset.mem_insert_self _ _, hbr⟩⟩
    · have hlhs : q ∈ roundSlice (canonicalSchedule h) (bridgeStepBits (canonicalSchedule h)) E.θ
          (mgOvfSet (Function.update ovf v (ovf v ++ [(p, val)]) w)) rd ↔
          q ∈ roundSlice (canonicalSchedule h) (bridgeStepBits (canonicalSchedule h)) E.θ
            (mgOvfSet (ovf w)) rd := by
        by_cases hw : w = v
        · rw [hw, Function.update_self, mi_ovfSet_append]
          dsimp only [roundSlice]
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_insert,
            or_iff_right (fun he => hcase ⟨hw, he⟩)]
        · rw [Function.update_of_ne hw]
      have hnc := mt hwp.mpr hcase
      rw [hlhs, hI.arr_iff w q]
      refine and_congr_right fun _ => and_congr_right fun _ => not_congr ?_
      by_cases hn : E.c.st.seeds.nodeAt 1 (mgH1d h) (liftPrimOne E.gAlt w q) = u₁
      · rw [hn, Function.update_self, Finset.mem_erase]
        exact ⟨fun ht => ⟨fun he => hnc ⟨hn, he⟩, ht⟩, And.right⟩
      · rw [Function.update_of_ne hn]

/-- Phase A step when the evicted round-`rd` key survives and is pushed to its `E.gAlt` root's
overflow stack. -/
theorem mg_phaseA_step_push {E : MgEnv h} {rd : ℕ} {tree ovf}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)} {p : (canonicalSchedule h).PrimId 1}
    (hrd : rd < 2 ^ bridgeStepBits (canonicalSchedule h))
    (hI : MgPhaseAInv E rd u₁.val tree ovf) (hpt : p ∈ tree u₁) (hbr : E.br p = rd)
    (hns : ¬(E.c.opMode = 2 ∧ liftPrimOne E.c.st.seeds u₁ p = E.c.x)) :
    let y := liftPrimOne E.c.st.seeds u₁ p
    let v := E.gAlt.nodeAt 1 (mgH1d h) y
    MgPhaseAInv E rd u₁.val (Function.update tree u₁ ((tree u₁).erase p))
      (Function.update ovf v (ovf v ++ [(p, E.tV rd u₁ p)])) := by
  intro y v
  have hyS : y ∈ E.So := (grMem_primSetAt_one_iff _ _ _ _ _).mp
    (Finset.mem_filter.mp (hI.dep_sub u₁ (Finset.mem_filter.mpr ⟨hpt, hbr⟩))).1
  have ⟨hyx, hyS'⟩ : y ≠ E.c.x ∧ y ∈ E.c.S' := by
    rcases E.c.trigger with ⟨_, hxn, hS', _⟩ | ⟨hop, _, hS', _⟩
    · refine ⟨fun he => hxn (Eq.mp (congrArg (· ∈ E.So) he) hyS), ?_⟩
      rw [hS']
      exact Finset.mem_insert_of_mem hyS
    · have hne : y ≠ E.c.x := fun he => hns ⟨hop, he⟩
      refine ⟨hne, ?_⟩
      rw [hS']
      exact Finset.mem_erase.mpr ⟨hne, hyS⟩
  obtain ⟨hnm, harr⟩ := mi_phaseA_push_arr (val := E.tV rd u₁ p) hI hpt hbr hyS hyS'
  have hly : liftPrimOne E.gAlt v p = y := by
    have hl := liftPrimOne_prim1OfPaddedKey E.gAlt (mgH1d h) (rfl : _ = v)
    rwa [grPrim1_lift] at hl
  have hd_ne : E.d' y = E.c.d y := by
    rcases E.c.trigger with ⟨hop, _, _, _⟩ | ⟨hop, _, _, _⟩
    · obtain ⟨_, heq⟩ := E.hd'.ins_eq hop
      exact (congrFun heq y).trans (Function.update_of_ne hyx _ _)
    · exact (congrFun (E.hd'.del_eq hop) y).trans (Function.update_of_ne hyx _ _)
  have hval : E.tV rd u₁ p = E.vD' (liftPrimOne E.gAlt v p) := by
    dsimp only [MgEnv.tV, miVD, MgEnv.vD']
    rw [ite_eq_right (by omega), hly, hd_ne]
  obtain ⟨hnd, hold, hole, hoval⟩ := mi_ovf_push_props (pv := (p, E.tV rd u₁ p)) hI hnm hbr hval
  obtain ⟨hdsub, hddone, htbd⟩ := mi_phaseA_erase_props hrd hI hbr
  have hce := Finset.card_erase_of_mem hpt
  have hpos : 1 ≤ (tree u₁).card := Finset.card_pos.mpr ⟨p, hpt⟩
  have ht1 := mg_tot_upd_tree tree ovf u₁ ((tree u₁).erase p)
  have ht2 := mi_tot_upd_ovf (Function.update tree u₁ ((tree u₁).erase p)) ovf v
    (ovf v ++ [(p, E.tV rd u₁ p)])
  simp only [List.length_append, List.length_cons, List.length_nil] at ht2
  have htle := hI.tot_le
  exact ⟨hnd,
    fun u => by
      rw [mi_filter_ne_erase hbr, hold u]
      exact hI.disj_old u,
    fun u => by
      rw [mi_filter_ne_erase hbr, hold u]
      exact hI.union_old u,
    fun u => by
      rw [hold u]
      exact hI.old_le u,
    hdsub, hddone, hole, harr, htbd, by omega, hoval⟩

private theorem mi_phaseA_to_phaseB_of {E : MgEnv h} {rd : ℕ} {tree ovf ovf'}
    (hI : MgPhaseAInv E rd ((canonicalSchedule h).numNodes 1) tree ovf)
    (hnd : ∀ u, ((ovf' u).map Prod.fst).Nodup)
    (hle : ∀ u p, p ∈ mgOvfSet (ovf' u) → E.br p ≤ rd)
    (hold : ∀ u, mgOldOvf E rd (ovf' u) = mgOldOvf E rd (ovf u))
    (harr : ∀ u, roundSlice (canonicalSchedule h) (bridgeStepBits (canonicalSchedule h)) E.θ
        (mgOvfSet (ovf' u)) rd =
      roundSlice (canonicalSchedule h) (bridgeStepBits (canonicalSchedule h)) E.θ (E.An u) rd)
    (htot : mgTot tree ovf' ≤ E.budget (rd + 1))
    (hval : ∀ u pv, pv ∈ ovf' u → pv.2 = E.vD' (liftPrimOne E.gAlt u pv.1)) :
    MgPhaseBInv E (rd + 1) 0 tree ovf' := by
  have hne_t (u : Fin ((canonicalSchedule h).numNodes 1)) {p} (hp : p ∈ tree u) : E.br p ≠ rd :=
    fun he => Finset.notMem_empty p
      (Eq.mp (congrArg (p ∈ ·) (hI.dep_done u u.isLt)) (Finset.mem_filter.mpr ⟨hp, he⟩))
  have htf (u : Fin ((canonicalSchedule h).numNodes 1)) :
      (tree u).filter (fun p => E.br p ≠ rd) = tree u :=
    Finset.filter_true_of_mem fun _ hp => hne_t u hp
  have hos (u : Fin ((canonicalSchedule h).numNodes 1)) :
      mgOvfSet (ovf' u) = mgOldOvf E rd (ovf u) ∪
        roundSlice (canonicalSchedule h) (bridgeStepBits (canonicalSchedule h)) E.θ
          (E.An u) rd := by
    rw [← hold u, ← harr u]
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, roundSlice]
    exact ⟨fun hp => (Nat.lt_or_eq_of_le (hle u p hp)).imp (And.intro hp) (And.intro hp),
      fun ho => ho.elim And.left And.left⟩
  refine ⟨hnd, fun u p hp => Nat.lt_succ_of_le (hle u p hp), fun u => ?_, fun u => ?_,
    fun _ hu => absurd hu (Nat.not_lt_zero _), hI.tree_bd, htot, hval⟩
  · rw [hos u]
    refine Finset.disjoint_union_right.mpr ⟨?_, Finset.disjoint_left.mpr fun p ht hr =>
      hne_t u ht (Finset.mem_filter.mp hr).2⟩
    have hd := hI.disj_old u
    rwa [htf u] at hd
  · rw [hos u, ← Finset.union_assoc, ← htf u, hI.union_old u, ← curBridgeSet_succ_eq]

/-- Transition from Phase A to Phase B when pushing the insert trigger in round `rd = E.rX`. -/
theorem mg_phaseA_trig_push {E : MgEnv h} {rd : ℕ} {tree ovf}
    (hI : MgPhaseAInv E rd ((canonicalSchedule h).numNodes 1) tree ovf)
    (hop : E.c.opMode = 1) (hr : rd = E.rX) :
    let vX := E.gAlt.nodeAt 1 (mgH1d h) E.c.x
    mgTot tree ovf + 1 ≤ (canonicalSchedule h).cap ∧
    MgPhaseBInv E (rd + 1) 0 tree (Function.update ovf vX (ovf vX ++ [(E.pX, E.vD' E.c.x)])) := by
  intro vX
  obtain ⟨hxn, hS'⟩ : E.c.x ∉ E.So ∧ E.c.S' = insert E.c.x E.So := by
    rcases E.c.trigger with ⟨_, h1, h2, _⟩ | ⟨h2, _, _, _⟩
    · exact ⟨h1, h2⟩
    · omega
  have hcap1 : 1 ≤ (canonicalSchedule h).cap :=
    (Nat.one_le_of_lt h.two_le_n).trans_eq (canonicalSchedule_cap h).symm
  have htle : mgTot tree ovf ≤ (canonicalSchedule h).cap - 1 := by
    have ht := hI.tot_le
    dsimp only [MgEnv.budget] at ht
    rwa [ite_eq_left ⟨hop, hr.le⟩] at ht
  have hlx : liftPrimOne E.gAlt vX E.pX = E.c.x :=
    liftPrimOne_prim1OfPaddedKey E.gAlt (mgH1d h) rfl
  have hnm : E.pX ∉ mgOvfSet (ovf vX) := fun hm => by
    obtain ⟨_, hyS, _⟩ := (hI.arr_iff vX E.pX).mp (Finset.mem_filter.mpr ⟨hm, hr.symm⟩)
    rw [hlx] at hyS
    exact hxn hyS
  obtain ⟨hnd, hold, hole, hoval⟩ := mi_ovf_push_props (pv := (E.pX, E.vD' E.c.x))
    hI hnm hr.symm (congrArg E.vD' hlx.symm)
  have hnt (u : Fin ((canonicalSchedule h).numNodes 1)) {p} (hbr : E.br p = rd) : p ∉ tree u :=
    fun ht => Finset.notMem_empty p
      (Eq.mp (congrArg (p ∈ ·) (hI.dep_done u u.isLt)) (Finset.mem_filter.mpr ⟨ht, hbr⟩))
  have ht2 := mi_tot_upd_ovf tree ovf vX (ovf vX ++ [(E.pX, E.vD' E.c.x)])
  simp only [List.length_append, List.length_cons, List.length_nil] at ht2
  refine ⟨by omega, mi_phaseA_to_phaseB_of hI hnd hole hold (fun u => ?_) ?_ hoval⟩
  · ext p
    have hpx_An : E.pX ∈ roundSlice (canonicalSchedule h) (bridgeStepBits (canonicalSchedule h))
        E.θ (E.An vX) rd :=
      Finset.mem_filter.mpr ⟨(grMem_primSetAt_one_iff _ _ _ _ _).mpr (by
        rw [hlx, hS']
        exact Finset.mem_insert_self _ _), hr.symm⟩
    have hback (hpA : p ∈ roundSlice (canonicalSchedule h) (bridgeStepBits (canonicalSchedule h))
        E.θ (E.An u) rd) :
        (u = vX ∧ p = E.pX) ∨ p ∈ roundSlice (canonicalSchedule h)
          (bridgeStepBits (canonicalSchedule h)) E.θ (mgOvfSet (ovf u)) rd := by
      have hy := (grMem_primSetAt_one_iff _ _ _ _ _).mp (Finset.mem_filter.mp hpA).1
      rw [hS', Finset.mem_insert] at hy
      exact hy.elim (fun he => Or.inl
          ⟨(congrArg Prod.fst (primCoordAt_one_liftPrimOne E.gAlt (mgH1d h) u p)).symm.trans
            (congrArg (E.gAlt.nodeAt 1 (mgH1d h)) he),
            (grPrim1_lift E.gAlt u p).symm.trans (congrArg (prim1OfPaddedKey _) he)⟩)
        (fun hyS => Or.inr ((hI.arr_iff u p).mpr ⟨hpA, hyS, hnt _ (Finset.mem_filter.mp hpA).2⟩))
    by_cases hu : u = vX
    · subst hu
      rw [Function.update_self]
      dsimp only [roundSlice]
      rw [mi_ovfSet_append, Finset.filter_insert, ite_eq_left hr.symm, Finset.mem_insert]
      exact ⟨fun ho => ho.elim
          (fun he => Eq.mpr
            (congrArg (· ∈ roundSlice (canonicalSchedule h) (bridgeStepBits (canonicalSchedule h))
              E.θ (E.An vX) rd) he) hpx_An)
          (fun hm => ((hI.arr_iff vX p).mp hm).1),
        fun hpA => (hback hpA).imp And.right id⟩
    · rw [Function.update_of_ne hu]
      exact ⟨fun hm => ((hI.arr_iff u p).mp hm).1,
        fun hpA => (hback hpA).resolve_left fun ⟨he, _⟩ => hu he⟩
  · dsimp only [MgEnv.budget]
    rw [ite_eq_right fun ⟨_, hle⟩ => by omega]
    omega

/-- Transition from Phase A to Phase B when no insert trigger is pushed in round `rd`. -/
theorem mg_phaseA_trig_skip {E : MgEnv h} {rd : ℕ} {tree ovf}
    (hI : MgPhaseAInv E rd ((canonicalSchedule h).numNodes 1) tree ovf)
    (hno : ¬(E.c.opMode = 1 ∧ rd = E.rX)) : MgPhaseBInv E (rd + 1) 0 tree ovf := by
  refine mi_phaseA_to_phaseB_of hI hI.nodup hI.ovf_le (fun _ => rfl) (fun u => ?_) ?_ hI.ovf_val
  · ext p
    refine ⟨fun hm => ((hI.arr_iff u p).mp hm).1, fun hpA => ?_⟩
    obtain ⟨hAn, hbr⟩ := Finset.mem_filter.mp hpA
    have hy := (grMem_primSetAt_one_iff _ _ _ _ _).mp hAn
    have hyS : liftPrimOne E.gAlt u p ∈ E.So := by
      rcases E.c.trigger with ⟨hop, _, hS', _⟩ | ⟨_, _, hS', _⟩
      · rw [hS', Finset.mem_insert] at hy
        refine hy.resolve_left fun he => hno ⟨hop, ?_⟩
        have hpe : p = E.pX :=
          (grPrim1_lift E.gAlt u p).symm.trans (congrArg (prim1OfPaddedKey _) he)
        exact hbr.symm.trans (congrArg E.br hpe)
      · rw [hS'] at hy
        exact Finset.mem_of_mem_erase hy
    exact (hI.arr_iff u p).mpr ⟨hpA, hyS, fun ht => Finset.notMem_empty p
      (Eq.mp (congrArg (p ∈ ·) (hI.dep_done _ (Fin.isLt _))) (Finset.mem_filter.mpr ⟨ht, hbr⟩))⟩
  · refine hI.tot_le.trans ?_
    dsimp only [MgEnv.budget]
    split_ifs <;> omega

/-- Phase B step popping the top entry of `ovf u₁` and inserting it into `tree u₁`. -/
theorem mg_phaseB_step_pop {E : MgEnv h} {rd : ℕ} {tree ovf}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    (hI : MgPhaseBInv E rd u₁.val tree ovf)
    (hne : ovf u₁ ≠ []) (hlt : (tree u₁).card < (canonicalSchedule h).nHigh 1) :
    let pv := (ovf u₁).getLast hne
    pv.1 ∉ tree u₁ ∧ pv.2 = E.tV rd u₁ pv.1 ∧
    mgTot tree (Function.update ovf u₁ (ovf u₁).dropLast) + 1 ≤ (canonicalSchedule h).cap ∧
    MgPhaseBInv E rd u₁.val (Function.update tree u₁ (insert pv.1 (tree u₁)))
      (Function.update ovf u₁ (ovf u₁).dropLast) := by
  intro pv
  have happ : (ovf u₁).dropLast ++ [pv] = ovf u₁ := List.dropLast_append_getLast hne
  have hos : mgOvfSet (ovf u₁) = insert pv.1 (mgOvfSet (ovf u₁).dropLast) :=
    (congrArg mgOvfSet happ.symm).trans (mi_ovfSet_append _ _)
  have hnd0 := hI.nodup u₁
  rw [← happ, List.map_append, List.map_cons, List.map_nil, List.nodup_append] at hnd0
  obtain ⟨hnd_d, _, hdisj_d⟩ := hnd0
  have hpv_nd : pv.1 ∉ mgOvfSet (ovf u₁).dropLast := fun hm =>
    hdisj_d pv.1 (List.mem_toFinset.mp hm) pv.1 (List.mem_singleton_self _) rfl
  have hpv_in : pv.1 ∈ mgOvfSet (ovf u₁) :=
    Eq.mpr (congrArg (pv.1 ∈ ·) hos) (Finset.mem_insert_self _ _)
  have hpv_nt : pv.1 ∉ tree u₁ := Finset.disjoint_right.mp (hI.disj u₁) hpv_in
  have hpv_val : pv.2 = E.tV rd u₁ pv.1 :=
    (hI.ovf_val u₁ pv (Eq.mp (congrArg (pv ∈ ·) happ)
      (List.mem_append_right _ (List.mem_singleton_self _)))).trans
      (mg_tV_of_lt E u₁ (hI.ovf_lt u₁ pv.1 hpv_in)).symm
  have hlen : (ovf u₁).dropLast.length + 1 = (ovf u₁).length := by
    simpa only [List.length_append, List.length_cons, List.length_nil] using
      congrArg List.length happ
  have ht1 := mi_tot_upd_ovf tree ovf u₁ (ovf u₁).dropLast
  have ht2 := mg_tot_upd_tree tree (Function.update ovf u₁ (ovf u₁).dropLast) u₁
    (insert pv.1 (tree u₁))
  have hci := Finset.card_insert_of_notMem hpv_nt
  have ⟨htle, hbcap⟩ := And.intro hI.tot_le (mg_budget_le_cap E rd)
  have hsub_d : mgOvfSet (ovf u₁).dropLast ⊆ mgOvfSet (ovf u₁) :=
    Eq.mpr (congrArg (mgOvfSet (ovf u₁).dropLast ⊆ ·) hos) (Finset.subset_insert _ _)
  have hdu (u : Fin ((canonicalSchedule h).numNodes 1)) :
      Disjoint (Function.update tree u₁ (insert pv.1 (tree u₁)) u)
        (mgOvfSet (Function.update ovf u₁ (ovf u₁).dropLast u)) ∧
      Function.update tree u₁ (insert pv.1 (tree u₁)) u ∪
        mgOvfSet (Function.update ovf u₁ (ovf u₁).dropLast u) =
        curBridgeSet (canonicalSchedule h) (bridgeStepBits (canonicalSchedule h))
          E.θ E.Ao E.An u rd := by
    by_cases hu : u = u₁
    · rw [hu, Function.update_self, Function.update_self, Finset.insert_union,
        ← Finset.union_insert, ← hos]
      exact ⟨Finset.disjoint_insert_left.mpr ⟨hpv_nd, (hI.disj u₁).mono_right hsub_d⟩,
        hI.union_eq u₁⟩
    · rw [Function.update_of_ne hu, Function.update_of_ne hu]
      exact ⟨hI.disj u, hI.union_eq u⟩
  exact ⟨hpv_nt, hpv_val, by omega,
    (Function.forall_update_iff ovf (a := u₁) (b := (ovf u₁).dropLast)
      (fun _ l => (l.map Prod.fst).Nodup)).mpr ⟨hnd_d, fun u _ => hI.nodup u⟩,
    (Function.forall_update_iff ovf (a := u₁) (b := (ovf u₁).dropLast)
      (fun _ l => ∀ p ∈ mgOvfSet l, E.br p < rd)).mpr
      ⟨fun p hp => hI.ovf_lt u₁ p (hsub_d hp), fun u _ => hI.ovf_lt u⟩,
    fun u => (hdu u).1, fun u => (hdu u).2,
    fun u hu => by
      have hnu : u ≠ u₁ := fun he => Nat.ne_of_lt hu (congrArg Fin.val he)
      rw [Function.update_of_ne hnu, Function.update_of_ne hnu]
      exact hI.drained u hu,
    (Function.forall_update_iff tree (a := u₁) (b := insert pv.1 (tree u₁))
      (fun _ A => (canonicalSchedule h).nLow 1 - 2 * (canonicalSchedule h).delta 1 ≤ A.card ∧
        A.card ≤ (canonicalSchedule h).nHigh 1)).mpr
      ⟨⟨(hI.tree_bd u₁).1.trans (by omega), by omega⟩, fun u _ => hI.tree_bd u⟩,
    by omega,
    (Function.forall_update_iff ovf (a := u₁) (b := (ovf u₁).dropLast)
      (fun u l => ∀ q ∈ l, q.2 = E.vD' (liftPrimOne E.gAlt u q.1))).mpr
      ⟨fun q hq => hI.ovf_val u₁ q (Eq.mp (congrArg (q ∈ ·) happ) (List.mem_append_left _ hq)),
       fun u _ => hI.ovf_val u⟩⟩

/-- After all `2 ^ bridgeStepBits P` rounds, every overflow stack is empty and `tree u = E.An u`. -/
theorem mg_round_exit {E : MgEnv h} {tree ovf}
    (hI : MgPhaseBInv E (2 ^ bridgeStepBits (canonicalSchedule h))
      ((canonicalSchedule h).numNodes 1) tree ovf)
    (u : Fin ((canonicalSchedule h).numNodes 1)) : ovf u = [] ∧ tree u = E.An u := by
  have hu : tree u ∪ mgOvfSet (ovf u) = E.An u :=
    (hI.union_eq u).trans (curBridgeSet_end (bridgeStepBits (canonicalSchedule h)) E.θ E.Ao E.An u)
  have hnil : ovf u = [] := by
    rcases hI.drained u u.isLt with h0 | hfull
    · exact h0
    · have hc := congrArg Finset.card hu
      rw [Finset.card_union_of_disjoint (hI.disj u), mi_ovfSet_card (hI.nodup u)] at hc
      have hhi := (mi_An_bounds E u).2
      exact List.eq_nil_of_length_eq_zero (by omega)
  refine ⟨hnil, ?_⟩
  simpa only [hnil, mgOvfSet, List.map_nil, List.toFinset_nil, Finset.union_empty] using hu

/-- The runtime `(opMode, u₁, z)` skip test holds iff the lifted key is the delete trigger. -/
theorem mg_cond_iff (E : MgEnv h) (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (p : (canonicalSchedule h).PrimId 1) :
    let P := canonicalSchedule h
    (E.c.opMode = 2 ∧ u₁.val = (E.c.st.seeds.nodeAt 1 (mgH1d h) E.c.x).val ∧
      (prim1ToRouterRight P p).val = (prim1ToRouterRight P E.pX).val) ↔
      (E.c.opMode = 2 ∧ liftPrimOne E.c.st.seeds u₁ p = E.c.x) := by
  intro P
  refine and_congr_right fun _ => ⟨fun ⟨hu, hz⟩ => ?_, fun hy => ?_⟩
  · have hp : p = E.pX := (prim1ToRouterRight P).injective (Fin.ext hz)
    rw [hp, Fin.ext hu]
    exact liftPrimOne_prim1OfPaddedKey E.c.st.seeds (mgH1d h) rfl
  · exact ⟨congrArg Fin.val ((congrArg Prod.fst
        (primCoordAt_one_liftPrimOne E.c.st.seeds (mgH1d h) u₁ p)).symm.trans
        (congrArg (E.c.st.seeds.nodeAt 1 (mgH1d h)) hy)),
      congrArg (fun q : P.PrimId 1 => (prim1ToRouterRight P q).val)
        ((grPrim1_lift E.c.st.seeds u₁ p).symm.trans (congrArg (prim1OfPaddedKey P) hy))⟩

/-- `PrePassLvl1Mode` witness for a Phase A `keyTag = 2` delete of `p ∈ A` at root `u₁`. -/
theorem mg_del_mode (E : MgEnv h) {rd : ℕ} {seeds : (canonicalSchedule h).SeedAssignment}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    {A : Finset ((canonicalSchedule h).PrimId 1)} {p : (canonicalSchedule h).PrimId 1}
    (hpt : p ∈ A)
    (hs0 : seeds.seed 0 (Nat.zero_le _) = E.c.st.seeds.seed 0 (Nat.zero_le _))
    (hgood : ∀ j (hj : j ≤ (canonicalSchedule h).depth)
      (v : Fin ((canonicalSchedule h).numNodes j)),
      (canonicalSchedule h).InSubtree 1 u₁ j v →
      (canonicalSchedule h).IsGoodNodeSeed j (seeds.seed j hj v)
        (seeds.primSetAt (A.map (liftPrimOne E.c.st.seeds u₁)) j hj v)) :
    PrePassLvl1Mode h E.c.w seeds u₁ (A.map (liftPrimOne E.c.st.seeds u₁))
      ((A.erase p).map (liftPrimOne E.c.st.seeds u₁)) (E.valOf rd u₁) (E.valOf rd u₁)
      ⟨1, 2, 2, primXL p, primXR p, u₁.val, 0⟩ (E.tV rd u₁ p).val := by
  let y := liftPrimOne E.c.st.seeds u₁ p
  have hpc : seeds.primCoordAt 1 (mgH1d h) y = (u₁, p) := by
    dsimp only [y]
    rw [← grLiftPrimOne_congr hs0 u₁ p]
    exact primCoordAt_one_liftPrimOne seeds (mgH1d h) u₁ p
  have hyA : y ∈ seeds.activeAt (A.map (liftPrimOne E.c.st.seeds u₁)) 1 (mgH1d h) u₁ :=
    mem_activeAt_iff.mpr ⟨Finset.mem_map_of_mem _ hpt, congrArg Prod.fst hpc⟩
  refine Or.inr (Or.inl ⟨rfl, y,
    Or.inr ⟨rfl, (congrArg Fin.val (congrArg Prod.fst hpc)).symm,
      (congrArg primXL (congrArg Prod.snd hpc)).symm,
      (congrArg primXR (congrArg Prod.snd hpc)).symm⟩,
    hyA, fun j h1j hjd => ?_, Finset.map_erase _ _ _, rfl, ?_⟩)
  · have ha : (canonicalSchedule h).ancestorAt h1j (seeds.nodeAt j hjd y) = u₁ :=
      (seeds.ancestorAt_nodeAt h1j hjd y).trans (congrArg Prod.fst hpc)
    obtain ⟨_, _, hinj⟩ := seeds.ancestorsGood_invariants_pos
      (A.map (liftPrimOne E.c.st.seeds u₁)) j hjd (seeds.nodeAt j hjd y) fun i h1i hij =>
        hgood i (hij.le.trans hjd) _
          ⟨h1i, ((canonicalSchedule h).ancestorAt_trans h1i hij.le _).trans ha⟩
    exact hinj (hgood j hjd _ ⟨h1j, ha⟩) h1j
  · dsimp only [MgEnv.valOf, y]
    rw [grPrim1_lift]

/-- `PrePassLvl1Mode` witness for a Phase B `keyTag = 2` insert of `pv` at root `u₁`. -/
theorem mg_ins_mode (E : MgEnv h) {rd : ℕ} {seeds : (canonicalSchedule h).SeedAssignment}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    {A : Finset ((canonicalSchedule h).PrimId 1)}
    {pv : (canonicalSchedule h).PrimId 1 × Fin (canonicalSchedule h).valBound}
    (hpv_nt : pv.1 ∉ A) (hpv_val : pv.2 = E.tV rd u₁ pv.1)
    (hs0 : seeds.seed 0 (Nat.zero_le _) = E.c.st.seeds.seed 0 (Nat.zero_le _)) :
    PrePassLvl1Mode h E.c.w seeds u₁ (A.map (liftPrimOne E.c.st.seeds u₁))
      ((insert pv.1 A).map (liftPrimOne E.c.st.seeds u₁)) (E.valOf rd u₁) (E.valOf rd u₁)
      ⟨1, 1, 2, primXL pv.1, primXR pv.1, u₁.val, pv.2.val⟩ 0 := by
  let y := liftPrimOne E.c.st.seeds u₁ pv.1
  have hpc : seeds.primCoordAt 1 (mgH1d h) y = (u₁, pv.1) := by
    dsimp only [y]
    rw [← grLiftPrimOne_congr hs0 u₁ pv.1]
    exact primCoordAt_one_liftPrimOne seeds (mgH1d h) u₁ pv.1
  have hvV : pv.2.val < V := pv.2.isLt.trans_eq (canonicalSchedule_valBound h)
  refine Or.inl ⟨rfl, rfl, y, hvV,
    Or.inr ⟨rfl, (congrArg Fin.val (congrArg Prod.fst hpc)).symm,
      (congrArg primXL (congrArg Prod.snd hpc)).symm,
      (congrArg primXR (congrArg Prod.snd hpc)).symm⟩,
    congrArg Prod.fst hpc,
    fun hm => hpv_nt (by
      obtain ⟨q, hq, he⟩ := Finset.mem_map.mp hm
      rwa [← (liftPrimOne E.c.st.seeds u₁).injective he]),
    Finset.map_insert _ _ _, ?_⟩
  have hve : (⟨pv.2.val, hvV.trans_eq (canonicalSchedule_valBound h).symm⟩ :
      Fin (canonicalSchedule h).valBound) = E.valOf rd u₁ y := by
    dsimp only [MgEnv.valOf, y]
    rw [grPrim1_lift]
    exact hpv_val
  rw [hve, Function.update_eq_self]

/-! ## Section 2: Forest-and-Overflow Memory Invariant -/

/-- Per-root memory invariant for level-`1` root `u` storing `A` in round `rd`. -/
structure MgRootRep (E : MgEnv h) (rd : ℕ)
    (seeds : (canonicalSchedule h).SeedAssignment) (u : Fin ((canonicalSchedule h).numNodes 1))
    (A : Finset ((canonicalSchedule h).PrimId 1)) (tc : ℕ) (row : ℕ → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Root-table count plus saturated child-subtree loads equals `A.card`. -/
  cnt_add : tc + (canonicalSchedule h).branchFactor 1 * (canonicalSchedule h).nLow 2 = A.card
  /-- Abstract subtree witness with `RootSubtreeRep`, level bounds, and `NodeStoreSem`. -/
  witness :
    let P := canonicalSchedule h
    let Su := A.map (liftPrimOne E.c.st.seeds u)
    ∃ (st_u : P.TreeState) (sl_u : Fin P.paddedUniv → ℕ),
      RootSubtreeRep P E.c.w E.c.scheme st_u u tc
        ((rootSubtreeLayoutWith h .seeds (Or.inl rfl) u).get (coreView h E.c.w 0 mem)) row ∧
      (∀ y ∈ seeds.activeAt Su 1 (mgH1d h) u, 1 ≤ sl_u y ∧ sl_u y ≤ P.depth) ∧
      ∀ j (h1j : 1 ≤ j) (hjd : j ≤ P.depth) (v : Fin (P.numNodes j)),
        P.InSubtree 1 u j v →
        NodeStoreSem seeds Su sl_u (E.valOf rd u) h1j hjd v
          (st_u.nodeDom j h1j hjd v) (st_u.nodeQuery E.c.scheme j h1j hjd v)
  /-- Every node seed inside `P.InSubtree 1 u` is good on its current primitive set. -/
  good :
    let P := canonicalSchedule h
    let Su := A.map (liftPrimOne E.c.st.seeds u)
    ∀ j (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      P.InSubtree 1 u j v → P.IsGoodNodeSeed j (seeds.seed j hj v) (seeds.primSetAt Su j hj v)

/-- Full-forest and overflow-stack `physSig` memory invariant in round `rd`. -/
structure MgForestRep (E : MgEnv h) (rd : ℕ)
    (tree : MgTree (canonicalSchedule h)) (ovf : MgOvf (canonicalSchedule h))
    (s : AddressSpaceStore PhysPort) : Prop where
  /-- Alternate level-`0` seed in `CoreRegion.altSeeds` equals `E.s0'`. -/
  alt_eq : altTopSeedOf h E.c.w (s .core).mem = E.s0'
  /-- Bridge seed in `CoreRegion.bridgeSeed` equals `E.θ`. -/
  br_eq : bridgeSeedOf h E.c.w (s .core).mem = E.θ
  /-- Shared metadata, unchanged level-`0` seed row, doubled pool, overflow, and per-root reps. -/
  body :
    let P := canonicalSchedule h
    let mem := (s .core).mem
    let rv := coreView h E.c.w 0 mem
    ∃ (seeds : P.SeedAssignment) (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ),
      GlobalCoreMeta E.c seeds mem ∧
      seeds.seed 0 (Nat.zero_le _) = E.c.st.seeds.seed 0 (Nat.zero_le _) ∧
      SharedRootPoolRep h E.c.w cnts vals (rv .rootPoolDir) ((rootPoolValSpan h).get rv) ∧
      OverflowRep P E.c.w cnts vals ovf (s .overflowCnt).mem (s .overflowSlots).mem ∧
      ∀ u : Fin (P.numNodes 1), MgRootRep E rd seeds u (tree u) (cnts u.val) (vals u.val) mem

/-- Read back the stored root-table count `tc` from a `RootSubtreeRep` at `base = 0`. -/
theorem mg_readRootCount_eq {w tc : ℕ}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {u : Fin ((canonicalSchedule h).numNodes 1)}
    {row mem : ℕ → ℕ} (hU : U ≤ 2 ^ w)
    (hr : RootSubtreeRep (canonicalSchedule h) w scheme st u tc
      ((rootSubtreeLayoutWith h .seeds (Or.inl rfl) u).get (coreView h w 0 mem)) row) :
    readRootCount (canonicalTreeLayout h w 0).fe mem u.val = tc :=
  ((rootNodeRep_core_iff h hU (le_refl (0 + totalSpaceWords h w)) u (st.roots u) row mem
    hr.rootNode.seed_eq).mp hr.rootNode).1

private theorem mi_pool_sub_rehash (u' : Fin ((canonicalSchedule h).numNodes 1))
    (rg : CoreRegion) : (poolOnlyFp h).bits rg ⊆ (rehashLvl1Fp h 1 u').bits rg := by
  cases rg with
  | rootPoolDir => exact Set.Subset.rfl
  | valStore => exact Set.subset_union_left
  | _ => exact Set.empty_subset _

/-- Initialize `MgForestRep` at round `0` from `TreeStoreRep` and zeroed overflow stacks. -/
theorem mg_forest_init (E : MgEnv h) {s : AddressSpaceStore PhysPort}
    {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    (hsr : TreeStoreRep h E.c.w E.c.scheme E.c.st E.c.padCard (coreView h E.c.w 0 (s .core).mem))
    (hovf : OverflowRep (canonicalSchedule h) E.c.w cnts vals (fun _ => [])
      (s .overflowCnt).mem (s .overflowSlots).mem)
    (halt : altTopSeedOf h E.c.w (s .core).mem = E.s0')
    (hbr : bridgeSeedOf h E.c.w (s .core).mem = E.θ) :
    MgForestRep E 0 E.Ao (fun _ => []) s := by
  let P := canonicalSchedule h
  let s0 := E.c.st.seeds
  obtain ⟨cnts', vals', hpool, hemp, hsubs⟩ := hsr.forest
  have hovf' := hovf.congr_pool (cnts' := cnts') (vals' := vals')
    (fun u => (hemp _ (Nat.le_add_right _ _) (by
      have := u.isLt
      omega)).trans (hovf.cnt_eq u).symm)
    (fun u _ hi => absurd (hi.trans_eq (hovf.cnt_eq u)) (Nat.not_lt_zero _))
  have hmr := (treeMemRep_iff_treeStoreRep h E.c.u_fit.le (le_refl (0 + totalSpaceWords h E.c.w))
    E.c.scheme E.c.st (s .core).mem).mpr hsr
  refine ⟨halt, hbr, s0, cnts', vals',
    ⟨hsr.hdrRep, hsr.tabsRep, SeedsAndDescReady.of_treeMemRep hmr, hmr.mmTabRep, hmr.chooseRep⟩,
    rfl, hpool, hovf', fun u => ?_⟩
  let Su := (E.Ao u).map (liftPrimOne s0 u)
  have hSu : Su = s0.activeAt E.So 1 (mgH1d h) u := by
    ext y
    simp only [Su, Finset.mem_map, mem_activeAt_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(grMem_primSetAt_one_iff _ _ _ _ _).mp hp,
        congrArg Prod.fst (primCoordAt_one_liftPrimOne s0 (mgH1d h) u p)⟩
    · rintro ⟨hyS, hyu⟩
      have hl := liftPrimOne_prim1OfPaddedKey s0 (mgH1d h) hyu
      exact ⟨prim1OfPaddedKey P y, (grMem_primSetAt_one_iff _ _ _ _ _).mpr (by rwa [hl]), hl⟩
  have hact {j : ℕ} (hjd : j ≤ P.depth) {v : Fin (P.numNodes j)} (hin : P.InSubtree 1 u j v) :
      s0.activeAt Su j hjd v = s0.activeAt E.So j hjd v := by
    obtain ⟨h1j, ha⟩ := hin
    ext y
    simp only [mem_activeAt_iff, hSu]
    exact ⟨fun ⟨⟨hyS, _⟩, hyv⟩ => ⟨hyS, hyv⟩,
      fun ⟨hyS, hyv⟩ => ⟨⟨hyS, harvest_nodeAt_of_inSubtree h1j hjd ⟨h1j, ha⟩ hyv⟩, hyv⟩⟩
  refine ⟨?_, ⟨E.c.st, E.c.storeLvl, hsubs u, fun y hy => ?_, fun j h1j hjd v hin => ?_⟩,
    fun j hj v hin => ?_⟩
  · rw [← mg_readRootCount_eq E.c.u_fit.le (hsubs u), hmr.rootRep.count_eq_card_dom u,
      TreeSchedule.TreeState.card_root_dom_add_eq E.c.wf_pad u]
    exact (card_primSetAt_one_eq s0 E.So (mgH1d h) u).symm
  · rw [hact (mgH1d h) (P.inSubtree_refl u)] at hy
    exact E.c.wf_pad.storeLvl_bounds y (mem_activeAt_iff.mp hy).1
  · refine ⟨?_, fun y hy hsl => ?_⟩
    · rw [hact hjd hin]
      exact E.c.wf_pad.dom_eq j h1j hjd v
    · rw [hact hjd hin] at hy
      obtain ⟨hyS, hyv⟩ := mem_activeAt_iff.mp hy
      obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp ((P.mem_paddedDom_iff E.c.d y).mp hyS)
      have hyu := harvest_nodeAt_of_inSubtree h1j hjd hin hyv
      rw [E.c.wf_pad.query_eq_of_storeLvl j h1j hjd v y val hval hyv hsl]
      dsimp only [MgEnv.valOf, MgEnv.tV, miVD]
      rw [ite_eq_right (Nat.not_lt_zero _), liftPrimOne_prim1OfPaddedKey s0 (mgH1d h) hyu, hval,
        Option.getD_some]
  · have hps : s0.primSetAt Su j hj v = s0.primSetAt E.So j hj v := by
      dsimp only [TreeSchedule.SeedAssignment.primSetAt]
      rw [hact hj hin]
    rw [hps]
    exact E.c.wf_pad.goodSeeds.2 j hj v

private theorem mi_meta_of_mod {c : GlobalSampleCtx h}
    {seeds : (canonicalSchedule h).SeedAssignment}
    {F : StoreFootprint CoreRegion} {m m' : ℕ → ℕ}
    (hm : GlobalCoreMeta c seeds m)
    (hmod : ModifiesStore F (coreView h c.w 0 m) (coreView h c.w 0 m'))
    (hcl : ∀ i, i ∉ F.bits .clmul) (hhdr : ∀ i, i ∉ F.bits .hdr)
    (htab : ∀ i, i ∉ F.bits .tabs) (hsd : ∀ i, i ∉ F.bits .seeds) :
    GlobalCoreMeta c seeds m' := by
  have hmod0 : ModifiesStore ⟨F.bits, ∅⟩ (coreView h c.w 0 m) (coreView h c.w 0 m') :=
    ⟨hmod.width_eq, fun _ _ => rfl, hmod.bounded, hmod.bit_eq⟩
  obtain ⟨hhr, htr⟩ := hdr_tabs_of_toBits rfl
    (hmod0.toBits_eq (Set.notMem_empty _) hhdr)
    (hmod0.toBits_eq (Set.notMem_empty _) htab) hm.hdr_rep hm.tabs_rep
  obtain ⟨_, hmm, _, hch, hdesc, _⟩ :=
    (staticTabsRep_core_iff (base := 0) h c.u_fit.le le_rfl c.scheme m').mpr htr
  have hdb := canonical_descFieldBits_bounds h c.u_fit.le
  refine ⟨hhr, htr, ⟨rebuild_clmul_of_mod h c.u_fit.le hmod0 (Set.notMem_empty _) hcl
    hm.ready.clmulRep, hdesc, ?_⟩, hmm, hch⟩
  refine (extractAllSeeds_congr_nonseed h c.u_fit.le (useAlt := 0) fun pos hlo hhi => ?_).trans
    hm.ready.seeds_eq
  rw [ite_eq_left rfl] at hlo hhi
  exact readBitsAt_eq_of_coreView h .seeds hmod0 (hdb.1.trans hdb.2) hlo hhi fun _ _ => hsd _

/-- Preserve `MgForestRep` across a `harvestFootprint ∅` modification on `PhysPort.core`. -/
theorem mg_forest_of_harvest {E : MgEnv h} {rd : ℕ} {tree ovf}
    {s s' : AddressSpaceStore PhysPort}
    (hF : MgForestRep E rd tree ovf s)
    (hmod : ModifiesStore (harvestFootprint ∅)
      (coreView h E.c.w 0 (s .core).mem) (coreView h E.c.w 0 (s' .core).mem))
    (hnc : ∀ q : PhysPort, q ≠ .core → s' q = s q) :
    MgForestRep E rd tree ovf s' := by
  obtain ⟨seeds, cnts, vals, hmeta, hs0, hpool, hovf, hroots⟩ := hF.body
  refine ⟨(extractAltTop_eq_of_coreModifies h E.c.u_fit.le hmod Set.notMem_empty).trans hF.alt_eq,
    (extractBridgeSeed_eq_of_coreModifies h E.c.u_fit.le hmod Set.notMem_empty).trans hF.br_eq,
    seeds, cnts, vals,
    mi_meta_of_mod hmeta hmod Set.notMem_empty Set.notMem_empty Set.notMem_empty
      Set.notMem_empty,
    hs0, harvestFootprint_preserves_pool hmod (Set.disjoint_empty _) hpool,
    by
      rw [hnc .overflowCnt (by decide), hnc .overflowSlots (by decide)]
      exact hovf,
    fun u => ?_⟩
  obtain ⟨st_u, sl_u, hsub, hsl, hsem⟩ := (hroots u).witness
  exact ⟨(hroots u).cnt_add, ⟨st_u, sl_u,
    harvestFootprint_preserves_rootSubtree (Or.inl rfl) hmod
      (fun _ _ _ _ _ => Set.disjoint_empty _) hsub,
    hsl, hsem⟩, (hroots u).good⟩

/-- Preserve `MgForestRep` across an overflow-stack push or pop (`OvfFrame`). -/
theorem mg_forest_of_pool {E : MgEnv h} {rd : ℕ} {tree ovf'}
    {s s' : AddressSpaceStore PhysPort} {seeds : (canonicalSchedule h).SeedAssignment}
    {cnts cnts' : ℕ → ℕ} {vals vals' : ℕ → ℕ → ℕ}
    (halt : altTopSeedOf h E.c.w (s .core).mem = E.s0')
    (hbr : bridgeSeedOf h E.c.w (s .core).mem = E.θ)
    (hmeta : GlobalCoreMeta E.c seeds (s .core).mem)
    (hs0 : seeds.seed 0 (Nat.zero_le _) = E.c.st.seeds.seed 0 (Nat.zero_le _))
    (hroots : ∀ u, MgRootRep E rd seeds u (tree u) (cnts u.val) (vals u.val) (s .core).mem)
    (hof : OvfFrame h E.c.w s s')
    (hpool' : SharedRootPoolRep h E.c.w cnts' vals'
      (coreView h E.c.w 0 (s' .core).mem .rootPoolDir)
      ((rootPoolValSpan h).get (coreView h E.c.w 0 (s' .core).mem)))
    (hovf' : OverflowRep (canonicalSchedule h) E.c.w cnts' vals' ovf'
      (s' .overflowCnt).mem (s' .overflowSlots).mem)
    (hcnt : ∀ u : Fin ((canonicalSchedule h).numNodes 1), cnts' u.val = cnts u.val)
    (hval : ∀ u : Fin ((canonicalSchedule h).numNodes 1), vals' u.val = vals u.val) :
    MgForestRep E rd tree ovf' s' := by
  refine ⟨(extractAltTop_eq_of_coreModifies h E.c.u_fit.le hof.core_mod
      Set.notMem_empty).trans halt,
    (extractBridgeSeed_eq_of_coreModifies h E.c.u_fit.le hof.core_mod Set.notMem_empty).trans hbr,
    seeds, cnts', vals',
    mi_meta_of_mod hmeta hof.core_mod Set.notMem_empty Set.notMem_empty
      Set.notMem_empty Set.notMem_empty,
    hs0, hpool', hovf', fun u => ?_⟩
  rw [hcnt u, hval u]
  obtain ⟨st_u, sl_u, hsub, hsl, hsem⟩ := (hroots u).witness
  have hd1 := delta_pos_of_le_depth h (mgH1d h)
  have hwm := canonical_two_mul_workMax_le_numNodes_one h
  dsimp only [workMaxSubtreeItems] at hwm
  let u' : Fin ((canonicalSchedule h).numNodes 1) :=
    if u.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hne : u ≠ u' := fun he => by
    have hv := congrArg Fin.val he
    dsimp only [u'] at hv
    by_cases hu : u.val = 0
    · rw [ite_eq_left hu] at hv
      exact Nat.zero_ne_one (hu.symm.trans hv)
    · rw [ite_eq_right hu] at hv
      exact hu hv
  exact ⟨(hroots u).cnt_add, ⟨st_u, sl_u,
    hsub.of_sibling_write hne
      (hof.core_mod.mono
        (fun rg => (mi_pool_sub_rehash u' rg).trans
          (rehashLvl1Fp_subset_rootSubtreeWriteFp 1 u' rg))
        Set.Subset.rfl) rfl (fun _ _ => rfl),
    hsl, hsem⟩, (hroots u).good⟩

/-- Update `MgForestRep` across a level-`1` `RehashLvl1Post` at root `u₁`. -/
theorem mg_forest_of_rehash {E : MgEnv h} {rd op : ℕ} {tree ovf}
    {s s' : AddressSpaceStore PhysPort} {seeds : (canonicalSchedule h).SeedAssignment}
    {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    {A' : Finset ((canonicalSchedule h).PrimId 1)}
    (halt : altTopSeedOf h E.c.w (s .core).mem = E.s0')
    (hbr : bridgeSeedOf h E.c.w (s .core).mem = E.θ)
    (hmeta : GlobalCoreMeta E.c seeds (s .core).mem)
    (hs0 : seeds.seed 0 (Nat.zero_le _) = E.c.st.seeds.seed 0 (Nat.zero_le _))
    (hovf : OverflowRep (canonicalSchedule h) E.c.w cnts vals ovf
      (s .overflowCnt).mem (s .overflowSlots).mem)
    (hroots : ∀ u, MgRootRep E rd seeds u (tree u) (cnts u.val) (vals u.val) (s .core).mem)
    (hp : RehashLvl1Post h E.c.w op A'.card E.c.scheme seeds
      (A'.map (liftPrimOne E.c.st.seeds u₁)) u₁ (E.valOf rd u₁) cnts vals
      (s .core).mem (s' .core).mem)
    (hnc : ∀ q : PhysPort, q ≠ .core → s' q = s q) :
    MgForestRep E rd (Function.update tree u₁ A') ovf s' := by
  let P := canonicalSchedule h
  obtain ⟨vals', st_new, sl_new, hpool', hvals', _, hsub_new, hsl_new, hsem_new, _, _⟩ := hp.state
  have hs0' : (coreSeedsOf h E.c.w (s' .core).mem).seed 0 (Nat.zero_le _) =
      E.c.st.seeds.seed 0 (Nat.zero_le _) :=
    funext fun v => (hp.seed_off 0 (Nat.zero_le _) v fun ⟨h1, _⟩ => by omega).trans (congrFun hs0 v)
  have hu1_lt := u₁.isLt
  refine ⟨(extractAltTop_eq_of_coreModifies h E.c.u_fit.le hp.modifies
      Set.notMem_empty).trans halt,
    (extractBridgeSeed_eq_of_coreModifies h E.c.u_fit.le hp.modifies Set.notMem_empty).trans hbr,
    coreSeedsOf h E.c.w (s' .core).mem,
    Function.update cnts u₁.val (A'.card - P.branchFactor 1 * P.nLow 2), vals',
    hmeta.of_rehash hp, hs0', hpool', ?_, fun u => ?_⟩
  · rw [hnc .overflowCnt (by decide), hnc .overflowSlots (by decide)]
    exact hovf.congr_pool
      (fun u => Function.update_of_ne (by omega) _ _)
      (fun u i hi => hvals' _ (by
        have := u.isLt
        omega) (by omega) i hi)
  · by_cases hu : u = u₁
    · rw [hu]
      rw [Function.update_self, Function.update_self]
      exact ⟨hp.c1_add, ⟨st_new, sl_new, hsub_new, hsl_new, hsem_new⟩, hp.seed_good⟩
    · have hnu := Fin.val_ne_of_ne hu
      have hout {j : ℕ} {v : Fin (P.numNodes j)} (hin : P.InSubtree 1 u j v) :
          ¬P.InSubtree 1 u₁ j v := fun ⟨_, hb⟩ =>
        match hin with | ⟨_, ha⟩ => hu (ha.symm.trans hb)
      rw [Function.update_of_ne hu, Function.update_of_ne hnu]
      obtain ⟨st_u, sl_u, hsub, hsl, hsem⟩ := (hroots u).witness
      refine ⟨(hroots u).cnt_add, ⟨st_u, sl_u,
        hsub.of_sibling_write hu
          (hp.modifies.mono (rehashLvl1Fp_subset_rootSubtreeWriteFp op u₁) Set.Subset.rfl)
          rfl (fun i hi => hvals' u.val (by
            have := u.isLt
            omega) hnu i hi),
        fun y hy => by
          rw [grActiveAt_one_map_lift hs0'] at hy
          exact hsl y (by rwa [grActiveAt_one_map_lift hs0]),
        fun j h1j hjd v hin => grNodeStoreSem_of_sibling hp.seed_off (hout hin)
          (hsem j h1j hjd v hin)⟩,
        fun j hj v hin => ?_⟩
      rw [hp.seed_off j hj v (hout hin),
        primSetAt_congr_ancestors _ hj v fun i hi =>
          hp.seed_off i (hi.le.trans hj) _
            (P.not_inSubtree_ancestor_of_not_inSubtree hi.le (hout hin))]
      exact (hroots u).good j hj v hin

/-- Advance `MgForestRep` from round `rd` to `rd + 1` once no root holds a round-`rd` key. -/
theorem mg_forest_next_rd {E : MgEnv h} {rd : ℕ} {tree ovf s}
    (hF : MgForestRep E rd tree ovf s)
    (hdone : ∀ u, roundSlice (canonicalSchedule h) (bridgeStepBits (canonicalSchedule h)) E.θ
      (tree u) rd = ∅) :
    MgForestRep E (rd + 1) tree ovf s := by
  obtain ⟨seeds, cnts, vals, hmeta, hs0, hpool, hovf, hroots⟩ := hF.body
  refine ⟨hF.alt_eq, hF.br_eq, seeds, cnts, vals, hmeta, hs0, hpool, hovf, fun u => ?_⟩
  obtain ⟨st_u, sl_u, hsub, hsl, hsem⟩ := (hroots u).witness
  refine ⟨(hroots u).cnt_add, ⟨st_u, sl_u, hsub, hsl, fun j h1j hjd v hin =>
    grNodeStoreSem_congr_val (hsem j h1j hjd v hin) fun y hy => ?_⟩, (hroots u).good⟩
  obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp (mem_activeAt_iff.mp hy).1
  have hne : E.br p ≠ rd := fun he => Finset.notMem_empty p
    (Eq.mp (congrArg (p ∈ ·) (hdone u)) (Finset.mem_filter.mpr ⟨hp, he⟩))
  dsimp only [MgEnv.valOf]
  rw [grPrim1_lift]
  dsimp only [MgEnv.tV]
  by_cases hlt : E.br p < rd
  · rw [ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt)]
  · rw [ite_eq_right hlt, ite_eq_right (by omega)]

end PureInv

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash

end
