/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass.ExecSteps
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Init

/-!
# Subtree Pre-Pass: Level-`ℓ₀ ≥ 2` Push-and-Drain Stage (`SubtreePrePass.PushDrain`)

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, Algorithm 4). Provides `prePassCounts`, the non-exposed `prePassPushDrainProg` stage
(reading `cntOld`, optionally pushing one zero-initialized root-pool slot at `opMode = 1` while
keeping `readRootCount = cntOld`, draining `WaitingList(ℓ₀, u₀)` and its strict ancestors, and
optionally appending `⟨1, cntOld, 0, 0⟩` at `extTab[wLen]`), and shared pool/potential/drain
helpers consumed by `SubtreePrePass.Exec`.

## Main definitions

* `SubtreePrePass.prePassCounts`: post-push root-pool count vector read from `mem`.
* `SubtreePrePass.prePassPushDrainProg`, `SubtreePrePass.PrePassPushDrainPre`: non-exposed
  push-and-drain stage and its non-exposed safety domain.
* `SubtreePrePass.PrePassDrainSem`, `SubtreePrePass.PrePassPushDrainCtx`,
  `SubtreePrePass.PrePassPushDrainData`, `SubtreePrePass.PrePassPushDrainPost`: shared drain
  semantics, bundled context, drained-data witness, and postcondition for `prePassPushDrain_spec`.

## Main results

* `realizesBounded_prePassPushDrain`, `prePassPushDrain_spec`: uniform `RealizesBounded .exact`
  (`work = 0`) certificate and canonical `Memory.FramedTriple` (worst-case and `pushC = 200`
  amortized, scaling `46` to `100`).
* `prePass_ft_eq_info`, `prePass_pool_rep_of_bf`, `prePass_forest_congr_of_mid`,
  `prePass_wait_congr`: shared cost/result, pool, potential, and waiting-list transport helpers.
* `prePass_push_caps`: root-pool push capacity bounds and `cntOld < 2 ^ descFieldBits P`.
* `prePass_extTabValid_snoc_fresh`: extends `ExtTabValid` by appending the fresh root-pool entry
  `⟨1, cntOld, 0, 0⟩` at index `k`.

## Implementation notes

* Also exposes the pointwise unfolding lemmas `prePassCounts_self` and `prePassCounts_ne` for
  `prePassCounts`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure.WordRAM.AddressSpace Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open BitPackedArray Bitstream ClmulTabProg DeleteOps DfsCoordSpec InnerStorageWait Layout Ops
open RootPool RootStorage SubtreeHarvest SubtreeRebuild SubtreeSample SubtreeSpace UpdateOps ValPerm
open TreeSchedule.SeedAssignment (mem_activeAt_iff)
open scoped BigOperators

private abbrev pdRes {α : Type} (s : Memory.State) (p : Memory.Prog α) : α :=
  (Memory.spec 0).clientResult s p
private abbrev pdSt {α : Type} (s : Memory.State) (p : Memory.Prog α) : Memory.State :=
  (Memory.spec 0).clientState s p

/-- Post-push root-pool count vector at `2 ≤ ℓ₀`: increments bucket `u₁` by `1` when `op = 1`
(while `readRootCount` in `.rootMeta` stays unchanged) and equals `rootCountsOf fe mem` else. -/
@[expose] def prePassCounts (fe : RootForestEnv) (op u₁ : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  if op = 1 then Function.update (rootCountsOf fe mem) u₁ (readRootCount fe mem u₁ + 1)
  else rootCountsOf fe mem

/-- Value of `prePassCounts` at root `u₁ < fe.numRoots`. -/
theorem prePassCounts_self {fe : RootForestEnv} {op u₁ : ℕ} {mem : ℕ → ℕ}
    (hu : u₁ < fe.numRoots) :
    prePassCounts fe op u₁ mem u₁ =
      readRootCount fe mem u₁ + (if op = 1 then 1 else 0) := by
  dsimp only [prePassCounts]
  by_cases hop : op = 1
  · rw [ite_eq_left hop, ite_eq_left hop, Function.update_self]
  · rw [ite_eq_right hop, ite_eq_right hop, Nat.add_zero, rootCountsOf, ite_eq_left hu]

/-- Value of `prePassCounts` at any bucket `u ≠ u₁`. -/
theorem prePassCounts_ne {fe : RootForestEnv} {op u₁ u : ℕ} {mem : ℕ → ℕ} (hne : u ≠ u₁) :
    prePassCounts fe op u₁ mem u = rootCountsOf fe mem u := by
  dsimp only [prePassCounts]
  by_cases hop : op = 1
  · rw [ite_eq_left hop, Function.update_of_ne hne]
  · rw [ite_eq_right hop]

/-- Extend `ExtTabValid` from `(cntOld, k)` to `(cntOld + 1, k + 1)` when `extTab[k]` holds the
fresh level-1 root-pool entry `⟨1, cntOld, 0, 0⟩`. -/
theorem prePass_extTabValid_snoc_fresh {P : TreeSchedule} {dec : SlotDecodeCfg}
    {ℓ₀ cntOld k : ℕ} {mem : ℕ → ℕ} (h2₀ : 2 ≤ ℓ₀) (hk : k + 1 ≤ 2 * P.delta ℓ₀ + 2)
    (hv : ExtTabValid P dec ℓ₀ cntOld k mem) (hlast : readExtEntry dec mem k = ⟨1, cntOld, 0, 0⟩) :
    ExtTabValid P dec ℓ₀ (cntOld + 1) (k + 1) mem := by
  have hl : readExtSlotLvl dec mem k = 1 := congrArg ExtEntry.jExt hlast
  have hs : readExtSlotIdx dec mem k = cntOld := congrArg ExtEntry.sExt hlast
  refine ⟨hk, fun i hi => ?_, fun i₁ h1 i₂ h2 hle hse => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · obtain ⟨a1, a2, a3, a4⟩ := hv.entry_valid i hlt
      exact ⟨a1, a2, fun hm => (a3 hm).trans (Nat.lt_succ_self _), a4⟩
    · exact ⟨by omega, by omega, fun _ => by omega, fun h2 => by omega⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h1' | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2' | rfl
    · exact hv.entry_inj i₁ h1' i₂ h2' hle hse
    · obtain ⟨_, _, hc, _⟩ := hv.entry_valid i₁ h1'
      exact absurd (hse.trans hs) (Nat.ne_of_lt (hc (hle.trans hl)))
    · obtain ⟨_, _, hc, _⟩ := hv.entry_valid i₂ h2'
      exact absurd (hse.symm.trans hs) (Nat.ne_of_lt (hc (hle.symm.trans hl)))
    · rfl

private abbrev mkDrainEnv (e : PrePassEnv) (dec : SlotDecodeCfg) (em : EmitCoordEnv) :
    DrainWaitEnv :=
  let ns := e.qe.coordOne.sub.ns
  ⟨e.qe.coordOne.fe, waitParamsOfSub ns, ns.ip, sub3ParamsOfSub ns, e.workPathOff, dec, em⟩

private def maybePushProg : ℕ × (RootPoolEnv × (ℕ × ℕ)) → Memory.Prog Unit
  | (op, (pe, (u1, cntOld))) =>
    if op = 1 then poolPushBackGenProg (pe, (u1, (cntOld, 0))) else pure ()

private theorem realizesBounded_maybePush :
    RealizesBounded .exact maybePushProg encode encode
      (fun w (op, (pe, (u1, cntOld))) s =>
        2 ≤ w ∧ (op = 1 → PoolPushBackPre w (pe, (u1, (cntOld, 0))) s)) (fun _ _ => 0) := by
  realize [realizesBounded_poolPushBackGen]
  all_goals
    rcases d with ⟨op, pe, u1, cntOld⟩
    obtain ⟨hw2, hp⟩ := h
    have h4 : 4 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw2
    first | exact hp (by assumption) | wram_omega

private def maybeWriteFreshExtProg : ℕ × ((SlotDecodeCfg × ℕ) × ℕ) → Memory.Prog ℕ
  | (op, ((dec, wLen), cntOld)) =>
    if op = 1 then do
      writeExtEntryGenProg ((dec, wLen), ⟨1, cntOld, 0, 0⟩)
      pure (wLen + 1)
    else pure wLen

private theorem realizesBounded_maybeWriteFreshExt :
    RealizesBounded .exact maybeWriteFreshExtProg encode encode
      (fun w (op, ((dec, wLen), _)) s =>
        2 ≤ w ∧ (op = 1 → WriteExtEntryPre w dec wLen s ∧ Fits w (wLen + 1))) (fun _ _ => 0) := by
  realize [realizesBounded_writeExtEntryGen]
  all_goals
    rcases d with ⟨op, ⟨dec, wLen⟩, cntOld⟩
    obtain ⟨hw2, hrest⟩ := h
    have h4 : 4 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw2
    first | exact (hrest (by assumption)).1 | exact (hrest (by assumption)).2 | wram_omega

/-- Non-exposed `2 ≤ ℓ₀` stage: read `cntOld`, optionally push a zero root-pool slot, drain
`WaitingList(ℓ₀, u₀)` and strict ancestors, and optionally append `⟨1, cntOld, 0, 0⟩`. -/
def prePassPushDrainProg :
    (PrePassInput × PrePassPhase1Out) × PrePassPhase2Out → Memory.Prog (ℕ × ℕ)
  | ((inp, p1), p2) => do
    let e := inp.env
    let cntOld ← readRootHdrGenProg (e.qe.coordOne.fe, 2 * p1.rootU1)
    maybePushProg (inp.args.opMode, (p2.dec.pool, (p1.rootU1, cntOld)))
    let we0 ← buildNodeWaitEnvGenProg
      ((waitParamsOfSub e.qe.coordOne.sub.ns, inp.args.lvl0), p1.subRoot)
    let wLen ← readBitsAtGenProg ⟨we0.streamBase, we0.waitBitOff, we0.cntBits, we0.w⟩
    let em := prePassEmitEnv e inp.args.lvl0 p1.subRoot p2.lv
    let e2 ← drainWaitRootLoopGenProg ⟨mkDrainEnv e p2.dec em, we0, p2.emit0, wLen⟩
    let extLen ← maybeWriteFreshExtProg (inp.args.opMode, ((p2.dec, wLen), cntOld))
    pure (e2, extLen)

/-- Non-exposed safety domain for `prePassPushDrainProg`. -/
def PrePassPushDrainPre (w : ℕ) :
    (PrePassInput × PrePassPhase1Out) × PrePassPhase2Out → Memory.State → Prop
  | ((inp, p1), p2), s =>
    let e := inp.env
    let pH := readRootHdrGenProg (e.qe.coordOne.fe, 2 * p1.rootU1)
    let cntOld := pdRes s pH
    let s₁ := pdSt s pH
    let s₂ := pdSt s₁ (maybePushProg (inp.args.opMode, (p2.dec.pool, (p1.rootU1, cntOld))))
    let pW := buildNodeWaitEnvGenProg
      ((waitParamsOfSub e.qe.coordOne.sub.ns, inp.args.lvl0), p1.subRoot)
    let we0 := pdRes s₂ pW
    let s₃ := pdSt s₂ pW
    let pL := readBitsAtGenProg ⟨we0.streamBase, we0.waitBitOff, we0.cntBits, we0.w⟩
    let wLen := pdRes s₃ pL
    let s₄ := pdSt s₃ pL
    let em := prePassEmitEnv e inp.args.lvl0 p1.subRoot p2.lv
    let pDr := drainWaitRootLoopGenProg ⟨mkDrainEnv e p2.dec em, we0, p2.emit0, wLen⟩
    3 ≤ w ∧ Fits w (6 * e.qe.coordOne.sub.ns.ip.descFieldBits + 1) ∧ Fits w (2 * p1.rootU1) ∧
    ReadRootHdrPre w (e.qe.coordOne.fe, 2 * p1.rootU1) s ∧
    (inp.args.opMode = 1 → PoolPushBackPre w (p2.dec.pool, (p1.rootU1, (cntOld, 0))) s₁) ∧
    BuildNodeWaitEnvPre w ((waitParamsOfSub e.qe.coordOne.sub.ns, inp.args.lvl0), p1.subRoot) s₂ ∧
    BitAccessPre w ⟨we0.streamBase, we0.waitBitOff, we0.cntBits, we0.w⟩ s₃ ∧
    DrainWaitRootLoopPre w ⟨mkDrainEnv e p2.dec em, we0, p2.emit0, wLen⟩ s₄ ∧
    (inp.args.opMode = 1 → WriteExtEntryPre w p2.dec wLen (pdSt s₄ pDr) ∧ Fits w (wLen + 1))

/-- Uniform `RealizesBounded .exact` (`work = 0`) certificate for `prePassPushDrainProg`. -/
theorem realizesBounded_prePassPushDrain :
    RealizesBounded .exact prePassPushDrainProg encode encode PrePassPushDrainPre
      (fun _ _ => 0) := by
  realize [realizesBounded_readRootHdrGen, realizesBounded_maybePush,
    realizesBounded_buildNodeWaitEnvGen, realizesBounded_readBitsAtGen,
    realizesBounded_drainWaitRootLoopGen, realizesBounded_maybeWriteFreshExt]
  all_goals
    rcases d with ⟨⟨inp, p1⟩, p2⟩
    obtain ⟨hw3, hst, h2u, hhdr, hpu, hwe, hwl, hdr, hwr⟩ := h
    have h8 : 8 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw3
    first
    | exact hhdr | exact hpu | exact hwe | exact hwl | exact hdr
    | exact hwr | omega

section Spec
variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Extract `memoryCost p s ≤ c` and exact `(result, state)` from a singleton `FramedTriple`. -/
theorem prePass_ft_eq_info {α : Type} {w c : ℕ} {s s' : Memory.State} {p : Memory.Prog α}
    {r : α} {S : Set ℕ} (hft : Memory.FramedTriple w s p c S fun x t => x = r ∧ t = s') :
    memoryCost p s ≤ c ∧ (Memory.spec 0).clientResult s p = r ∧
    (Memory.spec 0).clientState s p = s' :=
  let ⟨_, hmc, _, hr, hs⟩ := framedTriple_iff_realization.mp hft
  ⟨hmc, hr, hs⟩

private theorem pd_meta_le_wth {h : ValidRegime U V n R p_min q_min p_max q_max} :
    metaRegionOffOf (canonicalSchedule h) ≤ workTmpHdrOffOf (canonicalSchedule h) :=
  let r := canonical_region_order h
  r.m_s3.trans (r.s3_l2.trans (r.l2_lsh.trans r.lsh_lt_wth.le))

/-- Root-pool push capacity bounds and `cntOld < 2 ^ descFieldBits P` at `opMode = 1`. -/
theorem prePass_push_caps {h : ValidRegime U V n R p_min q_min p_max q_max} {w base padCard : ℕ}
    {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {d : (canonicalSchedule h).PaddedDict}
    {storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ} {mem : ℕ → ℕ}
    (hrep : TreeMemRep h w base scheme st padCard mem)
    (hwfp : st.WellFormedPadded scheme d storeLvl) (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (hcap : ((canonicalSchedule h).paddedDom d).card < (canonicalSchedule h).cap)
    (hload : (st.seeds.activeAt ((canonicalSchedule h).paddedDom d) 1
      (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁).card <
      (canonicalSchedule h).nHigh 1) :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w base).fe
    readRootCount fe mem u₁.val + 1 ≤ P.tableCap 1 ∧
    (∑ u ∈ Finset.range (rootPoolEnv fe).numRoots, rootCountsOf fe mem u) + 1 ≤ P.rootValPoolCap ∧
    readRootCount fe mem u₁.val < 2 ^ descFieldBits P := by
  intro P fe
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hcu (u : Fin (P.numNodes 1)) : readRootCount fe mem u.val =
      (st.roots u).table.tableMeta.dom.card := hrep.rootRep.count_eq_card_dom u
  have hru := TreeSchedule.TreeState.card_root_dom_add_eq hwfp u₁
  have hsum_eq : ∑ u ∈ Finset.range (rootPoolEnv fe).numRoots, rootCountsOf fe mem u =
      ∑ u : Fin (P.numNodes 1), (st.roots u).table.tableMeta.dom.card := by
    rw [show (rootPoolEnv fe).numRoots = 2 * P.numNodes 1 from rfl,
      ← Finset.sum_subset (f := rootCountsOf fe mem)
        (Finset.range_mono (Nat.le_mul_of_pos_left (P.numNodes 1) Nat.two_pos))
        (fun u _ hn => ite_eq_right (fun hlt => hn (Finset.mem_range.mpr hlt))),
      ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun u _ => (ite_eq_left u.isLt).trans (hcu u)
  have htot : (∑ u : Fin (P.numNodes 1), (st.roots u).table.tableMeta.dom.card) +
      P.numNodes 2 * P.nLow 2 = (P.paddedDom d).card := by
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl fun u _ =>
      TreeSchedule.TreeState.card_root_dom_add_eq hwfp u
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, ← Nat.mul_assoc,
      ← P.numNodes_succ 1] at hs
    rw [hs, Finset.card_eq_sum_card_fiberwise (f := st.seeds.nodeAt 1 h1d) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ => congrArg Finset.card ?_
    ext x
    simp only [mem_activeAt_iff, Finset.mem_filter]
    exact Iff.rfl
  have hact_le : (st.seeds.activeAt (P.paddedDom d) 1 h1d u₁).card ≤ (P.paddedDom d).card :=
    Finset.card_le_card fun _ hx => (mem_activeAt_iff.mp hx).1
  have hcap_fb : P.cap ≤ 2 ^ descFieldBits P := by
    have h2n := h.two_mul_n_le_univ
    rw [canonicalSchedule_cap h]
    exact (show n ≤ U by omega).trans
      ((canonicalSchedule_univ h).symm.trans_le (Nat.le_pow_clog Nat.one_lt_two _))
  have htc : P.tableCap 1 = P.nHigh 1 - P.branchFactor 1 * P.nLow 2 := ite_eq_left rfl
  have hcu1 := hcu u₁
  dsimp only [TreeSchedule.rootValPoolCap, P] at hsum_eq htot hact_le hcap_fb htc ⊢
  omega

section Framed
variable {h : ValidRegime U V n R p_min q_min p_max q_max} {w base : ℕ}

/-- Transport `RootPoolRep` across a pool-preserving `PrePassBitFrame` (`op = 3`). -/
theorem prePass_pool_rep_of_bf {ℓ₀ : ℕ} {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
    {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {s s' : Memory.State} (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hmod : Memory.Modifies (subtreeStepModSet h w base) s s')
    (hbf : PrePassBitFrame h w base ℓ₀ 3 u₀ s.mem s'.mem)
    (hpool : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts vals s.mem) :
    RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts vals s'.mem :=
  (sharedRootPoolRep_core_iff h hU hV le_rfl cnts vals s'.mem).mpr
    (prePassFp_preserves_pool hℓ₀ (fun ⟨_, h1⟩ => by omega) (hbf.to_coreModifies hℓ₀ hmod hfr)
      ((sharedRootPoolRep_core_iff h hU hV le_rfl cnts vals s.mem).mp hpool))

/-- Agreement on `[forestBitOffOf P, leafSlotsBaseOffOf h)` preserves root counts and potentials. -/
theorem prePass_forest_congr_of_mid {m m' : ℕ → ℕ}
    (hmid : ∀ o wd, forestBitOffOf (canonicalSchedule h) ≤ o → o + wd ≤ leafSlotsBaseOffOf h →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w m' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w m) :
    let fe := (canonicalTreeLayout h w base).fe
    (rootCountsOf fe m' = rootCountsOf fe m ∧
      ∀ u < fe.numRoots, readRootCount fe m' u = readRootCount fe m u) ∧
    rootForestPot fe m' = rootForestPot fe m ∧
    (∀ c, rootPoolPot (rootPoolEnv fe) c m' = rootPoolPot (rootPoolEnv fe) c m) ∧
    (∀ c, prePassForestPot fe c m' = prePassForestPot fe c m) := by
  intro fe
  obtain ⟨_, _, _, _, hpo_pv, _⟩ := rootOff_le fe
  have hpv_sl : rootPoolValOff fe ≤ leafSlotsBaseOffOf h :=
    ((Nat.le_add_right _ _).trans_eq (rootPoolVal_add_eq h)).trans (canonical_region_order h).pay_sl
  have hmeta (o wd : ℕ) (hl : fe.forestBitOff ≤ o) (hu : o + wd ≤ rootPoolOff fe) :=
    hmid o wd hl (hu.trans (hpo_pv.trans hpv_sl))
  have hdir (o : ℕ) (hl : rootPoolOff fe ≤ o) (hu : o + fe.ptrBits ≤ rootPoolValOff fe) :=
    hmid o fe.ptrBits ((prePass_fbo_le_rootPoolOff fe).trans hl) (hu.trans hpv_sl)
  obtain ⟨hcs, hhdr, _, _⟩ := pool_write_frame (w := w) (fe := fe) rfl hmeta
  refine ⟨⟨hcs, fun u hu => (hhdr u hu).1⟩, ?_,
    fun c => prePass_rootPoolPot_congr c hdir, fun c => prePassForestPot_congr c hmeta hdir⟩
  change prePassForestPot fe (rootCountsOf fe m') m' = prePassForestPot fe (rootCountsOf fe m) m
  rw [hcs]
  exact prePassForestPot_congr _ hmeta hdir

/-- Transport `WaitingListRep` across agreement on slices ending below `workTmpHdrOffOf P`. -/
theorem prePass_wait_congr {m : ℕ} {h2m : 2 ≤ m} {hmd : m ≤ (canonicalSchedule h).depth}
    {u : Fin ((canonicalSchedule h).numNodes m)} {m₀ m₁ : ℕ → ℕ}
    {wl : WaitingList ((canonicalSchedule h).idBits m) ((canonicalSchedule h).idBits (m - 1))
      ((canonicalSchedule h).waitCap m)}
    (hlo : ∀ o wd, o + wd ≤ workTmpHdrOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w m₁ =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w m₀)
    (hrep : WaitingListRep (nodeWaitEnv (canonicalSchedule h) w
      (canonicalTreeLayout h w base).mm.streamBase m u.val) wl m₀) :
    WaitingListRep (nodeWaitEnv (canonicalSchedule h) w
      (canonicalTreeLayout h w base).mm.streamBase m u.val) wl m₁ :=
  hrep.congr fun _ _ _ hu => hlo _ _ (hu.trans
    ((waitSlice_bounds_canonical _ w _ m h2m hmd u).2.trans pd_meta_le_wth))

private theorem maybePush_spec {ℓ₀ op : ℕ} {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)} (h2₀ : 2 ≤ ℓ₀) {vals₀ : ℕ → ℕ → ℕ}
    {s_pre s₂ : Memory.State} (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfr₂ : base + totalSpaceWords h w ≤ s₂.frontier) (hwf₂ : Memory.WellFormed w s₂) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let fe := tl.fe
    let pe := rootPoolEnv fe
    let cntOld := readRootCount fe s_pre.mem u₁.val
    let cp := prePassCounts fe op u₁.val s_pre.mem
    let prog := maybePushProg (op, (pe, (u₁.val, cntOld)))
    RootPoolRep V pe (rootCountsOf fe s_pre.mem) vals₀ s₂.mem →
    (∀ u < P.numNodes 1, ∀ i < readRootCount fe s_pre.mem u,
      vals₀ u i = readPoolSlot pe s_pre.mem (poolSlotOf pe s_pre.mem u i)) →
    (op = 1 → cntOld + 1 ≤ P.tableCap 1 ∧
      (∑ u ∈ Finset.range pe.numRoots, rootCountsOf fe s_pre.mem u) + 1 ≤ P.rootValPoolCap) →
    (op = 1 → PoolPushBackPre w (pe, (u₁.val, (cntOld, 0))) s₂) ∧
    Memory.FramedTriple w s₂ prog (if op = 1 then 46 * P.rootSlabSize + 46 else 0)
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w))
      fun () t => t.frontier = s₂.frontier ∧ Memory.WellFormed w t ∧
        memoryCost prog s₂ + prePassForestPot fe cp t.mem ≤
          prePassForestPot fe (rootCountsOf fe s_pre.mem) s₂.mem + (if op = 1 then 200 else 0) ∧
        (∀ o wd, (o + wd ≤ rootPoolOff fe ∨ payloadBaseOffOf h ≤ o) →
          readBitsAt tl.mm.streamBase o wd w t.mem = readBitsAt tl.mm.streamBase o wd w s₂.mem) ∧
        PrePassBitFrame h w base ℓ₀ op u₀ s₂.mem t.mem ∧
        ∃ vp, RootPoolRep V pe cp vp t.mem ∧
          (∀ u < P.numNodes 1, ∀ i < readRootCount fe s_pre.mem u,
            vp u i = readPoolSlot pe s_pre.mem (poolSlotOf pe s_pre.mem u i)) ∧
          (op = 1 → vp u₁.val cntOld = 0) := by
  intro P tl fe pe cntOld cp prog hpool₂ hvals₀ hcaps
  by_cases ho : op = 1
  · subst ho
    obtain ⟨hcr, hcp⟩ := hcaps rfl
    have hrf := canonical_rootForestEnvValid h hU hV hfr₂
    have hptr := rootPoolPtrBounds_of_valid hrf
    have hu_p : u₁.val < pe.numRoots := lt_rootPoolEnv_numRoots (fe := fe) u₁.isLt
    have hce : cntOld = rootCountsOf fe s_pre.mem u₁.val := (ite_eq_left u₁.isLt).symm
    have hft := poolPushBack_framedTriple hrf.pool hwf₂ hrf.frontier_le hptr hpool₂ hu_p hce
      hcr hcp h.val_pos
    dsimp only [prog, maybePushProg, cp, prePassCounts]
    simp only [↓reduceIte]
    refine ⟨fun _ => ⟨_, _, _, _, hrf.pool, hrf.frontier_le, hptr, hpool₂, hu_p, hce, hcr, hcp,
        h.val_pos⟩, hft.mono le_rfl fun () t ⟨hfr, hwf, ham, hpr, hout⟩ => ?_⟩
    have hfr_p (o wd : ℕ) (hd : o + wd ≤ rootPoolOff fe ∨ payloadBaseOffOf h ≤ o) :=
      hout o wd (hd.imp id fun hl => Or.inr ((rootPoolVal_add_eq h).le.trans hl))
    obtain ⟨_, hhdr, _, _⟩ :=
      pool_write_frame (w := w) (fe := fe) rfl fun o wd _ hu => hfr_p o wd (Or.inl hu)
    have hins : ∑ u ∈ Finset.range fe.numRoots, readRootInsCount fe t.mem u =
        ∑ u ∈ Finset.range fe.numRoots, readRootInsCount fe s₂.mem u :=
      Finset.sum_congr rfl fun u hu => (hhdr u (Finset.mem_range.mp hu)).2
    refine ⟨hfr, hwf, ?_, hfr_p,
      fun o wd _ _ _ _ hpl _ => hfr_p o wd (hpl.resolve_left (not_not.mpr ⟨h2₀, rfl⟩)),
      _, hpr, fun u hu i hi => ?_, fun _ => by rw [Function.update_self, Function.update_self]⟩
    · dsimp only [prePassForestPot]
      rw [hins]
      dsimp only [pe, cntOld, fe, tl] at ham ⊢
      omega
    · by_cases hue : u = u₁.val
      · subst hue
        rw [Function.update_self, Function.update_of_ne (Nat.ne_of_lt hi)]
        exact hvals₀ u₁.val hu i hi
      · rw [Function.update_of_ne hue]
        exact hvals₀ u hu i hi
  · dsimp only [prog, maybePushProg, cp, prePassCounts]
    simp only [ho, ↓reduceIte, memoryCost_pure, Nat.zero_add, Nat.add_zero]
    exact ⟨False.elim, .pure ⟨rfl, hwf₂, le_rfl, fun _ _ _ => rfl,
      fun _ _ _ _ _ _ _ _ => rfl, vals₀, hpool₂, hvals₀, False.elim⟩⟩

private theorem maybeWriteFreshExt_spec {ℓ₀ rootU1 subRoot op wLen cntOld : ℕ} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier) (hwf : Memory.WellFormed w s)
    (hwl : op = 1 → wLen + 1 ≤ workMaxSubtreeItems (canonicalSchedule h) ∧
      cntOld < 2 ^ descFieldBits (canonicalSchedule h)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let dec := mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 subRoot
    let eo := workRootOverflowSlotsOffOf P
    let fb := descFieldBits P
    (op = 1 → WriteExtEntryPre w dec wLen s ∧ Fits w (wLen + 1)) ∧
    Memory.FramedTriple w s (maybeWriteFreshExtProg (op, ((dec, wLen), cntOld)))
      (if op = 1 then 16 else 0)
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      fun extLen t => extLen = wLen + (if op = 1 then 1 else 0) ∧
        t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
        (op = 1 → readExtEntry dec t.mem wLen = ⟨1, cntOld, 0, 0⟩) ∧
        ∀ o wd, (o + wd ≤ eo + wLen * (4 * fb) ∨ eo + (wLen + 1) * (4 * fb) ≤ o) →
          readBitsAt tl.mm.streamBase o wd w t.mem = readBitsAt tl.mm.streamBase o wd w s.mem := by
  intro P tl dec eo fb
  by_cases ho : op = 1
  · subst ho
    obtain ⟨hcap, hcnt_fb⟩ := hwl rfl
    have pf := canonical_preForest_ctx h hU
    have hfit : Fits w (wLen + 1) :=
      ((hcap.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide : 0 < 4) pf.fb_pos))).trans
        ((Nat.le_add_left _ _).trans (canonical_prePassWorkOrder h).ext_forest)).trans_lt pf.fit_fbo
    obtain ⟨hwp, hwft⟩ := writeExtEntry_canonical_spec (ℓ₀ := ℓ₀) (rootU1 := rootU1)
      (subRoot := subRoot) (idx := wLen) hU (canonical_forest_frontier hfr) hwf hcap
      ⟨1, cntOld, 0, 0⟩
      (Nat.one_lt_two_pow (Nat.one_le_iff_ne_zero.mp pf.fb_pos)) hcnt_fb (Nat.two_pow_pos _)
      (Nat.two_pow_pos _)
    dsimp only [maybeWriteFreshExtProg]
    simp only [↓reduceIte]
    exact ⟨fun _ => ⟨hwp, hfit⟩, hwft.call (c₂ := 0) subset_rfl fun _ _ hp _ =>
      .pure ⟨rfl, hp.frontier_eq, hp.wf, fun _ => hp.read_eq, hp.outside_eq⟩⟩
  · dsimp only [maybeWriteFreshExtProg]
    simp only [ho, ↓reduceIte, Nat.add_zero]
    exact ⟨False.elim, .pure ⟨rfl, rfl, hwf, False.elim, fun _ _ _ => rfl⟩⟩

end Framed

/-- Shared waiting-list, strict-ancestor query, and `opMode = 1` push-capacity obligations for
`prePassPushDrain_spec` (all indexed over `S_pre`, not `S_new`). -/
structure PrePassDrainSem (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base ℓ₀ op : ℕ) (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st_pre : (canonicalSchedule h).TreeState)
    (S_pre : Finset (Fin (canonicalSchedule h).paddedUniv))
    (sl_pre : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) (mem_pre : ℕ → ℕ) : Prop where
  wl0_inv : WaitListActiveInv st_pre.seeds S_pre sl_pre ℓ₀ h2₀ hℓ₀ u₀ ∅
    (st_pre.nodeWait ℓ₀ h2₀ hℓ₀ u₀)
  anc_inv : ∀ (m : ℕ) (h2m : 2 ≤ m) (hm_lt : m < ℓ₀),
    WaitListActiveInv st_pre.seeds S_pre sl_pre m h2m (hm_lt.le.trans hℓ₀)
      ((canonicalSchedule h).ancestorAt hm_lt.le u₀) ∅
      (st_pre.nodeWait m h2m (hm_lt.le.trans hℓ₀) ((canonicalSchedule h).ancestorAt hm_lt.le u₀))
  query_wait : ∀ y ∈ st_pre.seeds.activeAt S_pre ℓ₀ hℓ₀ u₀, ∀ hsl_lt : sl_pre y < ℓ₀,
    ∃ hsl1 : 1 ≤ sl_pre y,
      st_pre.nodeQuery scheme (sl_pre y) hsl1 (hsl_lt.le.trans hℓ₀)
        ((canonicalSchedule h).ancestorAt hsl_lt.le u₀)
        (st_pre.seeds.idAt (sl_pre y) hsl1 (hsl_lt.le.trans hℓ₀) y) =
        some (st_pre.seeds.quotAt (sl_pre y) hsl1 (hsl_lt.le.trans hℓ₀) y, valOf y)
  push_caps : op = 1 →
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w base).fe
    let u₁ := P.ancestorAt (Nat.one_le_of_lt h2₀) u₀
    readRootCount fe mem_pre u₁.val + 1 ≤ P.tableCap 1 ∧
    (∑ u ∈ Finset.range (rootPoolEnv fe).numRoots, rootCountsOf fe mem_pre u) + 1 ≤
      P.rootValPoolCap ∧ readRootCount fe mem_pre u₁.val < 2 ^ descFieldBits P

/-- Bundled canonical context for `prePassPushDrain_spec` at `2 ≤ ℓ₀ ≤ depth`. -/
structure PrePassPushDrainCtx (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base padCard ℓ₀ : ℕ) (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st_pre : (canonicalSchedule h).TreeState)
    (S_pre : Finset (Fin (canonicalSchedule h).paddedUniv))
    (sl_pre : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) (a : PrePassArgs) (p1 : PrePassPhase1Out)
    (p2 : PrePassPhase2Out) (acc₀ : List (EmittedRec (canonicalSchedule h)))
    (s_pre s₂ : Memory.State) : Prop where
  u_le : U ≤ 2 ^ w
  fr_pre : base + totalSpaceWords h w ≤ s_pre.frontier
  fr_eq : s₂.frontier = s_pre.frontier
  wf : Memory.WellFormed w s₂
  rep_pre : TreeMemRep h w base scheme st_pre padCard s_pre.mem
  ready : SeedsAndDescReady h w base st_pre.seeds s₂.mem
  lvl_eq : a.lvl0 = ℓ₀
  ru_eq : p1.rootU1 = ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val
  sr_eq : p1.subRoot = u₀.val
  dec_eq : p2.dec = mkCanonicalSlotDecodeCfg h w base ℓ₀
    ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val u₀.val
  lv_eq : p2.lv = valLowBitsOf h
  emit0_eq : p2.emit0 = acc₀.length
  acc_le_one : acc₀.length ≤ 1
  acc_ok : EmitPrefixOk h w base ℓ₀ hℓ₀ st_pre.seeds u₀ s₂.mem acc₀
  mod_p2 : Memory.Modifies (subtreeStepModSet h w base) s_pre s₂
  bf_p2 : PrePassBitFrame h w base ℓ₀ 3 u₀ s_pre.mem s₂.mem
  lo_p2 : ∀ o wd, o + wd ≤ workTmpHdrOffOf (canonicalSchedule h) →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w s₂.mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w s_pre.mem
  hi_p2 : ∀ o wd, forestBitOffOf (canonicalSchedule h) ≤ o →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w s₂.mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w s_pre.mem
  wp_nodes : ∀ (m : ℕ) (_ : 2 ≤ m) (hm_lt : m < ℓ₀),
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase
      (workPathBitOff (nodeSubEnvOf (canonicalTreeLayout h w base)) m 0)
      (descFieldBits (canonicalSchedule h)) w s₂.mem =
      ((canonicalSchedule h).ancestorAt hm_lt.le u₀).val
  inj_le : ∀ (m : ℕ) (h2m : 2 ≤ m) (hm_le : m ≤ ℓ₀),
    Set.InjOn (st_pre.seeds.idAt m (Nat.one_le_of_lt h2m) (hm_le.trans hℓ₀))
      (st_pre.seeds.activeAt S_pre m (hm_le.trans hℓ₀)
        ((canonicalSchedule h).ancestorAt hm_le u₀))
  sem : PrePassDrainSem h w base ℓ₀ a.opMode h2₀ hℓ₀ scheme st_pre S_pre sl_pre valOf u₀ s_pre.mem

/-- Post-push pool values, drained key list `ys`, emitted prefix, and `extTab` witness bundle. -/
structure PrePassPushDrainData (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base ℓ₀ op : ℕ) (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (st_pre : (canonicalSchedule h).TreeState)
    (S_pre : Finset (Fin (canonicalSchedule h).paddedUniv))
    (sl_pre : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) (acc₀ : List (EmittedRec (canonicalSchedule h)))
    (mem_pre mem₃ : ℕ → ℕ) (ee : ℕ × ℕ) (vals_pre : ℕ → ℕ → ℕ)
    (ys : List (Fin (canonicalSchedule h).paddedUniv)) : Prop where
  pool_rep : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w base).fe)
    (prePassCounts (canonicalTreeLayout h w base).fe op
      ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val mem_pre) vals_pre mem₃
  vals_agree : ∀ u < (canonicalSchedule h).numNodes 1,
    ∀ i < readRootCount (canonicalTreeLayout h w base).fe mem_pre u,
      vals_pre u i = readPoolSlot (rootPoolEnv (canonicalTreeLayout h w base).fe) mem_pre
        (poolSlotOf (rootPoolEnv (canonicalTreeLayout h w base).fe) mem_pre u i)
  vals_fresh : op = 1 → vals_pre ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val
    (readRootCount (canonicalTreeLayout h w base).fe mem_pre
      ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val) = 0
  ys_nodup : ys.Nodup
  ys_le_wc : ys.length ≤ (canonicalSchedule h).waitCap ℓ₀
  ys_toFinset : ys.toFinset = (st_pre.seeds.activeAt S_pre ℓ₀ hℓ₀ u₀).filter fun k => sl_pre k < ℓ₀
  e2_eq : ee.1 = acc₀.length + ys.length
  ext_eq : ee.2 = ys.length + if op = 1 then 1 else 0
  emit_ok : EmitPrefixOk h w base ℓ₀ hℓ₀ st_pre.seeds u₀ mem₃
    (acc₀ ++ drainedEmitRecs (canonicalSchedule h) ℓ₀ valOf ys)
  drained_ext : DrainedExtPrefix h w base ℓ₀ hℓ₀ st_pre vals_pre mem_pre mem₃ u₀ sl_pre valOf ys
  ys_ids : ys.map (st_pre.seeds.idAt ℓ₀ (Nat.one_le_of_lt h2₀) hℓ₀) =
    (st_pre.nodeWait ℓ₀ h2₀ hℓ₀ u₀).entries.map Prod.fst
  fresh_ext : op = 1 → readExtEntry (mkCanonicalSlotDecodeCfg h w base ℓ₀
      ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val u₀.val) mem₃ ys.length =
    ⟨1, readRootCount (canonicalTreeLayout h w base).fe mem_pre
      ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val, 0, 0⟩

/-- Postcondition of `prePassPushDrain_spec`. -/
structure PrePassPushDrainPost (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base ℓ₀ : ℕ) (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (st_pre : (canonicalSchedule h).TreeState)
    (S_pre : Finset (Fin (canonicalSchedule h).paddedUniv))
    (sl_pre : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) (a : PrePassArgs) (p1 : PrePassPhase1Out)
    (p2 : PrePassPhase2Out) (acc₀ : List (EmittedRec (canonicalSchedule h)))
    (s_pre s₂ : Memory.State) (ee : ℕ × ℕ) (s₃ : Memory.State) : Prop where
  fr_eq : s₃.frontier = s_pre.frontier
  wf : Memory.WellFormed w s₃
  ready : SeedsAndDescReady h w base st_pre.seeds s₃.mem
  bf : PrePassBitFrame h w base ℓ₀ a.opMode u₀ s₂.mem s₃.mem
  low_eq : ∀ o wd, o + wd ≤ waitRegionOffOf (canonicalSchedule h) →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w s₃.mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w s_pre.mem
  mid_eq : ∀ o wd, metaRegionOffOf (canonicalSchedule h) ≤ o →
    o + wd ≤ workTmpHdrOffOf (canonicalSchedule h) →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w s₃.mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w s_pre.mem
  wp_eq : ∀ m ≤ (canonicalSchedule h).depth, ∀ fld < 4,
    let tl := canonicalTreeLayout h w base
    readBitsAt tl.mm.streamBase (workPathBitOff (nodeSubEnvOf tl) m fld)
      (descFieldBits (canonicalSchedule h)) w s₃.mem =
    readBitsAt tl.mm.streamBase (workPathBitOff (nodeSubEnvOf tl) m fld)
      (descFieldBits (canonicalSchedule h)) w s₂.mem
  meta_eq : ∀ o wd, forestBitOffOf (canonicalSchedule h) ≤ o →
    o + wd ≤ rootPoolOff (canonicalTreeLayout h w base).fe →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w s₃.mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w s_pre.mem
  pay_ge_eq : ∀ o wd, payloadBaseOffOf h ≤ o →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w s₃.mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w s_pre.mem
  wl0_empty : WaitingListRep (nodeWaitEnv (canonicalSchedule h) w
      (canonicalTreeLayout h w base).mm.streamBase ℓ₀ u₀.val)
    (WaitingList.empty ((canonicalSchedule h).idBits ℓ₀) ((canonicalSchedule h).idBits (ℓ₀ - 1))
      ((canonicalSchedule h).waitCap ℓ₀)) s₃.mem
  anc_ok : ∀ (m : ℕ) (h2m : 2 ≤ m) (hm_lt : m < ℓ₀),
    AncWaitAt h w base ℓ₀ hℓ₀ st_pre.seeds S_pre sl_pre u₀ m h2m hm_lt
      ((st_pre.seeds.activeAt S_pre ℓ₀ hℓ₀ u₀).filter fun k => sl_pre k < ℓ₀) s_pre.mem s₃.mem
  amortized :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let inp : PrePassInput := ⟨PrePassEnv.ofLayout tl (chooseTabOffOf P), a⟩
    memoryCost (prePassPushDrainProg ((inp, p1), p2)) s₂ +
      prePassForestPot tl.fe (prePassCounts tl.fe a.opMode
        (P.ancestorAt (Nat.one_le_of_lt h2₀) u₀).val s_pre.mem) s₃.mem ≤
      rootForestPot tl.fe s_pre.mem + (148 + (if a.opMode = 1 then 200 + 16 else 0) +
        drainWaitRootStepCost P ℓ₀ * P.waitCap ℓ₀)
  data : ∃ vals_pre ys, PrePassPushDrainData h w base ℓ₀ a.opMode h2₀ hℓ₀ st_pre S_pre sl_pre valOf
    u₀ acc₀ s_pre.mem s₃.mem ee vals_pre ys

variable {h : ValidRegime U V n R p_min q_min p_max q_max}
  {w base padCard ℓ₀ : ℕ} {h2₀ : 2 ≤ ℓ₀} {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
  {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
    ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
  {st_pre : (canonicalSchedule h).TreeState} {S_pre : Finset (Fin (canonicalSchedule h).paddedUniv)}
  {sl_pre : Fin (canonicalSchedule h).paddedUniv → ℕ}
  {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
  {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {a : PrePassArgs} {p1 : PrePassPhase1Out}
  {p2 : PrePassPhase2Out} {acc₀ : List (EmittedRec (canonicalSchedule h))} {s_pre s₂ : Memory.State}

private theorem pd_mk_drain_ctx {s_pu : Memory.State} {vals_pre : ℕ → ℕ → ℕ}
    (cx : PrePassPushDrainCtx h w base padCard ℓ₀ h2₀ hℓ₀ scheme st_pre S_pre sl_pre valOf u₀ a p1
      p2 acc₀ s_pre s₂) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let u₁ := P.ancestorAt (Nat.one_le_of_lt h2₀) u₀
    let pe := rootPoolEnv tl.fe
    let cp := prePassCounts tl.fe a.opMode u₁.val s_pre.mem
    s_pu.frontier = s₂.frontier → Memory.WellFormed w s_pu →
    ClmulTabRep tl.dfs.sc.clmulBase (clmulChunkBits P.cap) w s_pu.mem →
    (∀ o wd, (o + wd ≤ rootPoolOff tl.fe ∨ payloadBaseOffOf h ≤ o) →
      readBitsAt tl.mm.streamBase o wd w s_pu.mem = readBitsAt tl.mm.streamBase o wd w s₂.mem) →
    RootPoolRep V pe cp vals_pre s_pu.mem →
    (∀ u < P.numNodes 1, ∀ i < readRootCount tl.fe s_pre.mem u,
      vals_pre u i = readPoolSlot pe s_pre.mem (poolSlotOf pe s_pre.mem u i)) →
    DrainWaitRootCtx h w base padCard ℓ₀ h2₀ hℓ₀ scheme st_pre cp vals_pre S_pre sl_pre valOf u₀
      (st_pre.nodeWait ℓ₀ h2₀ hℓ₀ u₀) acc₀ s_pre s_pu := by
  intro P tl u₁ pe cp hfr_pu hwf_pu hcl_pu hout_pu hpool_pu hvals_ag
  have pf := canonical_preForest_ctx h cx.u_le
  have hib := canonical_harvestItemBounds h w base
  have r := canonical_region_order h
  have hf_po := prePass_fbo_le_rootPoolOff tl.fe
  have hlo_pu (o wd : ℕ) (hu : o + wd ≤ workTmpHdrOffOf P) :=
    (hout_pu o wd (Or.inl (hu.trans (pf.wth_lt_fbo.le.trans hf_po)))).trans (cx.lo_p2 o wd hu)
  have hcnt_le : readRootCount tl.fe s_pre.mem u₁.val ≤ cp u₁.val := by
    by_cases ho : a.opMode = 1
    · simp only [cp, prePassCounts, ho, ↓reduceIte, Function.update_self, Nat.le_succ]
    · rw [show cp = rootCountsOf tl.fe s_pre.mem from ite_eq_right ho]
      exact (ite_eq_left u₁.isLt).symm.le
  have hcap : acc₀.length + (st_pre.nodeWait ℓ₀ h2₀ hℓ₀ u₀).entries.length ≤
      workMaxSubtreeItems P :=
    ((Nat.add_comm _ _).trans_le (Nat.add_le_add (st_pre.nodeWait ℓ₀ h2₀ hℓ₀ u₀).len_le
      (cx.acc_le_one.trans (Nat.le_succ 1)))).trans
      (canonical_extBound_le_workMax h (Nat.one_le_of_lt h2₀) hℓ₀)
  exact
    { base_ctx := ⟨cx.u_le, cx.fr_pre, cx.rep_pre,
        ⟨hfr_pu.trans cx.fr_eq, hwf_pu,
          fun o wd hu => hlo_pu o wd (hu.trans (r.w_m.trans pd_meta_le_wth)),
          fun o wd _ hu => hlo_pu o wd hu⟩,
        fun o wd hl _ => (hout_pu o wd (Or.inr hl)).trans (cx.hi_p2 o wd (r.fbo_pay.trans hl)),
        fun o wd hl hu => (hout_pu o wd (Or.inl hu)).trans (cx.hi_p2 o wd hl),
        hpool_pu, hcnt_le, hvals_ag u₁.val u₁.isLt⟩
      clmul_rep := hcl_pu, inj_le := cx.inj_le, wl0_inv := cx.sem.wl0_inv
      query_wait := cx.sem.query_wait, emit_cap := hcap
      wp_nodes := fun m h2m hm =>
        let ⟨_, hhi, hra⟩ := workPathBitOff_bounds h w base (hm.le.trans hℓ₀) (by decide : 0 < 4)
        (hout_pu _ _ (Or.inl (hhi.trans (hra.trans hf_po)))).trans (cx.wp_nodes m h2m hm)
      wl0_rep := prePass_wait_congr (h2m := h2₀) (hmd := hℓ₀) (u := u₀) hlo_pu
        (cx.rep_pre.waitRep ℓ₀ h2₀ hℓ₀ u₀)
      anc_init := fun m h2m hm => ⟨_, prePass_wait_congr (h2m := h2m) (hmd := hm.le.trans hℓ₀)
        (u := P.ancestorAt hm.le u₀) hlo_pu (cx.rep_pre.waitRep m h2m (hm.le.trans hℓ₀) _),
        cx.sem.anc_inv m h2m hm⟩
      acc_ok := cx.acc_ok.congr fun _ _ _ hu => hout_pu _ _ (Or.inl (hu.trans
        ((hib.slot_le_bucket (cx.acc_le_one.trans pf.wm_pos)).trans
          (hib.bucket_le_forest.trans hf_po)))) }

private theorem pd_finish_post {e2 extLen : ℕ} {s_pu s_dr s₃ : Memory.State}
    {vals_pre : ℕ → ℕ → ℕ}
    (cx : PrePassPushDrainCtx h w base padCard ℓ₀ h2₀ hℓ₀ scheme st_pre S_pre sl_pre valOf u₀ a p1
      p2 acc₀ s_pre s₂) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let u₁ := P.ancestorAt (Nat.one_le_of_lt h2₀) u₀
    let pe := rootPoolEnv tl.fe
    let cp := prePassCounts tl.fe a.opMode u₁.val s_pre.mem
    let wl₀ := st_pre.nodeWait ℓ₀ h2₀ hℓ₀ u₀
    let wL := wl₀.entries.length
    let eo := workRootOverflowSlotsOffOf P
    let fb := descFieldBits P
    s_pu.frontier = s₂.frontier →
    (∀ o wd, (o + wd ≤ rootPoolOff tl.fe ∨ payloadBaseOffOf h ≤ o) →
      readBitsAt tl.mm.streamBase o wd w s_pu.mem = readBitsAt tl.mm.streamBase o wd w s₂.mem) →
    PrePassBitFrame h w base ℓ₀ a.opMode u₀ s₂.mem s_pu.mem →
    RootPoolRep V pe cp vals_pre s_pu.mem →
    (∀ u < P.numNodes 1, ∀ i < readRootCount tl.fe s_pre.mem u,
      vals_pre u i = readPoolSlot pe s_pre.mem (poolSlotOf pe s_pre.mem u i)) →
    (a.opMode = 1 → vals_pre u₁.val (readRootCount tl.fe s_pre.mem u₁.val) = 0) →
    acc₀.length + wL ≤ workMaxSubtreeItems P → wL + 1 ≤ workMaxSubtreeItems P →
    Memory.Modifies (queryModSet h w base) s_pu s_dr →
    DrainWaitRootPost h w base ℓ₀ h2₀ hℓ₀ st_pre vals_pre S_pre sl_pre valOf u₀ wl₀ acc₀
      s_pre s_pu e2 s_dr →
    Memory.Modifies (Set.Ico tl.mm.streamBase
      (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w)) s_dr s₃ →
    extLen = wL + (if a.opMode = 1 then 1 else 0) → s₃.frontier = s_dr.frontier →
    Memory.WellFormed w s₃ →
    (a.opMode = 1 → readExtEntry (mkCanonicalSlotDecodeCfg h w base ℓ₀ u₁.val u₀.val) s₃.mem wL =
      ⟨1, readRootCount tl.fe s_pre.mem u₁.val, 0, 0⟩) →
    (∀ o wd, (o + wd ≤ eo + wL * (4 * fb) ∨ eo + (wL + 1) * (4 * fb) ≤ o) →
      readBitsAt tl.mm.streamBase o wd w s₃.mem = readBitsAt tl.mm.streamBase o wd w s_dr.mem) →
    memoryCost (prePassPushDrainProg ((⟨PrePassEnv.ofLayout tl (chooseTabOffOf P), a⟩, p1), p2))
        s₂ + prePassForestPot tl.fe cp s_pu.mem ≤ rootForestPot tl.fe s_pre.mem +
      (148 + (if a.opMode = 1 then 200 + 16 else 0) + drainWaitRootStepCost P ℓ₀ * P.waitCap ℓ₀) →
    PrePassPushDrainPost h w base ℓ₀ h2₀ hℓ₀ st_pre S_pre sl_pre valOf u₀ a p1 p2 acc₀
      s_pre s₂ (e2, extLen) s₃ := by
  intro P tl u₁ pe cp wl₀ wL eo fb hfr_pu hout_pu hbf_pu hpool_pu hvals_ag hvals_fr hemit_cap
    hwl1_cap hm_dr hp_dr hm_wr hext hfr_wr hwf_wr hread_wr hout_wr ham_pu
  have hib := canonical_harvestItemBounds h w base
  have wo := canonical_prePassWorkOrder h
  have hf_po := prePass_fbo_le_rootPoolOff tl.fe
  have hfr_pu_p := hfr_pu.trans cx.fr_eq
  obtain ⟨_, _, hwp_dr, hhi_dr⟩ := hp_dr.outside_eq.regions hℓ₀ hemit_cap
    (hp_dr.agrees.fr_eq.trans hfr_pu_p.symm) hp_dr.agrees.wf
  have he_mul := Nat.add_le_add_left (Nat.mul_le_mul_right (4 * fb) hwl1_cap) eo
  have hwr_bc (o wd : ℕ) (hu : o + wd ≤ workBucketCntOffOf P) :=
    hout_wr o wd (Or.inl (hu.trans (wo.bucket_ext.trans (Nat.le_add_right _ _))))
  have hit_bc := (Nat.le_add_right (workSubtreeItemsOffOf P) _).trans wo.items_bucket
  have hwr_w (o wd : ℕ) (hu : o + wd ≤ workTmpHdrOffOf P) :=
    hwr_bc o wd (hu.trans (hib.wth_le_items.trans hit_bc))
  have hhi_pu3 (o wd : ℕ) (hl : forestBitOffOf P ≤ o) :=
    (hout_wr o wd (Or.inr ((he_mul.trans wo.ext_forest).trans hl))).trans (hhi_dr o wd hl)
  have hbf_pu3 (op : ℕ) := (PrePassBitFrame.of_drain (op := op) h2₀ hemit_cap
    hp_dr.outside_eq).trans fun o wd _ _ _ he _ _ => hout_wr o wd ((he.resolve_left
      (not_not.mpr h2₀)).imp (·.trans (Nat.le_add_right _ _))
      ((he_mul.trans (canonical_extTab_end_le_workRKeys h)).trans ·))
  have hpool₃ := prePass_pool_rep_of_bf cx.u_le cx.rep_pre.val_le_two_pow hℓ₀
    (cx.fr_pre.trans_eq hfr_pu_p.symm) ((hm_dr.mono prePass_qmod_sub).trans
      (hm_wr.mono ((forest_ico_subset_stream h).trans Set.subset_union_right))) (hbf_pu3 3) hpool_pu
  obtain ⟨_, _, _, hpp_eq⟩ := prePass_forest_congr_of_mid (h := h) (w := w) (base := base)
    fun o wd hl _ => hhi_pu3 o wd hl
  have hlo_pu (o wd : ℕ) (hu : o + wd ≤ workTmpHdrOffOf P) := (hout_pu o wd (Or.inl (hu.trans
    ((hib.wth_le_items.trans (hit_bc.trans hib.bucket_le_forest)).trans hf_po)))).trans
    (cx.lo_p2 o wd hu)
  obtain ⟨ys, hnd, hyl, hfs, hok, hdr, hids⟩ := hp_dr.drained
  have hacc_le : (acc₀ ++ drainedEmitRecs P ℓ₀ valOf ys).length ≤ workMaxSubtreeItems P := by
    simpa only [List.length_append, drainedEmitRecs, List.length_mapIdx, hyl] using hemit_cap
  refine ⟨hfr_wr.trans hp_dr.agrees.fr_eq, hwf_wr,
    hp_dr.ready.congr (clmul_of_stream_modifies cx.u_le
      (cx.fr_pre.trans_eq hp_dr.agrees.fr_eq.symm) hp_dr.ready.clmulRep hm_wr)
      (fun o wd hu => hwr_w o wd (hu.trans hib.alt_le_wth)), hbf_pu.trans (hbf_pu3 a.opMode),
    fun o wd hu => (hwr_w o wd (hu.trans ((canonical_region_order h).w_m.trans
      pd_meta_le_wth))).trans (hp_dr.agrees.low_bits o wd hu),
    fun o wd hl hu => (hwr_w o wd hu).trans (hp_dr.agrees.mid_bits o wd hl hu),
    fun m hm fld hf => ?_,
    fun o wd hl hu => (hhi_pu3 o wd hl).trans ((hout_pu o wd (Or.inl hu)).trans (cx.hi_p2 o wd hl)),
    fun o wd hl => (hhi_pu3 o wd ((canonical_region_order h).fbo_pay.trans hl)).trans
      ((hout_pu o wd (Or.inr hl)).trans (cx.hi_p2 o wd ((canonical_region_order h).fbo_pay.trans
        hl))),
    prePass_wait_congr (h2m := h2₀) (hmd := hℓ₀) (u := u₀) hwr_w hp_dr.wl0_empty,
    fun m h2m hm => ?_, by simpa only [hpp_eq] using ham_pu, vals_pre, ys, hpool₃, hvals_ag,
    hvals_fr, hnd, hyl.trans_le wl₀.len_le, hfs, hp_dr.result_eq.trans
      (congrArg (acc₀.length + ·) hyl.symm), hext.trans (congrArg (· + _) hyl.symm),
    hok.congr fun _ _ _ hu => hwr_bc _ _ (hu.trans (hib.slot_le_bucket hacc_le)),
    hdr.congr fun _ _ _ hu => hout_wr _ _ (Or.inl
      (hu.trans_eq (congrArg (fun k => eo + k * (4 * fb)) hyl))), hids,
    fun ho => (congrArg (readExtEntry _ s₃.mem) hyl).trans (hread_wr ho)⟩
  · obtain ⟨_, hhi, hra⟩ := workPathBitOff_bounds h w base hm hf
    exact (hwr_bc _ _ (hhi.trans (wo.radix_items.trans hit_bc))).trans
      ((hwp_dr m hm fld hf).trans (hout_pu _ _ (Or.inl (hhi.trans (hra.trans hf_po)))))
  · obtain ⟨wl, hwr, hinv, hord⟩ := hp_dr.anc_ok m h2m hm
    let u := P.ancestorAt hm.le u₀
    exact ⟨wl, prePass_wait_congr (h2m := h2m) (hmd := hm.le.trans hℓ₀) (u := u) hwr_w hwr, hinv,
      fun wl_in hin => hord wl_in
        (prePass_wait_congr (h2m := h2m) (hmd := hm.le.trans hℓ₀) (u := u) hlo_pu hin)⟩

private theorem pd_compose {cntOld wLen e2 extLen cPu cDr cWr c : ℕ}
    {s_pu s_dr s₃ : Memory.State} {S_pu S_dr S_wr : Set ℕ} {Q : ℕ × ℕ → Memory.State → Prop}
    (cx : PrePassPushDrainCtx h w base padCard ℓ₀ h2₀ hℓ₀ scheme st_pre S_pre sl_pre valOf u₀ a p1
      p2 acc₀ s_pre s₂) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let u₁ := P.ancestorAt (Nat.one_le_of_lt h2₀) u₀
    let dec := mkCanonicalSlotDecodeCfg h w base ℓ₀ u₁.val u₀.val
    let we0 := nodeWaitEnv P w tl.mm.streamBase ℓ₀ u₀.val
    let ba : BitAccess := ⟨tl.mm.streamBase, we0.waitBitOff, we0.cntBits, w⟩
    let pPu := maybePushProg (a.opMode, (rootPoolEnv tl.fe, (u₁.val, cntOld)))
    let da : DrainWaitRootArgs :=
      ⟨canonicalDrainWaitEnv h w base ℓ₀ (Nat.one_le_of_lt h2₀) u₀, we0, acc₀.length, wLen⟩
    let inp : PrePassInput := ⟨PrePassEnv.ofLayout tl (chooseTabOffOf P), a⟩
    ReadRootHdrPre w (tl.fe, 2 * u₁.val) s₂ →
    Memory.FramedTriple w s₂ (readRootHdrGenProg (tl.fe, 2 * u₁.val)) 2 ∅
      (fun r t => r = cntOld ∧ t = s₂) →
    (a.opMode = 1 → PoolPushBackPre w (rootPoolEnv tl.fe, (u₁.val, (cntOld, 0))) s₂) →
    Memory.FramedTriple w s₂ pPu cPu S_pu (fun r t => r = () ∧ t = s_pu) →
    BuildNodeWaitEnvPre w ((waitParamsOf tl, ℓ₀), u₀.val) s_pu →
    Memory.FramedTriple w s_pu (buildNodeWaitEnvGenProg ((waitParamsOf tl, ℓ₀), u₀.val)) 144 ∅
      (fun r t => r = we0 ∧ t = s_pu) →
    BitAccessPre w ba s_pu →
    Memory.FramedTriple w s_pu (readBitsAtGenProg ba) 2 ∅ (fun r t => r = wLen ∧ t = s_pu) →
    DrainWaitRootLoopPre w da s_pu →
    Memory.FramedTriple w s_pu (drainWaitRootLoopGenProg da) cDr S_dr
      (fun r t => r = e2 ∧ t = s_dr) →
    (a.opMode = 1 → WriteExtEntryPre w dec wLen s_dr ∧ Fits w (wLen + 1)) →
    Memory.FramedTriple w s_dr (maybeWriteFreshExtProg (a.opMode, ((dec, wLen), cntOld))) cWr S_wr
      (fun r t => r = extLen ∧ t = s₃) →
    S_pu ⊆ subtreeStepModSet h w base → S_dr ⊆ subtreeStepModSet h w base →
    S_wr ⊆ subtreeStepModSet h w base → 2 + (cPu + (144 + (2 + (cDr + (cWr + 0))))) ≤ c →
    (memoryCost (prePassPushDrainProg ((inp, p1), p2)) s₂ ≤
      memoryCost pPu s₂ + 148 + cDr + cWr → Q (e2, extLen) s₃) →
    PrePassPushDrainPre w ((inp, p1), p2) s₂ ∧
    Memory.FramedTriple w s₂ (prePassPushDrainProg ((inp, p1), p2)) c
      (subtreeStepModSet h w base) Q := by
  intro P tl u₁ dec we0 ba pPu da inp hh_p hh_eq hpu_p hpu_eq hwe_p hwe_eq hwl_p hwl_eq hdr_p
    hdr_eq hwr_p hwr_eq hSpu hSdr hSwr hc hQ
  let e := PrePassEnv.ofLayout tl (chooseTabOffOf P)
  have pf := canonical_preForest_ctx h cx.u_le
  obtain ⟨m1, hr_h, hs_h⟩ := prePass_ft_eq_info hh_eq
  obtain ⟨_, _, hs_pu⟩ := prePass_ft_eq_info hpu_eq
  obtain ⟨m3, hr_we, hs_we⟩ := prePass_ft_eq_info hwe_eq
  obtain ⟨m4, hr_wl, hs_wl⟩ := prePass_ft_eq_info hwl_eq
  obtain ⟨m5, _, hs_dr⟩ := prePass_ft_eq_info hdr_eq
  obtain ⟨m6, _, _⟩ := prePass_ft_eq_info hwr_eq
  have h2b : 2 ≤ P.branchFactor 1 :=
    Nat.le_self_pow (Nat.ne_of_gt (P.branchBits_pos 1 P.two_le_depth)) 2
  have h2u_fit : Fits w (2 * p1.rootU1) := by
    rw [cx.ru_eq]
    exact ((Nat.mul_lt_mul_of_pos_left u₁.isLt Nat.two_pos).trans_le
      ((Nat.mul_comm _ _).trans_le ((Nat.mul_le_mul_left _ h2b).trans_eq
        (P.numNodes_succ 1).symm))).trans (pf.numNodes_fit 2 P.two_le_depth)
  have hfe : e.qe.coordOne.fe = tl.fe := rfl
  have hpl : dec.pool = rootPoolEnv tl.fe := rfl
  have hwp : waitParamsOfSub e.qe.coordOne.sub.ns = waitParamsOf tl := rfl
  have hba : (⟨we0.streamBase, we0.waitBitOff, we0.cntBits, we0.w⟩ : BitAccess) = ba := rfl
  have hde : mkDrainEnv e dec (prePassEmitEnv e ℓ₀ u₀.val (valLowBitsOf h)) =
      canonicalDrainWaitEnv h w base ℓ₀ (Nat.one_le_of_lt h2₀) u₀ := rfl
  have hmc : memoryCost (prePassPushDrainProg ((inp, p1), p2)) s₂ ≤
      memoryCost pPu s₂ + 148 + cDr + cWr := by
    dsimp only [prePassPushDrainProg, inp]
    rw [cx.lvl_eq, cx.ru_eq, cx.sr_eq, cx.dec_eq, cx.lv_eq, cx.emit0_eq, hde, hfe, hpl, hwp,
      memoryCost_bind', hr_h, hs_h, memoryCost_bind', hs_pu, memoryCost_bind', hr_we, hs_we,
      hba, memoryCost_bind', hr_wl, hs_wl, memoryCost_bind', hs_dr, memoryCost_bind',
      memoryCost_pure]
    dsimp only [pPu, da, dec, u₁, P] at m1 m5 m6 ⊢
    omega
  refine ⟨⟨(by decide : 3 ≤ 11).trans (harvest_eleven_le_w h cx.u_le), pf.fits_stride, h2u_fit,
      ?_⟩, ?_⟩
  · dsimp only [inp, pdRes, pdSt]
    rw [cx.lvl_eq, cx.ru_eq, cx.sr_eq, cx.dec_eq, cx.lv_eq, cx.emit0_eq, hde, hfe, hpl, hwp,
      hr_h, hs_h, hs_pu, hr_we, hs_we, hba, hr_wl, hs_wl, hs_dr]
    exact ⟨hh_p, hpu_p, hwe_p, hwl_p, hdr_p, hwr_p⟩
  · dsimp only [prePassPushDrainProg, inp]
    rw [cx.lvl_eq, cx.ru_eq, cx.sr_eq, cx.dec_eq, cx.lv_eq, cx.emit0_eq]
    refine .mono (Q := Q) ?_ hc fun _ _ q => q
    exact hh_eq.call_eq (Set.empty_subset _) (hpu_eq.call_eq hSpu
      (hwe_eq.call_eq (Set.empty_subset _) (hwl_eq.call_eq (Set.empty_subset _)
        (hdr_eq.call_eq hSdr (hwr_eq.call_eq (c₂ := 0) hSwr (.pure (hQ hmc)))))))

/-- Canonical specification of `prePassPushDrainProg` (`2 ≤ ℓ₀ ≤ depth`). -/
theorem prePassPushDrain_spec
    (cx : PrePassPushDrainCtx h w base padCard ℓ₀ h2₀ hℓ₀ scheme st_pre S_pre sl_pre valOf u₀ a p1
      p2 acc₀ s_pre s₂) :
    let P := canonicalSchedule h
    let inp : PrePassInput :=
      ⟨PrePassEnv.ofLayout (canonicalTreeLayout h w base) (chooseTabOffOf P), a⟩
    PrePassPushDrainPre w ((inp, p1), p2) s₂ ∧
    Memory.FramedTriple w s₂ (prePassPushDrainProg ((inp, p1), p2))
      (148 + (if a.opMode = 1 then 46 * P.rootSlabSize + 46 + 16 else 0) +
        drainWaitRootStepCost P ℓ₀ * P.waitCap ℓ₀) (subtreeStepModSet h w base)
      (PrePassPushDrainPost h w base ℓ₀ h2₀ hℓ₀ st_pre S_pre sl_pre valOf u₀ a p1 p2 acc₀
        s_pre s₂) := by
  intro P inp
  let tl := canonicalTreeLayout h w base
  let u₁ := P.ancestorAt (Nat.one_le_of_lt h2₀) u₀
  let wl₀ := st_pre.nodeWait ℓ₀ h2₀ hℓ₀ u₀
  let we0 := nodeWaitEnv P w tl.mm.streamBase ℓ₀ u₀.val
  have pf := canonical_preForest_ctx h cx.u_le
  have hfr₂ := cx.fr_pre.trans_eq cx.fr_eq.symm
  have hV := cx.rep_pre.val_le_two_pow
  have hrf := canonical_rootForestEnvValid h cx.u_le hV hfr₂
  have h2u_lt : 2 * u₁.val < 2 * tl.fe.numRoots := Nat.mul_lt_mul_of_pos_left u₁.isLt Nat.two_pos
  obtain ⟨⟨_, hcnt_p2⟩, _, _, hpp_p2⟩ := prePass_forest_congr_of_mid (h := h) (w := w)
    (base := base) fun o wd hl _ => cx.hi_p2 o wd hl
  have hh_eq := (readRootHdr_framedTriple hrf h2u_lt).mono le_rfl fun _ _ ⟨hr, ht⟩ =>
    And.intro (hr.trans (hcnt_p2 u₁.val u₁.isLt)) ht
  obtain ⟨vals₀, hcore, _⟩ := cx.rep_pre.rootRep
  have hpool₂ := prePass_pool_rep_of_bf cx.u_le hV hℓ₀ cx.fr_pre cx.mod_p2 cx.bf_p2 hcore.pool
  obtain ⟨hpu_p, hpu_ft⟩ := maybePush_spec (u₀ := u₀) (u₁ := u₁) (op := a.opMode) h2₀ cx.u_le
    hV hfr₂ cx.wf hpool₂
    (fun u hu i hi => match poolSlotOf_spec hcore.pool (lt_rootPoolEnv_numRoots (fe := tl.fe) hu)
      (hi.trans_eq (ite_eq_left hu).symm) with | ⟨_, hrv, _⟩ => hrv.symm)
    (fun ho => match cx.sem.push_caps ho with | ⟨a1, a2, _⟩ => ⟨a1, a2⟩)
  obtain ⟨⟨⟩, s_pu, _, _, hpu_eq, hm_pu, hfr_pu, hwf_pu, ham_p, hout_pu, hbf_pu,
    vals_pre, hpool_pu, hvals_ag, hvals_fr⟩ := hpu_ft.exists_eq
  have hcl_pu := clmul_of_stream_modifies cx.u_le hfr₂ cx.ready.clmulRep hm_pu
  have hsd_pu := cx.ready.congr hcl_pu fun o wd hu => hout_pu o wd (Or.inl (hu.trans
    ((canonical_harvestItemBounds h w base).alt_le_wth.trans
      (pf.wth_lt_fbo.le.trans (prePass_fbo_le_rootPoolOff tl.fe)))))
  have dcx := pd_mk_drain_ctx cx hfr_pu hwf_pu hcl_pu hout_pu hpool_pu hvals_ag
  have hfr_puf := canonical_forest_frontier (hfr₂.trans_eq hfr_pu.symm)
  obtain ⟨hwe_p, hwe_eq, hbb⟩ := buildNodeWaitEnv_raw_spec cx.u_le hfr_puf hsd_pu.descRep h2₀ hℓ₀ u₀
  have hpos : we0.waitBitOff < forestBitOffOf P :=
    ((Nat.le_add_right _ _).trans_lt hbb).trans pf.wth_lt_fbo
  have hwl_eq := (readBitsAtGenProg_framedTriple (w := w)
    (a := ⟨tl.mm.streamBase, we0.waitBitOff, we0.cntBits, w⟩) rfl pf.w_pos hpos hfr_puf).mono
    le_rfl fun _ _ ⟨hr, ht⟩ => And.intro (hr.trans dcx.wl0_rep.cnt_eq) ht
  obtain ⟨hdr_p, hdr_ft⟩ := drainWaitRootLoop_spec dcx
  obtain ⟨e2, s_dr, _, _, hdr_eq, hm_dr, hp_dr⟩ := hdr_ft.exists_eq
  have hwl1_cap : wl₀.entries.length + 1 ≤ workMaxSubtreeItems P :=
    (Nat.add_le_add wl₀.len_le (Nat.le_succ 1)).trans
      (canonical_extBound_le_workMax h (Nat.one_le_of_lt h2₀) hℓ₀)
  obtain ⟨hwr_p, hwr_ft⟩ := maybeWriteFreshExt_spec (ℓ₀ := ℓ₀) (rootU1 := u₁.val)
    (subRoot := u₀.val) (op := a.opMode) (wLen := wl₀.entries.length)
    (cntOld := readRootCount tl.fe s_pre.mem u₁.val) cx.u_le
    (cx.fr_pre.trans_eq hp_dr.agrees.fr_eq.symm) hp_dr.agrees.wf
    (fun ho => match cx.sem.push_caps ho with | ⟨_, _, a3⟩ => ⟨hwl1_cap, a3⟩)
  obtain ⟨extLen, s₃, _, _, hwr_eq, hm_wr, hext, hfr_wr, hwf_wr, hread_wr, hout_wr⟩ :=
    hwr_ft.exists_eq
  have hdm := Nat.mul_le_mul_left (drainWaitRootStepCost P ℓ₀) wl₀.len_le
  refine pd_compose cx ⟨_, _, hrf, h2u_lt⟩ hh_eq hpu_p hpu_eq hwe_p hwe_eq
    ⟨_, rfl, pf.w_pos, dcx.wl0_rep.cntBits_le_w, hpos, hfr_puf⟩ hwl_eq hdr_p hdr_eq
    hwr_p hwr_eq Set.subset_union_right prePass_qmod_sub
    ((forest_ico_subset_stream h).trans Set.subset_union_right) ?_
    fun hmc => pd_finish_post cx hfr_pu hout_pu hbf_pu hpool_pu hvals_ag hvals_fr dcx.emit_cap
      hwl1_cap hm_dr hp_dr hm_wr hext hfr_wr hwf_wr hread_wr hout_wr ?_
  · dsimp only [P, wl₀] at hdm ⊢
    split_ifs <;> omega
  · have hpot := hpp_p2 (rootCountsOf tl.fe s_pre.mem)
    change _ ≤ prePassForestPot tl.fe (rootCountsOf tl.fe s_pre.mem) s_pre.mem + _
    dsimp only [P, tl, u₁, wl₀] at hpot ham_p hdm hmc ⊢
    split_ifs at ham_p hmc ⊢ <;> omega

end Spec

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass

end
