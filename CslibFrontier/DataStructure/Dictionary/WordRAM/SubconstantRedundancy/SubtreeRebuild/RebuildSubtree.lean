/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Pass3Anc
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.RebuildFrame
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.RebuildPlace
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Subtree Rebuild Stage-3 Program and Specifications

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Algorithm 4 (`Rehash`) in Section 5.5 and Section 5.6). Implements the `66`-word Stage-3 program
`rebuildStage3Prog` (`pass3InitSubGenProg` → `pass3SubGenProg` → `pass3FinalizeRootLvl1GenProg` at
`ℓ₀ = 1` or `pass3AncGenProg` otherwise), its uniform `RealizesBounded .exact` (`work = 0`)
certificate, and its `base = 0` `Memory.FramedTriple` specifications under `U ≤ 2 ^ w` and strict
`V < 2 ^ w` (inherited from `Pass3SubCtx`) for `ℓ₀ = 1` (producing a
complete `RootSubtreeRep` and `SharedRootPoolRep`) and `2 ≤ ℓ₀ ≤ depth` (combining `Pass3AncPost`
with `RebuildSubNodes`).

## Main definitions

* `SubtreeRebuild.RebuildStage3Args`, `SubtreeRebuild.encRebuildStage3Args`,
  `SubtreeRebuild.RebuildStage3Args.ofLayout`: `66`-word Stage-3 argument record, faithful register
  encoding, and canonical `TreeLayout` projection.
* `SubtreeRebuild.rebuildStage3Prog`, `SubtreeRebuild.RebuildStage3Pre`: non-exposed Stage-3
  program and safety domain.
* `SubtreeRebuild.RebuildStage3In`, `SubtreeRebuild.RebuildLvl1State`,
  `SubtreeRebuild.RebuildStage3Lvl1Post`, `SubtreeRebuild.RebuildStage3Ge2Post`: Stage-3 input
  record, shared level-1 rebuilt-subtree existential, and postcondition records.

## Main results

* `SubtreeRebuild.realizesBounded_rebuildStage3`: uniform `RealizesBounded .exact` (`work = 0`)
  certificate for `rebuildStage3Prog`.
* `SubtreeRebuild.rebuildStage3_lvl1_spec`, `SubtreeRebuild.rebuildStage3_ge2_spec`: `base = 0`
  `Memory.FramedTriple` specifications for Stage 3 at `ℓ₀ = 1` and `2 ≤ ℓ₀ ≤ depth`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure.WordRAM.AddressSpace Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Bitstream InnerStorageWait Layout LeafMinimap LeafSort Ops RootPool RootStorage
open RouterEvalProg SubtreeHarvest SubtreePrePass SubtreeSample SubtreeSpace UpdateOps
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm
open scoped BigOperators

/-! ## Section 1: Stage-3 Program and Realization -/

/-- `66`-word runtime input for `rebuildStage3Prog`. -/
structure RebuildStage3Args where
  /-- Pass-3 in-subtree writeback arguments (`52` words). -/
  sub : Pass3SubArgs
  /-- Upward-step and waiting-list context (`10` words). -/
  sw : StepWaitCtx
  /-- Subtree root node index `u₀ < P.numNodes sub.lvl0`. -/
  subRoot : ℕ
  /-- External strict-ancestor slot table bit offset (`workRootOverflowSlotsOff`). -/
  extTabBitOff : ℕ
  /-- Number of external strict-ancestor slot entries. -/
  extLen : ℕ
  /-- Final level-1 root count returned by Stage 1 (used at `sub.lvl0 = 1`). -/
  c1 : ℕ
  deriving DecidableEq

/-- Faithful `66`-word register encoding of `RebuildStage3Args`. -/
word_enc_structure encRebuildStage3Args : RebuildStage3Args where
  sub : encPass3SubArgs, sw : encStepWaitCtx, subRoot : wordWords,
  extTabBitOff : wordWords, extLen : wordWords, c1 : wordWords

instance : WordEncoding RebuildStage3Args := ⟨66, encRebuildStage3Args⟩

/-- Project `RebuildStage3Args` from a canonical `TreeLayout` and runtime scalars. -/
@[expose] def RebuildStage3Args.ofLayout (tl : TreeLayout)
    (lvl0 rootU1 subRoot len extLen opMode c1 : ℕ) : RebuildStage3Args :=
  ⟨⟨tl.fe, nodeSubEnvOf tl, tl.wl.workSubtreeItemsOff, lvl0, rootU1, len, opMode⟩,
    stepWaitCtxOf tl, subRoot, tl.wl.workRootOverflowSlotsOff, extLen, c1⟩

/-- Non-exposed parameter-free (`¬ReadsWidth`) Stage-3 rebuild program: initializes subtree
metadata and mirrored `sub3` seeds, writes all in-subtree items, and finishes with
`pass3FinalizeRootLvl1GenProg` at `lvl0 = 1` or `pass3AncGenProg` otherwise. -/
def rebuildStage3Prog (a : RebuildStage3Args) : Memory.Prog Unit := do
  pass3InitSubGenProg ⟨a.sub.ns.ls, a.sub.ns.ip, a.sub.lvl0, a.subRoot⟩
  pass3SubGenProg a.sub
  if a.sub.lvl0 = 1 then
    pass3FinalizeRootLvl1GenProg ⟨a.sub.fe, a.sub.rootU1, a.c1, a.sub.opMode⟩
  else
    pass3AncGenProg ⟨a.sub.fe, a.sw, sub3ParamsOfSub a.sub.ns,
      a.sub.ns.ip.payloadBaseOff, a.sub.ns.sp.memBits, a.sub.itemsBitOff,
      a.extTabBitOff, a.sub.lvl0, a.sub.rootU1, a.sub.len, a.extLen, a.sub.opMode⟩

/-- Non-exposed safety domain for `rebuildStage3Prog`, discharged by `rebuildStage3_lvl1_spec` and
`rebuildStage3_ge2_spec`. -/
def RebuildStage3Pre (w : ℕ) (a : RebuildStage3Args) (s : Memory.State) : Prop :=
  let ia : Pass3InitSubArgs := ⟨a.sub.ns.ls, a.sub.ns.ip, a.sub.lvl0, a.subRoot⟩
  let s₁ := (Memory.spec 0).clientState s (pass3InitSubGenProg ia)
  let s₂ := (Memory.spec 0).clientState s₁ (pass3SubGenProg a.sub)
  Fits w 1 ∧ Pass3InitSubPre w ia s ∧ Pass3SubPre w a.sub s₁ ∧
  (a.sub.lvl0 = 1 →
    Pass3FinalizeRootPre w ⟨a.sub.fe, a.sub.rootU1, a.c1, a.sub.opMode⟩ s₂) ∧
  (a.sub.lvl0 ≠ 1 →
    Pass3AncPre w ⟨a.sub.fe, a.sw, sub3ParamsOfSub a.sub.ns,
      a.sub.ns.ip.payloadBaseOff, a.sub.ns.sp.memBits, a.sub.itemsBitOff,
      a.extTabBitOff, a.sub.lvl0, a.sub.rootU1, a.sub.len, a.extLen, a.sub.opMode⟩ s₂)

/-- Uniform parameter-free `RealizesBounded .exact` certificate (`work = 0`) for
`rebuildStage3Prog`. -/
theorem realizesBounded_rebuildStage3 :
    RealizesBounded .exact rebuildStage3Prog encode encode
      RebuildStage3Pre (fun _ _ => 0) := by
  realize [realizesBounded_pass3InitSub, realizesBounded_pass3Sub,
    realizesBounded_pass3FinalizeRootLvl1, realizesBounded_pass3Anc]
  all_goals
    obtain ⟨_, _, _, hfin, hanc⟩ := h
    first | assumption | exact hfin (by omega) | exact hanc (by omega)

/-! ## Section 2: Shared Prefix and `ℓ₀ = 1` / `ℓ₀ ≥ 2` Specifications -/

section Stage3

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Shared `base = 0` entry bundle for `rebuildStage3_lvl1_spec` and `rebuildStage3_ge2_spec`. -/
structure RebuildStage3In (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w ℓ₀ u₁ len opMode c1 : ℕ)
    (h1 : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (g : (canonicalSchedule h).SeedAssignment)
    (S : Finset (Fin (canonicalSchedule h).paddedUniv))
    (xk₀ xk : Fin len → Fin (canonicalSchedule h).paddedUniv)
    (oc₀ oc : Fin len → ℕ)
    (valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (cnts : ℕ → ℕ) (rawVals : ℕ → ℕ → ℕ) (s₀ s_p1 s₂ : Memory.State) : Prop where
  /-- Key universe fits in `2 ^ w`. -/
  u_le : U ≤ 2 ^ w
  /-- Value universe is strictly below `2 ^ w` (required by `Pass3SubCtx`). -/
  v_lt : V < 2 ^ w
  /-- Canonical `base = 0` block fits within `s₂.frontier`. -/
  frontier_le : totalSpaceWords h w ≤ s₂.frontier
  /-- Stage-3 entry memory state is `w`-bit well-formed. -/
  wf : Memory.WellFormed w s₂
  /-- Owning level-1 root index is in range. -/
  root_lt : u₁ < (canonicalSchedule h).numNodes 1
  /-- Carry-less multiplication table, level descriptors, and primary seeds encode `g`. -/
  ready : SeedsAndDescReady h w 0 g s₂.mem
  /-- Leaf minimap lookup tables encode `scheme`. -/
  mm_rep : MinimapTablesRep (canonicalTreeLayout h w 0).mm
    (leafX (canonicalSchedule h)) scheme s₂.mem
  /-- Widened shared root value pool encodes `(cnts, rawVals)` with values below `2 ^ valBits`. -/
  pool_rep : RootPoolRep (2 ^ (canonicalTreeLayout h w 0).fe.valBits)
    (rootPoolEnv (canonicalTreeLayout h w 0).fe) cnts rawVals s₂.mem
  /-- Subtree `(ℓ₀, u₀)` satisfies Pass-1 load and ID-injectivity bounds under `g`. -/
  load : SubtreeLoadReady (canonicalSchedule h) g S ℓ₀ hℓ₀ u₀
  /-- At `ℓ₀ = 1`, level-1 IDs are injective on `g.activeAt S ℓ₀ hℓ₀ u₀`. -/
  root_inj : ℓ₀ = 1 →
    Set.InjOn (g.idAt 1 le_rfl (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth))
      (g.activeAt S ℓ₀ hℓ₀ u₀)
  /-- Sorted item keys are pairwise distinct. -/
  xk_inj : Function.Injective xk
  /-- Sorted item keys cover exactly `g.activeAt S ℓ₀ hℓ₀ u₀`. -/
  xk_img : Finset.univ.image xk = g.activeAt S ℓ₀ hℓ₀ u₀
  /-- Sort-and-Pass-1 postcondition at the intermediate state `s_p1`. -/
  sp : SortPass1Post h w 0 scheme g S ℓ₀ hℓ₀ u₀ xk₀ oc₀
    (fun k => (valOf (xk₀ k)).val >>> valLowBitsOf h) s₀ c1 s_p1
  /-- Sorted `Pass1Post` at `s_p1` for `xk`. -/
  p1 : Pass1Post h w 0 scheme g ℓ₀ hℓ₀ u₀ xk oc
    (fun k => (valOf (xk k)).val >>> valLowBitsOf h) s₀ c1 s_p1
  /-- Item-buffer tuples below `len` agree with `s_p1.mem`. -/
  items_eq : ∀ i < len, readItemTuple (canonicalItemBuf h w 0) s₂.mem i =
    readItemTuple (canonicalItemBuf h w 0) s_p1.mem i
  /-- Every leaf's `leafSubBitOff` slice agrees with `s_p1.mem`. -/
  leafSub_eq : ∀ v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth),
    readBitsAt (canonicalTreeLayout h w 0).mm.streamBase
        (leafSubBitOff (canonicalTreeLayout h w 0).leafStageEnv v.val)
        (leafSubBitsOf (canonicalSchedule h)) w s₂.mem =
      readBitsAt (canonicalTreeLayout h w 0).mm.streamBase
        (leafSubBitOff (canonicalTreeLayout h w 0).leafStageEnv v.val)
        (leafSubBitsOf (canonicalSchedule h)) w s_p1.mem
  /-- Every node's `WaitingListRep` at `s_p1.mem` transfers to `s₂.mem`. -/
  wait_keep : ∀ j (_ : 2 ≤ j) (_ : j ≤ (canonicalSchedule h).depth)
      (v : Fin ((canonicalSchedule h).numNodes j))
      (wl : WaitingList ((canonicalSchedule h).idBits j) ((canonicalSchedule h).idBits (j - 1))
        ((canonicalSchedule h).waitCap j)),
    WaitingListRep (nodeWaitEnv (canonicalSchedule h) w
      (canonicalTreeLayout h w 0).mm.streamBase j v.val) wl s_p1.mem →
    WaitingListRep (nodeWaitEnv (canonicalSchedule h) w
      (canonicalTreeLayout h w 0).mm.streamBase j v.val) wl s₂.mem
  /-- At `opMode = 0`, every item's low `valLowBitsOf h` value bits vanish. -/
  zero_low : opMode = 0 → ∀ i : Fin len, (valOf (xk i)).val % 2 ^ valLowBitsOf h = 0
  /-- Relocated low-bit value readback at `s₂.mem` (vacuous at `opMode = 0`). -/
  item_low : RebuildItemLow h w ℓ₀ u₁ len opMode rawVals
    (fun k => ⟨(valOf (xk k)).val, (valOf (xk k)).isLt.trans_eq (canonicalSchedule_valBound h)⟩)
    s₂.mem

private theorem rbs_s3_hdr {w ℓ₀ u₁ u : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
    (hU : U ≤ 2 ^ w) {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {m₂ m_i m_sub : ℕ → ℕ}
    (hmi : ModifiesStore (pass3InitSubFp h ℓ₀ u₀) (coreView h w 0 m₂) (coreView h w 0 m_i))
    (hms : ModifiesStore (pass3SubFp h ℓ₀ u₀ u₁) (coreView h w 0 m_i) (coreView h w 0 m_sub))
    (hu : u < (canonicalTreeLayout h w 0).fe.numRoots) :
    let fe := (canonicalTreeLayout h w 0).fe
    readRootCount fe m_sub u = readRootCount fe m₂ u ∧
      readRootInsCount fe m_sub u = readRootInsCount fe m₂ u :=
  let a := rebuild_rootHdr_of_mod h hU hmi hu
    (fun _ _ => pass3InitSubFp_port_empty h (rg := .rootMeta) (by decide) _)
  let b := rebuild_rootHdr_of_mod h hU hms hu (rebuild_subFp_disj_hdr h u₀ hu)
  ⟨b.1.trans a.1, b.2.trans a.2⟩

private theorem rbs_run_init_sub {w ℓ₀ u₁ len opMode c1 : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {h1 : 1 ≤ ℓ₀} {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {g : (canonicalSchedule h).SeedAssignment} {S : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {xk₀ xk : Fin len → Fin (canonicalSchedule h).paddedUniv} {oc₀ oc : Fin len → ℕ}
    {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
    {cnts : ℕ → ℕ} {rawVals : ℕ → ℕ → ℕ} {s₀ s_p1 s₂ : Memory.State}
    (inp : RebuildStage3In h w ℓ₀ u₁ len opMode c1 h1 hℓ₀ u₀ scheme g S xk₀ xk oc₀ oc valOf
      cnts rawVals s₀ s_p1 s₂)
    (hc1_le : ℓ₀ = 1 → c1 ≤ cnts u₁) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w 0
    let ia : Pass3InitSubArgs := ⟨tl.leafStageEnv, innerParamsOf tl, ℓ₀, u₀.val⟩
    let sa : Pass3SubArgs :=
      ⟨tl.fe, nodeSubEnvOf tl, tl.wl.workSubtreeItemsOff, ℓ₀, u₁, len, opMode⟩
    let s_i := (Memory.spec 0).clientState s₂ (pass3InitSubGenProg ia)
    let s_sub := (Memory.spec 0).clientState s_i (pass3SubGenProg sa)
    Fits w 1 ∧ Pass3InitSubPre w ia s₂ ∧ Pass3SubPre w sa s_i ∧
    memoryCost (pass3InitSubGenProg ia) s₂ ≤ pass3InitSubCost P ℓ₀ ∧
    memoryCost (pass3SubGenProg sa) s_i ≤ 48 + 76 * len ∧
    FramedTriple w s₂ (pass3InitSubGenProg ia) (pass3InitSubCost P ℓ₀)
      (subtreeStepModSet h w 0) (fun r t => r = () ∧ t = s_i) ∧
    FramedTriple w s_i (pass3SubGenProg sa) (48 + 76 * len)
      (subtreeStepModSet h w 0) (fun r t => r = () ∧ t = s_sub) ∧
    Pass3InitSubPost h w 0 ℓ₀ u₀ s₂ s_i ∧
    SeedsAndDescReady h w 0 g s_i.mem ∧
    (∀ i < len, readItemTuple (canonicalItemBuf h w 0) s_i.mem i =
      readItemTuple (canonicalItemBuf h w 0) s_p1.mem i) ∧
    Pass3SubPost h w 0 ℓ₀ u₁ len c1 u₀ scheme cnts rawVals
      (fun k => ⟨(valOf (xk k)).val, (valOf (xk k)).isLt.trans_eq (canonicalSchedule_valBound h)⟩)
      (rebuildLeafSet g xk) s_i s_sub := by
  intro P tl ia sa s_i s_sub
  have hfr0 : 0 + totalSpaceWords h w ≤ s₂.frontier := (Nat.zero_add _).le.trans inp.frontier_le
  have hfit1 : Fits w 1 := fits_one (Nat.ne_of_gt (basic_widths_of_hU h inp.u_le).1)
  obtain ⟨hi_pre, hi_raw⟩ := pass3InitSub_spec inp.u_le inp.v_lt.le hfr0 inp.wf
    inp.ready.descRep hℓ₀ u₀
  obtain ⟨_, hmc_i, _, _⟩ := framedTriple_iff_realization.mp hi_raw
  obtain ⟨_, si, _, hsi, hi_ft, _, hinit⟩ := hi_raw.exists_eq
  have hsi' : si = s_i := hsi.symm
  subst hsi'
  have hlen_wm := (inp.load.len_le_nHigh inp.xk_inj inp.xk_img h1).trans
    (nHigh_le_workMax P h1 hℓ₀)
  have hrdy_i := rebuild_ready_of_mod h inp.u_le inp.wf hinit.wf hinit.modifies
    (Set.notMem_empty CoreRegion.clmul) (pass3InitSubFp_port_empty h (by decide))
    (pass3InitSubFp_port_empty h (by decide)) (pass3InitSubFp_port_empty h (by decide)) inp.ready
  have hmm_i := rebuild_mm_of_mod h hinit.modifies (pass3InitSubFp_port_empty h (by decide))
    inp.mm_rep
  have hpool_i := rebuild_pool_of_mod h inp.u_le inp.v_lt.le hinit.modifies
    (pass3InitSubFp_port_empty h (by decide))
    (fun _ _ => pass3InitSubFp_port_empty h (by decide) _) inp.pool_rep
  have hit_i : ∀ i < len, readItemTuple (canonicalItemBuf h w 0) s_i.mem i =
      readItemTuple (canonicalItemBuf h w 0) s_p1.mem i := fun i hi =>
    (rebuild_item_of_mod h inp.wf hinit.wf hinit.modifies
      (pass3InitSubFp_port_empty h (by decide)) (hi.trans_le hlen_wm)).trans (inp.items_eq i hi)
  have hls_i : ∀ v : Fin (P.numNodes P.depth),
      readBitsAt tl.mm.streamBase (leafSubBitOff tl.leafStageEnv v.val) (leafSubBitsOf P) w
          s_i.mem =
        readBitsAt tl.mm.streamBase (leafSubBitOff tl.leafStageEnv v.val) (leafSubBitsOf P) w
          s_p1.mem := fun v =>
    (rebuild_leafSub_of_mod h inp.wf hinit.wf hinit.modifies v fun _ hi hF => by
      obtain ⟨m, h2m, hmd, x, _, f, hf, hp, hb⟩ := hF
      refine Set.disjoint_left.mp (nodeSpanWith_disjoint h (Or.inl rfl) P.two_le_depth le_rfl
        h2m hmd v.isLt x.isLt (fun he => ?_) hp.symm) hi hb
      obtain ⟨hdm, he'⟩ := Prod.mk.inj he
      have hfm := (Prod.mk.inj he').2
      rcases hf with rfl | ⟨hlt, _⟩ | ⟨_, rfl⟩
      · cases hfm
      · exact Nat.ne_of_gt hlt hdm
      · cases hfm).trans (inp.leafSub_eq v)
  let valV : Fin len → Fin V :=
    fun k => ⟨(valOf (xk k)).val, (valOf (xk k)).isLt.trans_eq (canonicalSchedule_valBound h)⟩
  have hlow_i := rebuild_low_across_init (valOf := valV) inp.v_lt.le h1 inp.xk_img inp.p1
    hinit.modifies inp.items_eq hit_i inp.item_low
  have hctx := rebuild_mk_p3sub_ctx (valOf := valV) inp.u_le inp.v_lt h1 hℓ₀ u₀
    (fun _ => inp.root_lt) (hfr0.trans_eq hinit.frontier_eq.symm) hrdy_i hmm_i hpool_i hc1_le
    inp.load inp.root_inj inp.xk_inj inp.xk_img inp.p1 hinit hit_i hls_i inp.zero_low hlow_i
  obtain ⟨hs_pre, hs_raw⟩ := pass3Sub_spec hctx
  obtain ⟨_, hmc_s, _, _⟩ := framedTriple_iff_realization.mp hs_raw
  obtain ⟨_, ss, _, hss, hs_ft, _, hsub⟩ := hs_raw.exists_eq
  have hss' : ss = s_sub := hss.symm
  subst hss'
  exact ⟨hfit1, hi_pre, hs_pre, hmc_i, hmc_s,
    hi_ft.frame_mono ((forest_ico_subset_stream h).trans Set.subset_union_right),
    hs_ft.frame_mono Set.subset_union_right, hinit, hrdy_i, hit_i, hsub⟩

/-- Rebuilt level-1 root-subtree existential shared by `RebuildStage3Lvl1Post` and
`RebuildLvl1Post`: `SharedRootPoolRep`, bounded sibling/overflow row agreement against `vals`,
`RootSubtreeRep` for `st_u` with `st_u.seeds = g`, storage-level bounds, `NodeStoreSem`, inner-table
fullness, and canonical waiting-list semantics across `P.InSubtree 1 u₁`. -/
@[expose] def RebuildLvl1State (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w c1 : ℕ) (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (g : (canonicalSchedule h).SeedAssignment)
    (S : Finset (Fin (canonicalSchedule h).paddedUniv))
    (valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ) (mem : ℕ → ℕ) : Prop :=
  let P := canonicalSchedule h
  let h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  let r := coreView h w 0 mem
  ∃ (vals' : ℕ → ℕ → ℕ) (st_u : P.TreeState) (sl' : Fin P.paddedUniv → ℕ),
    SharedRootPoolRep h w (Function.update cnts u₁.val c1) vals'
      (r .rootPoolDir) ((rootPoolValSpan h).get r) ∧
    (∀ u < 2 * P.numNodes 1, u ≠ u₁.val → ∀ i < cnts u, vals' u i = vals u i) ∧
    st_u.seeds = g ∧
    RootSubtreeRep P w scheme st_u u₁ c1
      ((rootSubtreeLayoutWith h .seeds (Or.inl rfl) u₁).get r) (vals' u₁.val) ∧
    (∀ x ∈ g.activeAt S 1 h1d u₁, 1 ≤ sl' x ∧ sl' x ≤ P.depth) ∧
    (∀ j (h1j : 1 ≤ j) (hjd : j ≤ P.depth) (v : Fin (P.numNodes j)),
      P.InSubtree 1 u₁ j v →
      NodeStoreSem g S sl' valOf h1j hjd v
        (st_u.nodeDom j h1j hjd v) (st_u.nodeQuery scheme j h1j hjd v)) ∧
    (∀ j (h2 : 2 ≤ j) (hlt : j < P.depth) (v : Fin (P.numNodes j)),
      P.InSubtree 1 u₁ j v →
      (st_u.inner j h2 hlt v).table.tableMeta.dom.card = P.tableCap j) ∧
    (∀ j (h2 : 2 ≤ j) (hjd : j ≤ P.depth) (v : Fin (P.numNodes j)),
      P.InSubtree 1 u₁ j v →
      (st_u.nodeWait j h2 hjd v).dom =
        ((g.activeAt S j hjd v).filter fun x => sl' x < j).image
          (g.idAt j (Nat.one_le_of_lt h2) hjd) ∧
      (∀ x ∈ g.activeAt S j hjd v, sl' x < j →
        (st_u.nodeWait j h2 hjd v).lookup (g.idAt j (Nat.one_le_of_lt h2) hjd x) =
          some (g.idAt (j - 1) (Nat.le_sub_of_add_le h2) ((Nat.sub_le _ _).trans hjd) x)) ∧
      (st_u.nodeWait j h2 hjd v).entries.map (fun p => (p.1.val, p.2.val)) =
        canonSubtreeWaitEntries P g S 1 h1d u₁ j v.val)

/-- Postcondition of `rebuildStage3_lvl1_spec` at `ℓ₀ = 1`, `base = 0`. -/
structure RebuildStage3Lvl1Post (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w len extLen opMode c1 : ℕ) (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (g : (canonicalSchedule h).SeedAssignment)
    (S : Finset (Fin (canonicalSchedule h).paddedUniv))
    (valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (cnts : ℕ → ℕ) (rawVals : ℕ → ℕ → ℕ) (s₂ t : Memory.State) : Prop where
  /-- Memory frontier is unchanged. -/
  frontier_eq : t.frontier = s₂.frontier
  /-- Exit memory state is `w`-bit well-formed. -/
  wf : Memory.WellFormed w t
  /-- `coreView` modification stays inside `rebuildFp`. -/
  mod_reb : ModifiesStore (rebuildFp h 1 u₁ u₁.val opMode)
    (coreView h w 0 s₂.mem) (coreView h w 0 t.mem)
  /-- Root `u₁`'s active count header equals `c1`. -/
  count_eq : readRootCount (canonicalTreeLayout h w 0).fe t.mem u₁.val = c1
  /-- Root `u₁`'s insertion-count header is reset to `c1`. -/
  insCount_eq : readRootInsCount (canonicalTreeLayout h w 0).fe t.mem u₁.val = c1
  /-- Every sibling root's `readRootCount` header is unchanged. -/
  count_oth : ∀ u < (canonicalTreeLayout h w 0).fe.numRoots, u ≠ u₁.val →
    readRootCount (canonicalTreeLayout h w 0).fe t.mem u =
      readRootCount (canonicalTreeLayout h w 0).fe s₂.mem u
  /-- Every sibling root's `readRootInsCount` header is unchanged. -/
  insCount_oth : ∀ u < (canonicalTreeLayout h w 0).fe.numRoots, u ≠ u₁.val →
    readRootInsCount (canonicalTreeLayout h w 0).fe t.mem u =
      readRootInsCount (canonicalTreeLayout h w 0).fe s₂.mem u
  /-- Rebuilt shared root pool, `RootSubtreeRep`, and subtree semantics at `t.mem`. -/
  state : RebuildLvl1State h w c1 u₁ scheme g S valOf cnts rawVals t.mem
  /-- Amortized Stage-3 memory cost against `100 * rootPoolPot`. -/
  pool_amort :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w 0
    let pe := rootPoolEnv tl.fe
    let arg := RebuildStage3Args.ofLayout tl 1 u₁.val u₁.val len extLen opMode c1
    memoryCost (rebuildStage3Prog arg) s₂ +
        100 * rootPoolPot pe (Function.update cnts u₁.val c1) t.mem ≤
      100 * rootPoolPot pe cnts s₂.mem + pass3InitSubCost P 1 + (48 + 76 * len) +
        2362 * c1 + (if opMode = 2 then 216 else 16)
  /-- Amortized Stage-3 memory cost against `rootForestPot` when `cnts` matches `rootCountsOf`. -/
  forest_amort :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w 0
    let fe := tl.fe
    let arg := RebuildStage3Args.ofLayout tl 1 u₁.val u₁.val len extLen opMode c1
    (∀ u < 2 * fe.numRoots, cnts u = rootCountsOf fe s₂.mem u) →
    memoryCost (rebuildStage3Prog arg) s₂ + rootForestPot fe t.mem +
        2500 * readRootInsCount fe s₂.mem u₁.val ≤
      rootForestPot fe s₂.mem + pass3InitSubCost P 1 + (48 + 76 * len) +
        4862 * c1 + (if opMode = 2 then 216 else 16)

section Lvl1

variable {w len opMode c1 : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
  {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
  {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
  {g : (canonicalSchedule h).SeedAssignment} {S : Finset (Fin (canonicalSchedule h).paddedUniv)}
  {xk₀ xk : Fin len → Fin (canonicalSchedule h).paddedUniv} {oc₀ oc : Fin len → ℕ}
  {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
  {cnts : ℕ → ℕ} {rawVals vals' : ℕ → ℕ → ℕ} {s₀ s_p1 s₂ s_i s_sub t : Memory.State}

private theorem rbs_lvl1_root_node
    (inp : RebuildStage3In h w 1 u₁.val len opMode c1 le_rfl
      (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁ scheme g S xk₀ xk oc₀ oc valOf
      cnts rawVals s₀ s_p1 s₂)
    (hit_i : ∀ i < len, readItemTuple (canonicalItemBuf h w 0) s_i.mem i =
      readItemTuple (canonicalItemBuf h w 0) s_p1.mem i)
    (hdone_s : ∀ i : Fin len,
      let it := readItemTuple (canonicalItemBuf h w 0) s_i.mem i.val
      let fe := (canonicalTreeLayout h w 0).fe
      let qB := (canonicalSchedule h).idBits 1 / 4
      slotCodeLevel qB it.f1 = 1 →
        readRootKey fe s_sub.mem u₁.val (slotCodeSlot qB it.f1) = it.f0 ∧
        readRootQuot fe s_sub.mem u₁.val (slotCodeSlot qB it.f1) = it.f2 ∧
        vals' u₁.val (slotCodeSlot qB it.f1) = (valOf (xk i)).val)
    (hq_s : ∀ s < c1, readRootQuot (canonicalTreeLayout h w 0).fe s_sub.mem u₁.val s <
      (canonicalSchedule h).quotUniv 1)
    (hinj_s : ∀ s₁ < c1, ∀ s₂ < c1,
      readRootKey (canonicalTreeLayout h w 0).fe s_sub.mem u₁.val s₁ =
        readRootKey (canonicalTreeLayout h w 0).fe s_sub.mem u₁.val s₂ → s₁ = s₂)
    (hfin : Pass3FinalizeRootPost h w 0 u₁.val c1 opMode cnts vals' s_sub t)
    (hmod_r : ModifiesStore (rebuildFp h 1 u₁ u₁.val opMode)
      (coreView h w 0 s₂.mem) (coreView h w 0 t.mem)) :
    let P := canonicalSchedule h
    let h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
    let sl := Function.extend xk
      (fun k => rebuildItemLvl P 1 (canonicalItemBuf h w 0) s_p1.mem (fun _ => 1) k.val)
      (fun _ => 0)
    ∃ tbl : StorageTable (P.idBits 1) (P.tableCap 1) (P.quotUniv 1) P.valBound,
      RootNodeRep P w ⟨g.seed 1 h1d u₁, tbl⟩ c1
        (fun f => (rootSpanWith h .seeds u₁.val f).get (coreView h w 0 t.mem)) (vals' u₁.val) ∧
      NodeStoreSem g S sl valOf le_rfl h1d u₁ tbl.tableMeta.dom tbl.query := by
  intro P h1d sl
  let fe := (canonicalTreeLayout h w 0).fe
  obtain ⟨tbl, htq⟩ := hfin.exists_tbl
  have hinj_t : ∀ a < c1, ∀ b < c1,
      readRootKey fe t.mem u₁.val a = readRootKey fe t.mem u₁.val b → a = b := fun a ha b hb he =>
    hinj_s a ha b hb ((hfin.key_quot_eq a ha).1.symm.trans (he.trans (hfin.key_quot_eq b hb).1))
  have hdone_t : ∀ i : Fin len,
      let f1 := (readItemTuple (canonicalItemBuf h w 0) s_p1.mem i.val).f1
      let sc := slotCodeSlot (P.idBits 1 / 4) f1
      slotCodeLevel (P.idBits 1 / 4) f1 = 1 →
        sc < c1 ∧ readRootKey fe t.mem u₁.val sc = (g.idAt 1 le_rfl h1d (xk i)).val ∧
        readRootQuot fe t.mem u₁.val sc = (g.quotAt 1 le_rfl h1d (xk i)).val ∧
        vals' u₁.val sc = (valOf (xk i)).val := fun i hlc => by
    have hti := hit_i i.val i.isLt
    obtain ⟨_, _, _, hsc, e0, e2⟩ := rebuild_lc1_info le_rfl inp.xk_img inp.p1 i hlc
    obtain ⟨dk, dq, dv⟩ := hdone_s i (by rwa [hti])
    rw [hti] at dk dq dv
    exact ⟨hsc, (hfin.key_quot_eq _ hsc).1.trans (dk.trans e0),
      (hfin.key_quot_eq _ hsc).2.trans (dq.trans e2), dv⟩
  have hrsd : g.seed 1 h1d u₁ = extractNodeSeed P 1 0 0 P.cap w
      (((rootSpanWith h .seeds u₁.val .seed).get (coreView h w 0 t.mem)).packWords w) := by
    rw [BitSpan.get_eq_of_disjoint (rootSpanWith h .seeds u₁.val .seed) hmod_r
      (Set.notMem_empty _)
      ((Set.disjoint_empty _).mono_right
        (rebuildFp_port_empty h u₁ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).subset)]
    exact rebuild_seed_eq_of_ready inp.u_le inp.ready h1d u₁
  have hsl_iff (i : Fin len) : sl (xk i) = 1 ↔
      slotCodeLevel (P.idBits 1 / 4)
        (readItemTuple (canonicalItemBuf h w 0) s_p1.mem i.val).f1 = 1 := by
    rw [show sl (xk i) = _ from inp.xk_inj.extend_apply _ _ i]
    exact (rebuild_itemLvl_sub (extLvl := fun _ => 1) le_rfl inp.xk_img inp.p1
      (fun h2 => absurd h2 (by decide)) i).1 1 le_rfl h1d
  have hqry : ∀ x ∈ g.activeAt S 1 h1d u₁, sl x = 1 →
      tbl.query (g.idAt 1 le_rfl h1d x) = some (g.quotAt 1 le_rfl h1d x, valOf x) := by
    intro x hx hsl
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (inp.xk_img.symm ▸ hx)
    obtain ⟨hsc, dk, dq, dv⟩ := hdone_t i ((hsl_iff i).mp hsl)
    have hq := htq (g.idAt 1 le_rfl h1d (xk i))
    rw [(rootMapPrefix_eq_some_iff hinj_t).mpr ⟨hsc, dk⟩, Option.map_some, dq, dv] at hq
    obtain ⟨qv, hqv, hp⟩ := Option.map_eq_some_iff.mp hq
    exact hqv.trans (congrArg some (Prod.ext (Fin.ext (Prod.mk.inj hp).1)
      (Fin.ext (Prod.mk.inj hp).2)))
  refine ⟨tbl, (rootNodeRep_core_iff h inp.u_le (le_refl _) u₁ ⟨g.seed 1 h1d u₁, tbl⟩
      (vals' u₁.val) t.mem hrsd).mpr ⟨hfin.count_eq, hfin.count_le,
        hfin.insCount_eq.le.trans (hfin.count_le.trans (Nat.le_mul_of_pos_left _ Nat.two_pos)),
        fun s hs => lt_of_eq_of_lt (hfin.key_quot_eq s hs).2 (hq_s s hs), hinj_t, ?_, htq⟩,
    ⟨Finset.ext fun id => ⟨fun hm => ?_, fun hm => ?_⟩, hqry⟩⟩
  · rw [hfin.insCount_eq]
    exact hfin.slice_valid
  · obtain ⟨s, h1⟩ := Option.isSome_iff_exists.mp ((mem_dom_iff_isSome_of_query_map (htq id)).mp hm)
    obtain ⟨hs, hks⟩ := of_rootMapPrefix_eq_some h1
    obtain ⟨i, hlc, hsi⟩ := rebuild_root_slot_surj inp.p1 hs
    obtain ⟨_, dk, _, _⟩ := hdone_t i hlc
    rw [hsi] at dk
    exact Finset.mem_image.mpr ⟨xk i, Finset.mem_filter.mpr
      ⟨inp.xk_img ▸ Finset.mem_image_of_mem xk (Finset.mem_univ i), (hsl_iff i).mpr hlc⟩,
      Fin.ext (dk.symm.trans hks)⟩
  · obtain ⟨x, hxf, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hx, hsl⟩ := Finset.mem_filter.mp hxf
    exact (tbl.isSome_query_iff _).mp (Option.isSome_iff_exists.mpr ⟨_, hqry x hx hsl⟩)

private theorem rbs_lvl1_pack_state
    (inp : RebuildStage3In h w 1 u₁.val len opMode c1 le_rfl
      (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁ scheme g S xk₀ xk oc₀ oc valOf
      cnts rawVals s₀ s_p1 s₂)
    (hinit : Pass3InitSubPost h w 0 1 u₁ s₂ s_i)
    (hit_i : ∀ i < len, readItemTuple (canonicalItemBuf h w 0) s_i.mem i =
      readItemTuple (canonicalItemBuf h w 0) s_p1.mem i)
    (hsub : Pass3SubPost h w 0 1 u₁.val len c1 u₁ scheme cnts rawVals
      (fun k => ⟨(valOf (xk k)).val, (valOf (xk k)).isLt.trans_eq (canonicalSchedule_valBound h)⟩)
      (rebuildLeafSet g xk) s_i s_sub)
    (hsib : ∀ u, u ≠ u₁.val → ∀ s, vals' u s = rawVals u s)
    (hdone_s : ∀ i : Fin len,
      let it := readItemTuple (canonicalItemBuf h w 0) s_i.mem i.val
      let fe := (canonicalTreeLayout h w 0).fe
      let qB := (canonicalSchedule h).idBits 1 / 4
      slotCodeLevel qB it.f1 = 1 →
        readRootKey fe s_sub.mem u₁.val (slotCodeSlot qB it.f1) = it.f0 ∧
        readRootQuot fe s_sub.mem u₁.val (slotCodeSlot qB it.f1) = it.f2 ∧
        vals' u₁.val (slotCodeSlot qB it.f1) = (valOf (xk i)).val)
    (hq_s : ∀ s < c1, readRootQuot (canonicalTreeLayout h w 0).fe s_sub.mem u₁.val s <
      (canonicalSchedule h).quotUniv 1)
    (hinj_s : ∀ s₁ < c1, ∀ s₂ < c1,
      readRootKey (canonicalTreeLayout h w 0).fe s_sub.mem u₁.val s₁ =
        readRootKey (canonicalTreeLayout h w 0).fe s_sub.mem u₁.val s₂ → s₁ = s₂)
    (hfin : Pass3FinalizeRootPost h w 0 u₁.val c1 opMode cnts vals' s_sub t)
    (hmod_r : ModifiesStore (rebuildFp h 1 u₁ u₁.val opMode)
      (coreView h w 0 s₂.mem) (coreView h w 0 t.mem)) :
    RebuildLvl1State h w c1 u₁ scheme g S valOf cnts rawVals t.mem := by
  let P := canonicalSchedule h
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  obtain ⟨⟨inOf, lfOf, hin_sd, hlf_sd, hin_ok, hlf_ok⟩⟩ :=
    rebuild_build_sub_nodes (extLvl := fun _ => 1) (slBase := fun _ => 0) inp.u_le inp.v_lt.le
      le_rfl inp.load inp.xk_inj inp.xk_img inp.sp inp.p1
      (fun h2 => absurd h2 (by decide)) inp.ready hinit hit_i hsub inp.wait_keep
      hfin.modifies (fun _ => Set.notMem_empty _)
      (fun j _ _ v _ f _ hi => pass3FinalizeRootFp_disj_node h u₁.val opMode j v.val f hi)
  obtain ⟨tbl, hrn, hr_sem⟩ := rbs_lvl1_root_node inp hit_i hdone_s hq_s hinj_s hfin hmod_r
  let st_u : P.TreeState :=
    ⟨g.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩, fun u => ⟨g.seed 1 h1d u, tbl⟩, inOf, lfOf, 0⟩
  refine ⟨vals', st_u, Function.extend xk
      (fun k => rebuildItemLvl P 1 (canonicalItemBuf h w 0) s_p1.mem (fun _ => 1) k.val)
      (fun _ => 0),
    (sharedRootPoolRep_core_iff h inp.u_le inp.v_lt.le (le_refl _) _ vals' t.mem).mp hfin.pool_rep,
    fun u _ hnu i _ => hsib u hnu i, ?_,
    ⟨hrn, fun b => (SubtreeRep.iff_forall_inSubtree h (Or.inl rfl) 2 le_rfl P.two_le_depth
        (P.childNodeEquiv 1 (u₁, b)) (coreView h w 0 t.mem)).mpr
      ⟨fun j h2 hlt v hv =>
        (hin_ok j h2 hlt v ((P.inSubtree_step_iff u₁ v).mpr (Or.inr ⟨b, hv⟩))).1,
       fun v hv => (hlf_ok v ((P.inSubtree_step_iff u₁ v).mpr (Or.inr ⟨b, hv⟩))).1⟩⟩,
    fun x hx => ?_, fun j h1j hjd v hv => ?_,
    fun j h2 hlt v hv =>
      let ⟨_, _, hc, _⟩ := hin_ok j h2 hlt v hv
      hc,
    fun j h2 hjd v hv => ?_⟩
  · ext j hj u
    rcases eq_or_ne j 0 with rfl | h0
    · rw [st_u.seeds_zero]
      exact congrArg (g.seed 0 hj) (Fin.ext (Nat.lt_one_iff.mp u.isLt).symm)
    · rcases eq_or_ne j 1 with rfl | h1'
      · exact st_u.seeds_one hj u
      · rcases lt_or_eq_of_le hj with hlt | rfl
        · exact (st_u.seeds_inner (by omega) hlt hj u).trans (hin_sd j (by omega) hlt u)
        · exact (st_u.seeds_depth hj u).trans (hlf_sd u)
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (inp.xk_img.symm ▸ hx)
    rw [inp.xk_inj.extend_apply]
    exact rebuild_itemLvl_bounds le_rfl inp.xk_img inp.p1 (fun h2 => absurd h2 (by decide)) k
  · rcases Nat.eq_or_lt_of_le h1j with rfl | h2
    · obtain ⟨_, ha⟩ := hv
      rw [P.ancestorAt_refl] at ha
      subst v
      rw [st_u.nodeDom_one, funext (st_u.nodeQuery_one scheme h1j hjd u₁)]
      exact hr_sem
    · rcases lt_or_eq_of_le hjd with hlt | rfl
      · obtain ⟨_, hs, _⟩ := hin_ok j h2 hlt v hv
        rw [st_u.nodeDom_inner h1j h2 hlt hjd,
          funext (st_u.nodeQuery_inner scheme h1j h2 hlt hjd v)]
        exact hs
      · obtain ⟨_, hs, _⟩ := hlf_ok v hv
        rw [st_u.nodeDom_depth, funext (st_u.nodeQuery_depth scheme h1j hjd v)]
        exact hs
  · rcases lt_or_eq_of_le hjd with hlt | rfl
    · obtain ⟨_, _, _, ⟨hwd, hwl⟩, hwe⟩ := hin_ok j h2 hlt v hv
      rw [st_u.nodeWait_inner h2 hlt hjd]
      exact ⟨hwd, hwl, hwe⟩
    · obtain ⟨_, _, ⟨hwd, hwl⟩, hwe⟩ := hlf_ok v hv
      rw [st_u.nodeWait_depth]
      exact ⟨hwd, hwl, hwe⟩

/-- Paired `RebuildStage3Pre` and `Memory.FramedTriple` specification for `rebuildStage3Prog` at
`ℓ₀ = 1`, `base = 0`, under `U ≤ 2 ^ w` and strict `V < 2 ^ w`. -/
theorem rebuildStage3_lvl1_spec {extLen : ℕ}
    (inp : RebuildStage3In h w 1 u₁.val len opMode c1 le_rfl
      (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁ scheme g S xk₀ xk oc₀ oc valOf
      cnts rawVals s₀ s_p1 s₂)
    (hcnt_eq : cnts u₁.val = c1 + if opMode = 2 then 1 else 0)
    (hv_oth : ∀ u < 2 * (canonicalTreeLayout h w 0).fe.numRoots, u ≠ u₁.val →
      ∀ i < cnts u, rawVals u i < V) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w 0
    let arg := RebuildStage3Args.ofLayout tl 1 u₁.val u₁.val len extLen opMode c1
    RebuildStage3Pre w arg s₂ ∧
    Memory.FramedTriple w s₂ (rebuildStage3Prog arg)
      (pass3InitSubCost P 1 + (48 + 76 * len) +
        (2362 * c1 + 16 + if opMode = 2 then 36 * P.rootSlabSize + 8 else 0))
      (subtreeStepModSet h w 0)
      (fun _ t => RebuildStage3Lvl1Post h w len extLen opMode c1 u₁ scheme g S valOf
        cnts rawVals s₂ t) := by
  intro P tl arg
  let s_i := (Memory.spec 0).clientState s₂
    (pass3InitSubGenProg ⟨tl.leafStageEnv, innerParamsOf tl, 1, u₁.val⟩)
  let s_sub := (Memory.spec 0).clientState s_i (pass3SubGenProg
    ⟨tl.fe, nodeSubEnvOf tl, tl.wl.workSubtreeItemsOff, 1, u₁.val, len, opMode⟩)
  obtain ⟨hfit1, hi_pre, hs_pre, hmc_i, hmc_s, hi_ft, hs_ft, hinit, _, hit_i, hsub⟩ :=
    rbs_run_init_sub inp (fun _ => (Nat.le_add_right c1 _).trans_eq hcnt_eq.symm)
  obtain ⟨vals', hrep', hsib, _, hr1⟩ := hsub.root_post
  obtain ⟨hdone_s, hq_s, hv_u, hinj_s⟩ := hr1 rfl
  have hfr_s : 0 + totalSpaceWords h w ≤ s_sub.frontier :=
    ((Nat.zero_add _).le.trans inp.frontier_le).trans_eq
      (hsub.frontier_eq.trans hinit.frontier_eq).symm
  obtain ⟨hf_pre, hf_raw⟩ := pass3FinalizeRootLvl1_spec inp.u_le inp.v_lt.le hfr_s hsub.wf
    u₁.isLt hrep' hcnt_eq hq_s hinj_s hv_u
    (fun u hu hnu i hi => lt_of_eq_of_lt (hsib u hnu i) (hv_oth u hu hnu i hi))
  obtain ⟨_, t, _, _, hf_ft, _, hfin⟩ := hf_raw.exists_eq
  have hhdr (u : ℕ) (hu : u < tl.fe.numRoots) :=
    rbs_s3_hdr inp.u_le hinit.modifies hsub.modifies hu
  have hmod_r :=
    ((hinit.modifies.mono (pass3InitFp_sub_rebuildFp h u₁ u₁.val opMode) Set.Subset.rfl).trans
      (hsub.modifies.mono (pass3SubFp_sub_rebuildFp h u₁ u₁.val opMode) Set.Subset.rfl)).trans
      (hfin.modifies.mono (pass3FinFp_sub_rebuildFp h u₁ opMode) Set.Subset.rfl)
  have hmc : memoryCost (rebuildStage3Prog arg) s₂ ≤
      pass3InitSubCost P 1 + (48 + 76 * len) +
        memoryCost (pass3FinalizeRootLvl1GenProg ⟨tl.fe, u₁.val, c1, opMode⟩) s_sub := by
    dsimp only [rebuildStage3Prog]
    rw [memoryCost_bind', memoryCost_bind', ite_eq_left (show arg.sub.lvl0 = 1 from rfl)]
    exact (Nat.add_assoc _ _ _).symm.le.trans
      (Nat.add_le_add_right (Nat.add_le_add hmc_i hmc_s) _)
  have hpost : RebuildStage3Lvl1Post h w len extLen opMode c1 u₁ scheme g S valOf
      cnts rawVals s₂ t := by
    refine ⟨hfin.frontier_eq.trans (hsub.frontier_eq.trans hinit.frontier_eq), hfin.wf, hmod_r,
      hfin.count_eq, hfin.insCount_eq,
      fun u hu hnu => (hfin.count_oth u hu hnu).trans (hhdr u hu).1,
      fun u hu hnu => (hfin.insCount_oth u hu hnu).trans (hhdr u hu).2,
      rbs_lvl1_pack_state inp hinit hit_i hsub hsib hdone_s hq_s hinj_s hfin hmod_r,
      ?_, fun hcm => ?_⟩
    · have ha := hfin.pool_amort
      have hpp := (hsub.poolPot_eq cnts).trans (hinit.poolPot_eq cnts)
      dsimp only [s_sub, s_i, arg, tl, P] at hmc ha hpp ⊢
      omega
    · have ha := hfin.forest_amort fun u hu =>
        (hcm u hu).trans (rootCountsOf_apply_congr fun hlt => (hhdr u hlt).1).symm
      have hfp := hsub.forestPot_eq.trans hinit.forestPot_eq
      have hins := (hhdr u₁.val u₁.isLt).2
      dsimp only [s_sub, s_i, arg, tl, P] at hmc ha hfp hins ⊢
      omega
  refine ⟨⟨hfit1, hi_pre, hs_pre, fun _ => hf_pre, fun hne => (hne rfl).elim⟩, ?_⟩
  dsimp only [rebuildStage3Prog]
  let cf := 2362 * c1 + 16 + if opMode = 2 then 36 * tl.fe.slabSize + 8 else 0
  refine (FramedTriple.call_eq (c₂ := (48 + 76 * len) + cf) hi_ft Set.Subset.rfl
    (FramedTriple.call_eq (c₂ := cf) hs_ft Set.Subset.rfl ?_)).mono
    (Nat.add_assoc _ _ _).symm.le (fun _ _ hp => hp)
  rw [ite_eq_left (show arg.sub.lvl0 = 1 from rfl)]
  exact FramedTriple.call_eq_tail hf_ft Set.subset_union_right hpost

end Lvl1

/-- Postcondition of `rebuildStage3_ge2_spec` at `2 ≤ ℓ₀ ≤ depth`, `base = 0`. -/
structure RebuildStage3Ge2Post (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w ℓ₀ u₁ len extLen opMode c1 : ℕ)
    (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (g : (canonicalSchedule h).SeedAssignment)
    (S : Finset (Fin (canonicalSchedule h).paddedUniv))
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv)
    (valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (cnts : ℕ → ℕ) (rawVals : ℕ → ℕ → ℕ)
    (tbl₀ : ∀ j, 2 ≤ j → j < ℓ₀ →
      StorageTable ((canonicalSchedule h).idBits j) ((canonicalSchedule h).tableCap j)
        ((canonicalSchedule h).quotUniv j) (canonicalSchedule h).valBound)
    (wl₀ : ∀ j, 2 ≤ j → j < ℓ₀ →
      WaitingList ((canonicalSchedule h).idBits j) ((canonicalSchedule h).idBits (j - 1))
        ((canonicalSchedule h).waitCap j))
    (s_p1 s₂ t : Memory.State) : Prop where
  /-- Memory frontier is unchanged. -/
  frontier_eq : t.frontier = s₂.frontier
  /-- Exit memory state is `w`-bit well-formed. -/
  wf : Memory.WellFormed w t
  /-- `coreView` modification stays inside `rebuildFp`. -/
  mod_reb : ModifiesStore (rebuildFp h ℓ₀ u₀ u₁ opMode)
    (coreView h w 0 s₂.mem) (coreView h w 0 t.mem)
  /-- Intermediate post-`pass3Sub` state with preserved external table, root headers/keys/quots, and
  `Pass3AncPost`. -/
  anc :
    ∃ s_sub : Memory.State,
      (∀ r < extLen, readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0 u₁ 0) s_sub.mem r =
        readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0 u₁ 0) s₂.mem r) ∧
      (∀ u < (canonicalTreeLayout h w 0).fe.numRoots,
        readRootCount (canonicalTreeLayout h w 0).fe s_sub.mem u =
          readRootCount (canonicalTreeLayout h w 0).fe s₂.mem u ∧
        readRootInsCount (canonicalTreeLayout h w 0).fe s_sub.mem u =
          readRootInsCount (canonicalTreeLayout h w 0).fe s₂.mem u) ∧
      (∀ s < (canonicalTreeLayout h w 0).fe.tableCap1,
        readRootKey (canonicalTreeLayout h w 0).fe s_sub.mem u₁ s =
          readRootKey (canonicalTreeLayout h w 0).fe s₂.mem u₁ s ∧
        readRootQuot (canonicalTreeLayout h w 0).fe s_sub.mem u₁ s =
          readRootQuot (canonicalTreeLayout h w 0).fe s₂.mem u₁ s) ∧
      Pass3AncPost h w 0 ℓ₀ u₁ len extLen opMode hℓ₀ u₀ g xk (rebuildUext g xk h2₀)
        (fun k => ⟨(valOf (xk k)).val, (valOf (xk k)).isLt.trans_eq (canonicalSchedule_valBound h)⟩)
        cnts rawVals tbl₀ wl₀ s_sub t
  /-- Assembled in-subtree nodes at `t.mem` for any valid `extLvl` and base storage-level map. -/
  sub_nodes : ∀ (extLvl : ℕ → ℕ) (slBase : Fin (canonicalSchedule h).paddedUniv → ℕ),
    (∀ r < (rebuildUext g xk h2₀).card, 1 ≤ extLvl r ∧ extLvl r < ℓ₀) →
    RebuildSubNodes h w ℓ₀ hℓ₀ u₀ scheme g S
      (Function.extend xk
        (fun k => rebuildItemLvl (canonicalSchedule h) ℓ₀ (canonicalItemBuf h w 0)
          s_p1.mem extLvl k.val) slBase) valOf t.mem
  /-- Amortized Stage-3 memory cost from the pre-pass forest potential to `rootForestPot`. -/
  forest_amort :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w 0
    let fe := tl.fe
    let arg := RebuildStage3Args.ofLayout tl ℓ₀ u₁ u₀.val len extLen opMode c1
    (∀ u < 2 * fe.numRoots, u ≠ u₁ → cnts u = rootCountsOf fe s₂.mem u) →
    memoryCost (rebuildStage3Prog arg) s₂ + rootForestPot fe t.mem ≤
      (100 * rootPoolPot (rootPoolEnv fe) cnts s₂.mem +
        2500 * ∑ u ∈ Finset.range fe.numRoots, readRootInsCount fe s₂.mem u) +
      pass3InitSubCost P ℓ₀ + (48 + 76 * len) + pass3AncAmortCost P ℓ₀ len extLen

private theorem rbs_ancFp_disj_sub (h : ValidRegime U V n R p_min q_min p_max q_max)
    {ℓ₀ u₁ : ℕ} (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (hu₁ : u₁ < (canonicalSchedule h).numNodes 1) :
    ∀ j, 2 ≤ j → j ≤ (canonicalSchedule h).depth →
      ∀ v : Fin ((canonicalSchedule h).numNodes j), (canonicalSchedule h).InSubtree ℓ₀ u₀ j v →
      ∀ f : NodeSlot, ∀ i ∈ (nodeSpanWith h .seeds j v.val f).bits,
        i ∉ (pass3AncFp h ℓ₀ u₀ u₁).bits (nodeSpanWith h .seeds j v.val f).port :=
  fun j h2j hjd v ⟨h0j, _⟩ f _ hi hF => by
    rcases hF with hs | ⟨_, _, hp, hb⟩ | ⟨hp, hb⟩ | ⟨m, h2m, hmd, hlt, _, _, hp, hb⟩
    · exact nodeSpan_port_not_nonRep h j v.val f (by
        rw [hs]
        simp only [nonRepStreamRegions, Set.mem_ofPred_eq, CoreRegion.toFin]
        decide)
    · exact Set.disjoint_left.mp (rootSpan_disj_nodeSpan h (Or.inl rfl) hu₁ h2j hjd v.isLt hp) hb hi
    · exact Set.disjoint_left.mp (nodeSpan_disj_rootPoolVal h j v.val f hp.symm) hb hi
    · exact Set.disjoint_left.mp (nodeSpanWith_disjoint h (Or.inl rfl) h2j hjd h2m hmd
        v.isLt (Fin.isLt _) (fun he => Nat.ne_of_gt (hlt.trans_le h0j) (Prod.mk.inj he).1)
        hp.symm) hi hb

section Ge2

variable {w ℓ₀ u₁ len extLen opMode c1 : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
  {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth} {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
  {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
  {g : (canonicalSchedule h).SeedAssignment} {S : Finset (Fin (canonicalSchedule h).paddedUniv)}
  {xk₀ xk : Fin len → Fin (canonicalSchedule h).paddedUniv} {oc₀ oc : Fin len → ℕ}
  {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
  {cnts : ℕ → ℕ} {rawVals : ℕ → ℕ → ℕ}
  {tbl₀ : ∀ j, 2 ≤ j → j < ℓ₀ →
    StorageTable ((canonicalSchedule h).idBits j) ((canonicalSchedule h).tableCap j)
      ((canonicalSchedule h).quotUniv j) (canonicalSchedule h).valBound}
  {wl₀ : ∀ j, 2 ≤ j → j < ℓ₀ →
    WaitingList ((canonicalSchedule h).idBits j) ((canonicalSchedule h).idBits (j - 1))
      ((canonicalSchedule h).waitCap j)}
  {s₀ s_p1 s₂ : Memory.State}

private theorem rbs_ge2_post {s_i s_sub t : Memory.State} (h2₀ : 2 ≤ ℓ₀)
    (inp : RebuildStage3In h w ℓ₀ u₁ len opMode c1 (Nat.one_le_of_lt h2₀) hℓ₀ u₀ scheme g S
      xk₀ xk oc₀ oc valOf cnts rawVals s₀ s_p1 s₂)
    (hinit : Pass3InitSubPost h w 0 ℓ₀ u₀ s₂ s_i)
    (hit_i : ∀ i < len, readItemTuple (canonicalItemBuf h w 0) s_i.mem i =
      readItemTuple (canonicalItemBuf h w 0) s_p1.mem i)
    (hsub : Pass3SubPost h w 0 ℓ₀ u₁ len c1 u₀ scheme cnts rawVals
      (fun k => ⟨(valOf (xk k)).val, (valOf (xk k)).isLt.trans_eq (canonicalSchedule_valBound h)⟩)
      (rebuildLeafSet g xk) s_i s_sub)
    (hext_s : ∀ r < extLen, readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0 u₁ 0) s_sub.mem r =
      readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0 u₁ 0) s₂.mem r)
    (hanc : Pass3AncPost h w 0 ℓ₀ u₁ len extLen opMode hℓ₀ u₀ g xk (rebuildUext g xk h2₀)
      (fun k => ⟨(valOf (xk k)).val, (valOf (xk k)).isLt.trans_eq (canonicalSchedule_valBound h)⟩)
      cnts rawVals tbl₀ wl₀ s_sub t)
    (hmc :
      let tl := canonicalTreeLayout h w 0
      memoryCost (rebuildStage3Prog
          (RebuildStage3Args.ofLayout tl ℓ₀ u₁ u₀.val len extLen opMode c1)) s₂ ≤
        pass3InitSubCost (canonicalSchedule h) ℓ₀ + (48 + 76 * len) +
          memoryCost (pass3AncGenProg ⟨tl.fe, stepWaitCtxOf tl, sub3ParamsOf tl,
            tl.dl.payloadBaseOff, tl.sp.memBits, tl.wl.workSubtreeItemsOff,
            tl.wl.workRootOverflowSlotsOff, ℓ₀, u₁, len, extLen, opMode⟩) s_sub) :
    RebuildStage3Ge2Post h w ℓ₀ u₁ len extLen opMode c1 h2₀ hℓ₀ u₀ scheme g S xk
      valOf cnts rawVals tbl₀ wl₀ s_p1 s₂ t := by
  let tl := canonicalTreeLayout h w 0
  obtain ⟨hse, _⟩ := rebuild_subFp_ge2_empty (u₁ := u₁) h h2₀ u₀
  have hhdr (u : ℕ) (hu : u < tl.fe.numRoots) :=
    rbs_s3_hdr inp.u_le hinit.modifies hsub.modifies hu
  have hrm1 := (rebuild_rootMeta_of_mod h inp.u_le hinit.modifies
    (Set.notMem_empty _) (pass3InitSubFp_port_empty h (by decide)) ⟨u₁, inp.root_lt⟩).1
  have hrm2 := (rebuild_rootMeta_of_mod h inp.u_le hsub.modifies
    (Set.notMem_empty _) (hse (by decide)) ⟨u₁, inp.root_lt⟩).1
  have hmod_r :=
    ((hinit.modifies.mono (pass3InitFp_sub_rebuildFp h u₀ u₁ opMode) Set.Subset.rfl).trans
      (hsub.modifies.mono (pass3SubFp_sub_rebuildFp h u₀ u₁ opMode) Set.Subset.rfl)).trans
      (hanc.modifies.mono (pass3AncFp_sub_rebuildFp h h2₀ u₀ u₁ opMode) Set.Subset.rfl)
  refine ⟨hanc.frontier_eq.trans (hsub.frontier_eq.trans hinit.frontier_eq), hanc.wf, hmod_r,
    ⟨s_sub, hext_s, hhdr, fun s hs => ⟨(hrm2 s hs).1.trans (hrm1 s hs).1,
      (hrm2 s hs).2.trans (hrm1 s hs).2⟩, hanc⟩,
    fun extLvl slBase he => rebuild_build_sub_nodes (extLvl := extLvl) (slBase := slBase)
      inp.u_le inp.v_lt.le (Nat.one_le_of_lt h2₀) inp.load inp.xk_inj inp.xk_img
      inp.sp inp.p1 (fun _ => he) inp.ready hinit hit_i hsub inp.wait_keep hanc.modifies
      (fun _ => Set.notMem_empty _) (rbs_ancFp_disj_sub h u₀ inp.root_lt),
    fun hcm => ?_⟩
  have ha := hanc.forest_amort fun u hu hnu =>
    (hcm u hu hnu).trans (rootCountsOf_apply_congr fun hlt => (hhdr u hlt).1).symm
  have hpp := (hsub.poolPot_eq cnts).trans (hinit.poolPot_eq cnts)
  have hsum : ∑ u ∈ Finset.range (canonicalTreeLayout h w 0).fe.numRoots,
        readRootInsCount (canonicalTreeLayout h w 0).fe s_sub.mem u =
      ∑ u ∈ Finset.range (canonicalTreeLayout h w 0).fe.numRoots,
        readRootInsCount (canonicalTreeLayout h w 0).fe s₂.mem u :=
    Finset.sum_congr rfl fun u hu => (hhdr u (Finset.mem_range.mp hu)).2
  dsimp only at hmc
  rw [hpp, hsum] at ha
  omega

/-- Paired `RebuildStage3Pre` and `Memory.FramedTriple` specification for `rebuildStage3Prog` at
`2 ≤ ℓ₀ ≤ depth`, `base = 0`, under `U ≤ 2 ^ w` and strict `V < 2 ^ w`, given a callback building
`Pass3AncCtx` at the post-`pass3Sub` state. -/
theorem rebuildStage3_ge2_spec (h2₀ : 2 ≤ ℓ₀)
    (inp : RebuildStage3In h w ℓ₀ u₁ len opMode c1 (Nat.one_le_of_lt h2₀) hℓ₀ u₀ scheme g S
      xk₀ xk oc₀ oc valOf cnts rawVals s₀ s_p1 s₂)
    (hmk_anc :
      ∀ (s_i s_sub : Memory.State),
        s_sub.frontier = s₂.frontier → Memory.WellFormed w s_i → Memory.WellFormed w s_sub →
        ModifiesStore (pass3InitSubFp h ℓ₀ u₀) (coreView h w 0 s₂.mem) (coreView h w 0 s_i.mem) →
        ModifiesStore (pass3SubFp h ℓ₀ u₀ u₁) (coreView h w 0 s_i.mem) (coreView h w 0 s_sub.mem) →
        SeedsAndDescReady h w 0 g s_sub.mem →
        RootPoolRep (2 ^ (canonicalTreeLayout h w 0).fe.valBits)
          (rootPoolEnv (canonicalTreeLayout h w 0).fe) cnts rawVals s_sub.mem →
        (∀ i < len, readItemTuple (canonicalItemBuf h w 0) s_sub.mem i =
          readItemTuple (canonicalItemBuf h w 0) s_p1.mem i) →
        (∀ r < extLen, readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0 u₁ 0) s_sub.mem r =
          readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0 u₁ 0) s₂.mem r) →
        Pass3AncCtx h w 0 ℓ₀ u₁ len extLen opMode h2₀ hℓ₀ u₀ g xk (rebuildUext g xk h2₀)
          (fun k =>
            ⟨(valOf (xk k)).val, (valOf (xk k)).isLt.trans_eq (canonicalSchedule_valBound h)⟩)
          cnts rawVals tbl₀ wl₀ s_sub) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w 0
    let arg := RebuildStage3Args.ofLayout tl ℓ₀ u₁ u₀.val len extLen opMode c1
    RebuildStage3Pre w arg s₂ ∧
    Memory.FramedTriple w s₂ (rebuildStage3Prog arg)
      (pass3InitSubCost P ℓ₀ + (48 + 76 * len) + pass3AncCost P ℓ₀ len extLen)
      (subtreeStepModSet h w 0)
      (fun _ t => RebuildStage3Ge2Post h w ℓ₀ u₁ len extLen opMode c1 h2₀ hℓ₀ u₀ scheme g S xk
        valOf cnts rawVals tbl₀ wl₀ s_p1 s₂ t) := by
  intro P tl arg
  have h1 := Nat.one_le_of_lt h2₀
  let s_i := (Memory.spec 0).clientState s₂
    (pass3InitSubGenProg ⟨tl.leafStageEnv, innerParamsOf tl, ℓ₀, u₀.val⟩)
  let s_sub := (Memory.spec 0).clientState s_i (pass3SubGenProg
    ⟨tl.fe, nodeSubEnvOf tl, tl.wl.workSubtreeItemsOff, ℓ₀, u₁, len, opMode⟩)
  let aa : Pass3AncArgs := ⟨tl.fe, stepWaitCtxOf tl, sub3ParamsOf tl, tl.dl.payloadBaseOff,
    tl.sp.memBits, tl.wl.workSubtreeItemsOff, tl.wl.workRootOverflowSlotsOff,
    ℓ₀, u₁, len, extLen, opMode⟩
  obtain ⟨hfit1, hi_pre, hs_pre, hmc_i, hmc_s, hi_ft, hs_ft, hinit, hrdy_i, hit_i, hsub⟩ :=
    rbs_run_init_sub inp (fun h1' => absurd h1' (Nat.ne_of_gt h2₀))
  obtain ⟨_, hrep', _, hve, _⟩ := hsub.root_post
  rw [hve h2₀] at hrep'
  obtain ⟨hse, _⟩ := rebuild_subFp_ge2_empty (u₁ := u₁) h h2₀ u₀
  have hlen_wm := (inp.load.len_le_nHigh inp.xk_inj inp.xk_img h1).trans
    (nHigh_le_workMax P h1 hℓ₀)
  have hrdy_s := rebuild_ready_of_mod h inp.u_le hinit.wf hsub.wf hsub.modifies
    (Set.notMem_empty CoreRegion.clmul) (hse (by decide)) (hse (by decide)) (hse (by decide)) hrdy_i
  have hit_s : ∀ i < len, readItemTuple (canonicalItemBuf h w 0) s_sub.mem i =
      readItemTuple (canonicalItemBuf h w 0) s_p1.mem i := fun i hi =>
    (rebuild_item_of_mod h hinit.wf hsub.wf hsub.modifies (hse (by decide))
      (hi.trans_le hlen_wm)).trans (hit_i i hi)
  have hc0 := hmk_anc s₂ s₂ rfl inp.wf inp.wf
    (ModifiesStore.refl _ _) (ModifiesStore.refl _ _)
    inp.ready inp.pool_rep inp.items_eq (fun _ _ => rfl)
  have hext_wm : extLen ≤ workMaxSubtreeItems P :=
    hc0.uext_card.symm.le.trans
      (((Finset.card_le_univ (rebuildUext g xk h2₀)).trans_eq (Fintype.card_fin len)).trans
        hlen_wm)
  have hext_s : ∀ r < extLen, readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0 u₁ 0) s_sub.mem r =
      readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0 u₁ 0) s₂.mem r := fun r hr =>
    (rebuild_ext_of_mod h hinit.wf hsub.wf hsub.modifies (hse (by decide))
      (hr.trans_le hext_wm)).trans
    (rebuild_ext_of_mod h inp.wf hinit.wf hinit.modifies
      (pass3InitSubFp_port_empty h (by decide)) (hr.trans_le hext_wm))
  have hactx := hmk_anc s_i s_sub (hsub.frontier_eq.trans hinit.frontier_eq) hinit.wf hsub.wf
    hinit.modifies hsub.modifies hrdy_s hrep' hit_s hext_s
  obtain ⟨ha_pre, ha_raw⟩ := pass3Anc_spec hactx
  obtain ⟨_, _, _, _, ha_ft, _, hanc⟩ := ha_raw.exists_eq
  have hne1 : arg.sub.lvl0 ≠ 1 := Nat.ne_of_gt h2₀
  have hmc : memoryCost (rebuildStage3Prog arg) s₂ ≤
      pass3InitSubCost P ℓ₀ + (48 + 76 * len) + memoryCost (pass3AncGenProg aa) s_sub := by
    dsimp only [rebuildStage3Prog]
    rw [memoryCost_bind', memoryCost_bind', ite_eq_right hne1]
    exact (Nat.add_assoc _ _ _).symm.le.trans
      (Nat.add_le_add_right (Nat.add_le_add hmc_i hmc_s) _)
  have hpost := rbs_ge2_post h2₀ inp hinit hit_i hsub hext_s hanc hmc
  refine ⟨⟨hfit1, hi_pre, hs_pre, fun h1' => (hne1 h1').elim, fun _ => ha_pre⟩, ?_⟩
  dsimp only [rebuildStage3Prog]
  let ca := pass3AncCost P ℓ₀ len extLen
  refine (FramedTriple.call_eq (c₂ := (48 + 76 * len) + ca) hi_ft Set.Subset.rfl
    (FramedTriple.call_eq (c₂ := ca) hs_ft Set.Subset.rfl ?_)).mono
    (Nat.add_assoc _ _ _).symm.le (fun _ _ hp => hp)
  rw [ite_eq_right hne1]
  exact FramedTriple.call_eq_tail ha_ft Set.Subset.rfl hpost

end Ge2

end Stage3

-- Closed witness: Stage-3 realization certificate and `RebuildStage3Args.ofLayout` projections.
private example :
    RealizesBounded .exact rebuildStage3Prog encode encode
      RebuildStage3Pre (fun _ _ => 0) ∧
    ∀ (tl : TreeLayout) (ℓ₀ u₁ u₀ len extLen opMode c1 : ℕ),
      let a := RebuildStage3Args.ofLayout tl ℓ₀ u₁ u₀ len extLen opMode c1
      a.sub.lvl0 = ℓ₀ ∧ a.sub.rootU1 = u₁ ∧ a.subRoot = u₀ ∧
      a.extLen = extLen ∧ a.c1 = c1 :=
  ⟨realizesBounded_rebuildStage3, fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

end
