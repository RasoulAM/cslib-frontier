/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Ports
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsTabInit
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.CoreStep
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Regions
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.TransBuild
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Init
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Query
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.StrideOmega.Facts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Static-Table and Empty Root-Forest Initialization on `coreSig`

Original formalization infrastructure for initializing the subconstant-redundancy dynamic
dictionary ([LiLiangYuZhou2024], `arXiv:2310.20536v1`, Section 5, including Sections 5.5 and 5.6)
on the two-port `coreSig` interface (`CorePort.cfg` read-only, `CorePort.core` anchored at
`base = 0`), over `Basis.exact` with `¬ReadsWidth` and without requiring zero-initialized
`CorePort.core` memory.

`exists_initStaticTables_core` sequences `sampleSchemeLoop`, `initClmulTabGenProg`,
`initMinimapTablesGenProg`, an unrolled `(depth + 1)`-row `writeLevelDescGenProg` sequence,
`initDfsLookupTabGenProg` guarded by a runtime `3 ≤ depth` branch (skipping at `depth = 2`), and
`rootInitAllGenProg`. It establishes `StaticInitPost` in `cInit * n` expected steps (universal
`nScr` and `cInit`) with exact `DynamicMatching.schemePMF` marginal law on the extracted leaf
scheme, under `U ≤ 2 ^ w` and `V ≤ 2 ^ w`. **Code-indexing note:** `emit h tmp` is indexed by the
regime proof `h` (not by `w`, and not parameter-free) because the level-descriptor stage embeds the
`w`-independent canonical `mkCanonicalLevelDesc` constants for all `depth + 1` rows as unrolled
`.const` instructions (as a remark about the construction, this emits `O(depth + 1)` instructions;
the theorem statement does not bound code size); the other five stages are parameter-free.

Keeping static-table initialization separate from subsequent router-seed sampling isolates
`initMinimapTablesGenProg`'s word-level frame (which can overlap the seed region when
`w > seedRegionOffOf P`), so callers fix the post-table seed assignment on each supported outcome
before sampling router seeds and recover exact independence from the leaf scheme.

## Main definitions

* `StaticInitPost`: flat `base = 0` memory postcondition collecting `ClmulTabRep`, the six static
  table invariants of `TreeMemRep` (including `ChooseTabRep`), empty `RootStorageRep`, and
  `rootForestPot = 0`.

## Main results

* `StaticInitPost.congr_of_bits`: `width ≤ w` bit-slice congruence for `StaticInitPost` over
  `[schemeBitOffOf P, seedRegionOffOf P)` and `[forestBitOffOf P, rootPoolValOff tl.fe)` under
  `U ≤ 2 ^ w` alone (without `V ≤ 2 ^ w`).
* `exists_initStaticTables_core`: `h`-indexed (width-independent), `¬ReadsWidth` two-port
  `CodeExecDist` emitter establishing `StaticInitPost` and exact `DynamicMatching.schemePMF` law in
  `cInit * n` expected steps.

## Implementation notes

A closing unconditional `private example` (via `Ops.exists_validRegime_four_le_depth` at
`w = 2 * L`, `U = 2 ^ w`, `V = 2`, and `4 ≤ depth`) exercises `exists_initStaticTables_core`
(including the `3 ≤ depth` DFS lookup-table branch) and `StaticInitPost.congr_of_bits` (across a
one-bit `writeBitsAt` at `seedRegionOffOf`) over dirty (all-`1`) `CorePort.core` memory.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Init

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.WordRAM.FourRussians
open Cslib.WordRAM.AddressSpace (CodeExecDist CodeExecPeak ofMem_bounded)
open Cslib.WordRAM.AddressSpace.Code
  (readsWidth_branch readsWidth_ofCode readsWidth_op readsWidth_skip)
open Cslib.WordRAM.AddressSpace.Data (embedWordRAM_addressSpaces_self)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.SuccinctWhp (BTreeSlice)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsProbe
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsTabInit
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SchemeSampler
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
open Cslib.Probability (trinomialStep trinomialDeg_le_three_mul)
open Cslib.Probability.PMF (map_congr_on_support)
open Cslib.Tactic.StrideOmega (mul_add_le_of_lt)
open scoped ENNReal

/-! ## Section 1: Contracts, Canonical Geometry, and Bit-Slice Congruence -/

section Contracts

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Flat `base = 0` memory postcondition produced by `exists_initStaticTables_core`, bundling
`ClmulTabRep`, the six static-table invariants of `TreeMemRep` (including `ChooseTabRep`), empty
`RootStorageRep` across all level-`1` roots, and zero root-forest potential. -/
structure StaticInitPost (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (mem : ℕ → ℕ) : Prop where
  /-- Shared Four-Russians `clmul` lookup table at `base = 0`. -/
  clmulRep : ClmulTabRep (canonicalTreeLayout h w 0).dfs.sc.clmulBase
    (clmulChunkBits (canonicalSchedule h).cap) w mem
  /-- Extracted Fisher-Yates leaf permutation scheme equals `scheme`. -/
  schemeExtracted : extractScheme (canonicalTreeLayout h w 0).mm.streamBase
    (schemeBitOffOf (canonicalSchedule h)) (schemeElemBitsOf (canonicalSchedule h)) w
    (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) mem = scheme
  /-- Shared leaf minimap `powK` and `subTab` lookup tables. -/
  mmTabRep : MinimapTablesRep (canonicalTreeLayout h w 0).mm (leafX (canonicalSchedule h))
    scheme mem
  /-- Shared leaf minimap transition and relocation tables. -/
  mmTransRep : MinimapTransRep (canonicalTreeLayout h w 0).mm (canonicalTreeLayout h w 0).mmRep
    scheme mem
  /-- Persistent Pascal binomial table `chooseTab`. -/
  chooseRep : ChooseTabRep (canonicalTreeLayout h w 0).mm (canonicalTreeLayout h w 0).mmRep
    (chooseTabOffOf (canonicalSchedule h)) mem
  /-- Precomputed canonical `(depth + 1)`-row level-descriptor table. -/
  descRep : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
    (canonicalTreeLayout h w 0).mm.streamBase (descBaseOffOf (canonicalSchedule h))
    (descFieldBits (canonicalSchedule h)) w (canonicalSchedule h).cap mem
  /-- Precomputed level-`3` DFS lookup table (vacuous when `depth < 3`). -/
  dfsTabRep : DfsLookupTabRep (canonicalSchedule h) (canonicalTreeLayout h w 0).dfs
    (canonicalSchedule h).cap mem
  /-- Level-`1` root storage forest initialized to empty tables on every root. -/
  rootRep : RootStorageRep h (canonicalTreeLayout h w 0).fe
    (fun _ => StorageTable.empty _ _ ((canonicalSchedule h).quotUniv_pos 1)
      (canonicalSchedule h).val_pos) mem
  /-- Amortized level-`1` root-forest potential is zero. -/
  rootPot_zero : rootForestPot (canonicalTreeLayout h w 0).fe mem = 0

private abbrev SchOf (h : ValidRegime U V n R p_min q_min p_max q_max) : Type :=
  DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))

private abbrev ClAt (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (mem : ℕ → ℕ) : Prop :=
  ClmulTabRep (canonicalTreeLayout h w 0).dfs.sc.clmulBase
    (clmulChunkBits (canonicalSchedule h).cap) w mem

private abbrev DescAt (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (mem : ℕ → ℕ) : Prop :=
  LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
    (canonicalTreeLayout h w 0).mm.streamBase (descBaseOffOf (canonicalSchedule h))
    (descFieldBits (canonicalSchedule h)) w (canonicalSchedule h).cap mem

private abbrev DfsAt (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (mem : ℕ → ℕ) : Prop :=
  DfsLookupTabRep (canonicalSchedule h) (canonicalTreeLayout h w 0).dfs
    (canonicalSchedule h).cap mem

private abbrev BaseTabsRep (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (scheme : SchOf h) (mem : ℕ → ℕ) : Prop :=
  let P := canonicalSchedule h
  let sb := (canonicalTreeLayout h w 0).mm.streamBase
  let rl := canonicalMinimapReplaceLayout P
  extractScheme sb (schemeBitOffOf P) (schemeElemBitsOf P) w (leafU P) (leafN P) mem = scheme ∧
    MinimapTablesRep (canonicalMinimapEnv P w sb) (leafX P) scheme mem ∧
    MinimapTransRep (canonicalMinimapEnv P w sb) rl scheme mem ∧
    ChooseTabRep (canonicalMinimapEnv P w sb) rl (chooseTabOffOf P) mem

private theorem canonical_depth_le_log (h : ValidRegime U V n R p_min q_min p_max q_max) :
    (canonicalSchedule h).depth ≤ Nat.log 2 n ∧ (canonicalSchedule h).depth + 1 ≤ n := by
  have hd : (canonicalSchedule h).depth ≤ Nat.log 2 n :=
    (canonicalSchedule_depth h).le.trans
      (h.treeDepth_le_redundancyRatio.trans h.redundancyRatio_le_log)
  have hLn : Nat.log 2 n < n :=
    (Nat.lt_two_pow_self (n := Nat.log 2 n)).trans_le
      (Nat.pow_log_le_self 2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two h.two_le_n)))
  exact ⟨hd, by omega⟩

private theorem canonical_clmul_le_log (h : ValidRegime U V n R p_min q_min p_max q_max) :
    clmulChunkBits (canonicalSchedule h).cap ≤ Nat.log 2 n / 3 := by
  have hcb := clmulChunkBits_le n
  have hL4 := h.four_le_log
  rw [max_eq_left h.two_le_n, max_eq_right (by omega : 1 ≤ Nat.log 2 n / 3)] at hcb
  rwa [canonicalSchedule_cap h]

private structure InitArith (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) : Prop
    extends CoreForestGeom h w where
  n_lt : n < 2 ^ w
  log_lt : Nat.log 2 n < w
  two_le_w : 2 ≤ w

private theorem canonical_initArith {w : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : U ≤ 2 ^ w) : InitArith h w := by
  have hn2 := h.two_le_n
  have h2n := h.two_mul_n_le_univ
  have hL4 := h.four_le_log
  have hn_lt : n < 2 ^ w := by omega
  have hL_lt : Nat.log 2 n < w :=
    (Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega)).mpr hn_lt
  exact { canonical_coreForestGeom h hU with
    n_lt := hn_lt
    log_lt := hL_lt
    two_le_w := by omega }

private structure TabOrder (P : TreeSchedule) : Prop where
  el_desc : elemTabOffOf P ≤ descBaseOffOf P
  desc_sc : descBaseOffOf P ≤ dfsScratchOffOf P
  sc_tab : dfsScratchOffOf P ≤ dfsTabOffOf P
  tab_seed : dfsTabOffOf P ≤ seedRegionOffOf P

private theorem canonical_tabOrder (P : TreeSchedule) : TabOrder P := by
  refine ⟨?_, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  dsimp only [descBaseOffOf, mmBufOffOf, mmActOffOf]
  omega

private theorem rootPoolRep_zero_congr {V' : ℕ} {e : RootPoolEnv} {vals : ℕ → ℕ → ℕ}
    {mem mem' : ℕ → ℕ} (hK1 : 1 ≤ e.slabSize)
    (hp : RootPoolRep V' e (fun _ => 0) vals mem)
    (hdir : ∀ idx < 2 + e.numRoots, readDirField e mem' idx = readDirField e mem idx) :
    RootPoolRep V' e (fun _ => 0) vals mem' := by
  have hst := hp.st_eq
  rw [Finset.sum_const_zero] at hst
  have hs_le := Nat.le_mul_of_pos_right (readDirField e mem dirSUsedIdx) hK1
  have hs0 : readDirField e mem' dirSUsedIdx = 0 :=
    (hdir dirSUsedIdx (show 0 < 2 + e.numRoots by omega)).trans (by omega)
  have ht0 : readDirField e mem' dirTUsedIdx = 0 :=
    (hdir dirTUsedIdx (show 1 < 2 + e.numRoots by omega)).trans (by omega)
  have hsc0 (u : ℕ) (hu : u < e.numRoots) : readDirField e mem' (dirSlabCntIdx u) = 0 := by
    obtain ⟨_, hmul, _, _⟩ := hp.root_bounds u hu
    have hle := Nat.le_mul_of_pos_right (readDirField e mem (dirSlabCntIdx u)) hK1
    exact (hdir (dirSlabCntIdx u) (show 2 + u < 2 + e.numRoots by omega)).trans (by omega)
  refine ⟨Finset.sum_const_zero.le.trans (Nat.zero_le _),
    by simp only [hs0, ht0, Nat.zero_mul, Nat.add_zero, Finset.sum_const_zero],
    fun u hu => ⟨Nat.zero_le _, by rw [hsc0 u hu, Nat.zero_mul],
      (Nat.zero_sub _).le.trans_lt (Nat.mul_pos Nat.two_pos hK1),
      fun _ hi => absurd hi (Nat.not_lt_zero _)⟩,
    fun u hu _ hj => absurd (Nat.lt_of_lt_of_eq hj (hsc0 u hu)) (Nat.not_lt_zero _),
    fun _ hs => absurd (Nat.lt_of_lt_of_eq hs hs0) (Nat.not_lt_zero _),
    fun _ _ _ ho => absurd (Nat.lt_of_lt_of_eq ho (Nat.zero_sub _)) (Nat.not_lt_zero _),
    fun _ ht => absurd (Nat.lt_of_lt_of_eq ht ht0) (Nat.not_lt_zero _)⟩

private theorem emptyRootStorage_congr {w : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
    {mem mem' : ℕ → ℕ} (hU : U ≤ 2 ^ w)
    (hrep : RootStorageRep h (canonicalTreeLayout h w 0).fe
      (fun _ => StorageTable.empty _ _ ((canonicalSchedule h).quotUniv_pos 1)
        (canonicalSchedule h).val_pos) mem)
    (hpot : rootForestPot (canonicalTreeLayout h w 0).fe mem = 0)
    (hfor : ∀ off k, k ≤ w → forestBitOffOf (canonicalSchedule h) ≤ off →
      off + k ≤ rootPoolValOff (canonicalTreeLayout h w 0).fe →
      readBitsAt (canonicalTreeLayout h w 0).mm.streamBase off k w mem' =
        readBitsAt (canonicalTreeLayout h w 0).mm.streamBase off k w mem) :
    RootStorageRep h (canonicalTreeLayout h w 0).fe
      (fun _ => StorageTable.empty _ _ ((canonicalSchedule h).quotUniv_pos 1)
        (canonicalSchedule h).val_pos) mem' ∧
      rootForestPot (canonicalTreeLayout h w 0).fe mem' = 0 := by
  set fe := (canonicalTreeLayout h w 0).fe
  have hpb : fe.ptrBits ≤ w := (canonical_initArith h hU).ptr_le_w
  obtain ⟨h01, h12, h23, h34, h45, _, _, _, _, _, h2n_dir⟩ := rootOff_le fe
  have hhdr (o : ℕ) (ha : fe.forestBitOff ≤ o) (hb : o + fe.ptrBits ≤ rootSlicesOff fe) :=
    hfor o fe.ptrBits hpb ha (hb.trans (h12.trans (h23.trans (h34.trans h45))))
  have hdir (o : ℕ) (ha : rootPoolOff fe ≤ o) (hb : o + fe.ptrBits ≤ rootPoolValOff fe) :=
    hfor o fe.ptrBits hpb ((h01.trans (h12.trans (h23.trans h34))).trans ha) hb
  have hcnt0 (u : ℕ) (hu : u < fe.numRoots) : readRootCount fe mem u = 0 :=
    (hrep.count_eq_card_dom ⟨u, hu⟩).trans (by rw [StorageTable.dom_empty, Finset.card_empty])
  have hcnt0' (u : ℕ) (hu : u < fe.numRoots) : readRootCount fe mem' u = 0 :=
    (rootHdr_read_congr (hidx := 2 * u) (by omega) hhdr).trans (hcnt0 u hu)
  have hins (u : ℕ) (hu : u < fe.numRoots) :=
    rootHdr_read_congr (hidx := 2 * u + 1) (by omega) hhdr
  have hcnts0 : rootCountsOf fe mem = fun _ => 0 := funext fun u => by
    by_cases hu : u < fe.numRoots <;> simp only [rootCountsOf, hu, ↓reduceIte]
    exact hcnt0 u hu
  have hmap0 {m : ℕ → ℕ} {u : ℕ} (hc : readRootCount fe m u = 0) :
      rootMapOf fe m u = fun _ => none := funext fun _ => by
    simp only [rootMapOf, rootMapPrefix, hc, List.range_zero, List.find?_nil]
  obtain ⟨vals, hcore, _⟩ := hrep
  have hpool : RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe mem') vals mem' := by
    rw [rootCountsOf_congr hhdr, hcnts0]
    exact rootPoolRep_zero_congr (Nat.pow_pos (Nat.clog_pos Nat.one_lt_two (by omega)))
      (Eq.mp (congrArg (RootPoolRep V (rootPoolEnv fe) · vals mem) hcnts0) hcore.pool)
      fun idx hi => hdir _ (Nat.le_add_right _ _) ((Nat.add_assoc _ _ _).le.trans
        (Nat.add_le_add_left (mul_add_le_of_lt (hi.trans_le h2n_dir)) _))
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hnm_w, h2k_w, hvp_w⟩ := canonical_rootBTree_bounds h hU
  have hkb_w : 2 * fe.tMin * (fe.fpBits + 2) ≤ w :=
    (Nat.le_mul_of_pos_left _ Nat.two_pos).trans ((Nat.mul_assoc 2 _ _).symm.le.trans h2k_w)
  have hvb_w : 2 * fe.tMin * fe.valLaneBits + fe.valLaneBits ≤ w :=
    (Nat.succ_mul (2 * fe.tMin) fe.valLaneBits).symm.le.trans hvp_w
  refine ⟨⟨vals, ⟨hcore.fe_eq, hpool, fun u hu => (hins u hu).le.trans (hcore.insCount_le u hu),
    fun u hu _ hi => absurd (Nat.lt_of_lt_of_eq hi (hcnt0' u hu)) (Nat.not_lt_zero _),
    fun u hu _ hi => absurd (Nat.lt_of_lt_of_eq hi (hcnt0' u hu)) (Nat.not_lt_zero _),
    fun u hu => ?_⟩, fun u₁ _ => by
      simp only [StorageTable.query_empty, hmap0 (hcnt0' u₁.val u₁.isLt), Option.map_none]⟩,
    (rootForestPot_eq_of_hdr_dir hhdr hdir).trans hpot⟩
  have hsr (o k : ℕ) (hk : k ≤ w) (ha : rootSliceOff fe u ≤ o)
      (hb : o + k ≤ rootSliceOff fe u + oneSliceBits fe) :=
    hfor o k hk (h01.trans ((Nat.le_add_right _ _).trans ha)) ((hb.trans
      ((Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left (mul_add_le_of_lt hu) _))).trans
        (h23.trans (h34.trans h45)))
  have h2v : 2 * fe.valLaneBits ≤ oneSliceBits fe := Nat.le_add_right _ _
  have hsl : extractBTreeSlice (rootSliceEnv fe u) fe.nSlice mem' =
      extractBTreeSlice (rootSliceEnv fe u) fe.nSlice mem :=
    BTreeSlice.ext (hsr (rootSliceOff fe u) fe.valLaneBits (by omega) le_rfl (by omega))
      (hsr (rootSliceOff fe u + fe.valLaneBits) fe.valLaneBits (by omega)
        (Nat.le_add_right _ _) (by omega)) fun v => by
        dsimp only [extractBTreeSlice]
        split_ifs with hv
        · have hvm := mul_add_le_of_lt (s := btreeNodeBits (rootSliceEnv fe u)) hv
          dsimp only [extractBTreeNode, btreeNodeValsOff, btreeNodeKeysOff, btreeNodeOff,
            btreeNodeBits, btreeKeysBits, btreeValsBits, rootSliceEnv, oneSliceBits] at hvm hsr ⊢
          congr 1 <;> first
            | exact hsr _ _ hnm_w (by omega) (by omega)
            | exact hsr _ _ (by omega) (by omega) (by omega)
        · rfl
  rw [show readRootInsCount fe mem' u = readRootInsCount fe mem u from hins u hu, hsl,
    hmap0 (hcnt0' u hu), ← hmap0 (hcnt0 u hu)]
  exact hcore.slice_valid u hu

/-- `StaticInitPost` depends only on `ClmulTabRep` and `width ≤ w` bitstream reads inside
`[schemeBitOffOf P, seedRegionOffOf P)` and `[forestBitOffOf P, rootPoolValOff tl.fe)`. Because all
level-`1` root tables are empty, no value-pool slot is read and `V ≤ 2 ^ w` is not required. -/
theorem StaticInitPost.congr_of_bits {w : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {mem mem' : ℕ → ℕ} (hU : U ≤ 2 ^ w) (hp : StaticInitPost h w scheme mem)
    (hcl : ClmulTabRep (canonicalTreeLayout h w 0).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w mem')
    (htabs : ∀ off k, k ≤ w → schemeBitOffOf (canonicalSchedule h) ≤ off →
      off + k ≤ seedRegionOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h w 0).mm.streamBase off k w mem' =
        readBitsAt (canonicalTreeLayout h w 0).mm.streamBase off k w mem)
    (hfor : ∀ off k, k ≤ w → forestBitOffOf (canonicalSchedule h) ≤ off →
      off + k ≤ rootPoolValOff (canonicalTreeLayout h w 0).fe →
      readBitsAt (canonicalTreeLayout h w 0).mm.streamBase off k w mem' =
        readBitsAt (canonicalTreeLayout h w 0).mm.streamBase off k w mem) :
    StaticInitPost h w scheme mem' := by
  let P := canonicalSchedule h
  have ord := canonical_tabOrder P
  have hsch_desc := (desc_in_tabs P).1
  have hsc_seed := ord.sc_tab.trans ord.tab_seed
  obtain ⟨hs', ht', htr', hch'⟩ := tabs_prefix_congr_w h hU
    (fun o k hk hlo hhi => htabs o k hk hlo (hhi.trans (ord.el_desc.trans (ord.desc_sc.trans
      hsc_seed)))) ⟨hp.schemeExtracted, hp.mmTabRep, hp.mmTransRep, hp.chooseRep⟩
  have hfb_w := (canonical_descFieldBits_bounds h hU).2
  obtain ⟨hroot, hpot⟩ := emptyRootStorage_congr hU hp.rootRep hp.rootPot_zero hfor
  refine ⟨hcl, hs', ht', htr', hch',
    hp.descRep.congr (fun o hlo hhi =>
      htabs o _ hfb_w (hsch_desc.trans hlo) (hhi.trans hsc_seed)),
    fun h3 => ?_, hroot, hpot⟩
  obtain ⟨_, hent_lt, _, _, _⟩ := Ops.canonical_dfs_bit_bounds (base := 0) h hU h3
  refine (hp.dfsTabRep.congr fun o hlo hhi => htabs o _ hent_lt.le
    ((hsch_desc.trans (ord.desc_sc.trans ord.sc_tab)).trans hlo) (hhi.trans ?_)) h3
  dsimp only [canonicalTreeLayout, mkCanonicalDfsEnv, seedRegionOffOf, dfsTabBitsOf]
  rw [ite_eq_left h3]

end Contracts

/-! ## Section 2: Canonical DFS-Table Validity and `O(n)` Cost Bounds -/

section ValidityAndCosts

variable {U V n R p_min q_min p_max q_max : ℕ}

private theorem canonical_initDfsTabValid {w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) {scheme : SchOf h} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (h3 : 3 ≤ (canonicalSchedule h).depth)
    (hfr : 0 + totalSpaceWords h w ≤ s.frontier) (hcl : ClAt h w s.mem)
    (hmm : MinimapTablesRep (canonicalTreeLayout h w 0).mm (leafX (canonicalSchedule h))
      scheme s.mem) (hdesc : DescAt h w s.mem) :
    InitDfsTabValid (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
      w (forestBitOffOf (canonicalSchedule h)) (canonicalSchedule h).cap
      (canonicalTreeLayout h w 0).dfs s := by
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w 0
  have ha := canonical_initArith h hU
  have ord := canonical_tabOrder P
  have hv := canonicalMinimapBaseSubEnv_valid (w := w) (streamBase := tl.mm.streamBase) h hU le_rfl
  obtain ⟨_, hent_lt, hdesc_bd, _, htab_bd⟩ := Ops.canonical_dfs_bit_bounds (base := 0) h hU h3
  have hsc_end : tl.dfs.dfsScratchOff + tl.dfs.sub3TotalBits ≤ tl.dfs.dfsTabOff := by
    dsimp only [tl, canonicalTreeLayout, mkCanonicalDfsEnv, dfsTabOffOf, dfsScratchBitsOf]
    rw [ite_eq_left h3]
  have hdesc_sc : tl.dfs.descBaseOff + (P.depth + 1) * (24 * tl.dfs.descFieldBits) ≤
      tl.dfs.dfsScratchOff := le_rfl
  obtain ⟨_, _, hlk_ch, hch_el⟩ := tabs_prefix_order P
  have hlst_sc : tl.dfs.leafSubTabOff +
      tl.dfs.leafChooseUn * tl.dfs.leafU * tl.dfs.leafSubEntryBits ≤ tl.dfs.dfsScratchOff :=
    ((hlk_ch.trans hch_el).trans ord.el_desc).trans ord.desc_sc
  have htab_fbo : tl.dfs.dfsTabOff ≤ forestBitOffOf P := (Nat.le_add_right _ _).trans htab_bd
  have htag_lt : tl.dfs.tagBits < w := (Nat.le_add_right _ _).trans_lt hent_lt
  refine
    { hvalid3 :=
        { hready := Ops.canonical_seedEvalReady_forest h hU hfr hcl
          he_sc := rfl, he_depth := rfl, he_sub3 := rfl, he_lsb := rfl, he_cu := rfl, he_lu := rfl
          hfb_w := (canonical_descFieldBits_bounds h hU).2
          hdesc_bd := hdesc_bd
          hscratch_bd := hsc_end.trans htab_fbo
          hlst_bd := (hlst_sc.trans ord.sc_tab).trans htab_fbo
          hdesc_rep := hdesc
          hsub_tab := fun si u => by
            have hs := hmm.subTab_eq si u
            dsimp only [canonicalTreeLayout, mkCanonicalDfsEnv, mkCanonicalScalars,
              canonicalMinimapEnv, leafU, leafN] at hs ⊢
            rw [hs]
            split_ifs with hu
            · exact ⟨fun _ => hu, fun _ => by omega⟩
            · exact ⟨fun h0 => absurd h0 (Nat.lt_irrefl 0), fun hm => absurd hm hu⟩ }
      he_cb3 := rfl, he_id3 := rfl, he_ent := rfl
      hd_lt_tag := (show P.depth - 2 < P.cap + P.depth + 2 by omega).trans_le
        (Nat.le_pow_clog Nat.one_lt_two _)
      htag_lt_w := htag_lt, hent_w := hent_lt.le
      hlsb_pos := hv.toInitValid.subBits_pos, hlse_w := hmm.subEntryBits_le_w
      h2_meta_w := fun h3lt => by
        have hrel := sub3RelOff_add_level_le_total P (leafSubBitsOf P) le_rfl h3lt.le
        rw [Nat.div_self (P.numNodes_pos 3), one_mul] at hrel
        dsimp only [sub3NodeBits, P] at hrel
        rw [ite_eq_left h3lt] at hrel
        have hs3 := canonical_sub3TotalBits_add_idBits3_le h h3
        have hLw := ha.log_lt
        rw [Nat.mul_assoc]
        omega
      htab_bd := htab_bd, hdisj_cl_st := Or.inl le_rfl
      hdisj_st_tab := Or.inl hsc_end
      hdisj_st_desc := Or.inr hdesc_sc
      hdisj_tab_desc := Or.inr (hdesc_sc.trans ord.sc_tab)
      hdisj_st_lst := Or.inr hlst_sc
      hdisj_tab_lst := Or.inr (hlst_sc.trans ord.sc_tab) }

private theorem canonical_leaf_pow_le_n (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    2 ^ 8 * leafChooseUn P * (leafU P) ^ 5 ≤ n := by
  intro P
  set L := Nat.log 2 n
  set t := Nat.log 2 L
  set s := t / 10
  have ht : 300 ≤ t := h.three_hundred_le_log_log
  have hL4 : 4 ≤ L := h.four_le_log
  have hn2 : 2 ≤ n := h.two_le_n
  obtain ⟨_, hnf_s, hid_s⟩ := canonical_leaf_scale_bounds h
  change P.idBits P.depth ≤ 36 * s + 44 at hid_s
  have hnL : leafN P ≤ 2 ^ (9 * s + 10) :=
    (P.nLow_le (Nat.one_le_of_lt P.two_le_depth) le_rfl).1.trans hnf_s
  have hcu : leafChooseUn P ≤ 2 ^ (P.idBits P.depth * leafN P) :=
    ((leafU P).choose_le_pow (leafN P)).trans_eq (Nat.pow_mul 2 _ _).symm
  have h1024 : 1024 ≤ 2 ^ (9 * s + 10) :=
    (by decide : 1024 = 2 ^ 10).le.trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have hmul : P.idBits P.depth * leafN P ≤ 44 * (s + 1) * 2 ^ (9 * s + 10) :=
    Nat.mul_le_mul (by omega) hnL
  have hrem : 8 + P.idBits P.depth * 5 ≤ 16 * (s + 1) * 2 ^ (9 * s + 10) :=
    (show 8 + P.idBits P.depth * 5 ≤ 16 * (s + 1) * 1024 by omega).trans
      (Nat.mul_le_mul_left _ h1024)
  have hexp1 : 8 + P.idBits P.depth * leafN P + P.idBits P.depth * 5 ≤
      60 * (s + 1) * 2 ^ (9 * s + 10) := by
    have hsum : 44 * (s + 1) * 2 ^ (9 * s + 10) + 16 * (s + 1) * 2 ^ (9 * s + 10) =
        60 * (s + 1) * 2 ^ (9 * s + 10) := by ring
    omega
  set q := s - 17
  have hq_eq : s = q + 17 := by omega
  have hq13 : 13 ≤ q := by omega
  have hs1 : s + 1 ≤ 2 ^ q :=
    (show s + 1 ≤ q ^ 2 by nlinarith).trans (Nat.sq_le_two_pow (by omega))
  have h60 : 60 * (s + 1) ≤ 2 ^ (s - 11) :=
    ((Nat.mul_le_mul (by decide : 60 ≤ 2 ^ 6) hs1).trans_eq (Nat.pow_add 2 6 q).symm).trans
      (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have hL_ge : 2 ^ (10 * s) ≤ L :=
    (Nat.pow_le_pow_right Nat.two_pos (by omega : 10 * s ≤ t)).trans
      (Nat.pow_log_le_self 2 (by omega))
  have hexp : 8 + P.idBits P.depth * leafN P + P.idBits P.depth * 5 ≤ L :=
    (((hexp1.trans (Nat.mul_le_mul_right _ h60)).trans_eq
      (Nat.pow_add 2 (s - 11) (9 * s + 10)).symm).trans
      (Nat.pow_le_pow_right Nat.two_pos (by omega : s - 11 + (9 * s + 10) ≤ 10 * s))).trans hL_ge
  calc 2 ^ 8 * leafChooseUn P * (leafU P) ^ 5
      _ ≤ 2 ^ 8 * 2 ^ (P.idBits P.depth * leafN P) * 2 ^ (P.idBits P.depth * 5) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hcu) (Nat.pow_mul 2 _ _).symm.le
      _ = 2 ^ (8 + P.idBits P.depth * leafN P + P.idBits P.depth * 5) := by
          rw [← Nat.pow_add, ← Nat.pow_add]
      _ ≤ 2 ^ L := Nat.pow_le_pow_right Nat.two_pos hexp
      _ ≤ n := Nat.pow_log_le_self 2 (by omega)

private theorem initMinimapTablesCost_le_n (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    initMinimapTablesCost (leafU P) (leafN P) (leafChooseUn P) ≤ n := by
  intro P
  set u := leafU P
  set nL := leafN P
  set cu := leafChooseUn P
  have hnL_le : nL ≤ u := (P.nLow_le (Nat.one_le_of_lt P.two_le_depth) le_rfl).2
  have hu1 : 1 ≤ u := Nat.two_pow_pos _
  have hcu1 : 1 ≤ cu := Nat.choose_pos hnL_le
  have hu2 : u ≤ u ^ 2 := Nat.le_self_pow (by decide) u
  have hu3 : u ^ 2 ≤ u ^ 3 := Nat.pow_le_pow_right hu1 (by decide)
  have hbase_in : 8 * u + 10 * nL + ((4 * (u + nL) + 16) * nL + 12 * nL) * u ≤ 54 * u ^ 3 := by
    have h1 : (4 * (u + nL) + 16) * nL + 12 * nL ≤ 36 * u ^ 2 := by nlinarith
    have h2 : ((4 * (u + nL) + 16) * nL + 12 * nL) * u ≤ 36 * u ^ 3 :=
      (Nat.mul_le_mul_right u h1).trans_eq (by ring)
    omega
  have hrel : emitRelocCost nL ≤ 34 * u ^ 3 := by
    dsimp only [emitRelocCost]
    have h1 : (2 + 2 * nL) * nL + 10 ≤ 14 * u ^ 2 := by nlinarith
    have h2 : ((2 + 2 * nL) * nL + 10) * nL ≤ 14 * u ^ 3 :=
      (Nat.mul_le_mul h1 hnL_le).trans_eq (by ring)
    have h3 : (14 * nL + 6) * nL ≤ 20 * u ^ 2 := by nlinarith
    omega
  have htr_in : 8 * u + 24 * nL + 22 + u * ((4 * (u + nL) + 16) * nL + 16 * nL) +
      emitRelocCost nL ≤ 128 * u ^ 3 := by
    have h1 : (4 * (u + nL) + 16) * nL + 16 * nL ≤ 40 * u ^ 2 := by nlinarith
    have h2 : u * ((4 * (u + nL) + 16) * nL + 16 * nL) ≤ 40 * u ^ 3 :=
      (Nat.mul_le_mul_left u h1).trans_eq (by ring)
    omega
  have hbase : initBaseSubtablesCost u nL cu ≤ 100 * cu * u ^ 3 := by
    dsimp only [initBaseSubtablesCost, initPowKCost, initChooseCost, initElemCost]
    have hpc : 4 * (nL + 1) + 8 * ((u + 1) * (nL + 1)) ≤ 40 * u ^ 2 := by nlinarith
    have hpc' : 40 * u ^ 2 ≤ 40 * cu * u ^ 3 := by
      have := Nat.mul_le_mul_left (40 * u ^ 3) hcu1
      linarith
    have hel : 6 * u * cu ≤ 6 * cu * u ^ 3 := by nlinarith
    have hb := Nat.mul_le_mul_right cu hbase_in
    linarith
  have htr : (8 * u + 24 * nL + 22 + u * ((4 * (u + nL) + 16) * nL + 16 * nL) +
      emitRelocCost nL) * (cu * nL * u) ≤ 128 * cu * u ^ 5 :=
    (Nat.mul_le_mul htr_in (Nat.mul_le_mul_right u (Nat.mul_le_mul_left cu hnL_le))).trans_eq
      (by ring)
  have hu35 : u ^ 3 ≤ u ^ 5 := Nat.pow_le_pow_right hu1 (by decide)
  have hbase5 : 100 * cu * u ^ 3 ≤ 100 * cu * u ^ 5 := Nat.mul_le_mul_left _ hu35
  dsimp only [initMinimapTablesCost]
  refine (le_trans (show _ ≤ 2 ^ 8 * cu * u ^ 5 by
    have : 100 * cu * u ^ 5 + 128 * cu * u ^ 5 ≤ 2 ^ 8 * cu * u ^ 5 := by
      rw [show 100 * cu * u ^ 5 + 128 * cu * u ^ 5 = 228 * (cu * u ^ 5) by ring,
        Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by decide)
    omega) (canonical_leaf_pow_le_n h))

private theorem canonical_trinomial_cost_le {L U' M' kDeg n_clmul : ℕ}
    (hL1 : 1 ≤ L) (hU' : U' ≤ 2 ^ (8 * L)) (hM' : M' ≤ 8 * L) (hk : kDeg ≤ 12 * L) :
    trinomialEvalCost (effHalfLimbs n_clmul (trinomialStep U' M')) kDeg ≤ 105576 * L ^ 3 := by
  have h2_le : 2 ≤ 2 ^ (8 * L) :=
    (pow_one 2).symm.le.trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have hcl : Nat.clog 2 (max U' 2) ≤ 8 * L := Nat.clog_le_of_le_pow (max_le hU' h2_le)
  have hdeg : 2 * 3 ^ trinomialStep U' M' ≤ 24 * L :=
    (trinomialDeg_le_three_mul U' M').trans (by omega)
  have hhl : effHalfLimbs n_clmul (trinomialStep U' M') ≤ 12 * L := by
    have hle := (Nat.le_mul_of_pos_right _
      (effChunkBits_pos n_clmul (trinomialStep U' M'))).trans_eq
      (effHalfLimbs_mul_effChunkBits n_clmul (trinomialStep U' M'))
    omega
  set L₀ := effHalfLimbs n_clmul (trinomialStep U' M')
  have hL2 : L ≤ L ^ 2 := Nat.le_self_pow (by decide) L
  have hL3 : L ^ 2 ≤ L ^ 3 := Nat.pow_le_pow_right hL1 (by decide)
  have hbody : 2 + 30 * (2 * L₀) + 14 * (2 * L₀) ^ 2 ≤ 8786 * L ^ 2 := by nlinarith
  have hmul : (2 + 30 * (2 * L₀) + 14 * (2 * L₀) ^ 2) * kDeg ≤ 105432 * L ^ 3 :=
    (Nat.mul_le_mul hbody hk).trans_eq (by ring)
  dsimp only [trinomialEvalCost]
  omega

private theorem canonical_routerRoundCost_le (h : ValidRegime U V n R p_min q_min p_max q_max)
    {m : ℕ} (hm1 : 1 ≤ m) (hmd : m < (canonicalSchedule h).depth) :
    routerRoundCostBound (canonicalSchedule h) m (canonicalSchedule h).cap ≤
      105576 * (Nat.log 2 n) ^ 3 := by
  set P := canonicalSchedule h
  set L := Nat.log 2 n
  set M := max q_min 1 + p_max + 4
  have hpoly : 2560000 * M ^ 4 ≤ L := h.poly_le_log
  have hM5 : 5 ≤ M := by omega
  have hL4 : 4 ≤ L := h.four_le_log
  have hid_m : P.idBits m ≤ 8 * L := canonical_idBits_le_mul_log h hmd.le
  dsimp only [routerRoundCostBound]
  split_ifs
  · set c := FeistelPerm.childRouterChars P.epsInv
    set rep := FeistelPerm.childRouterRep P.epsInv P.alphaInv
    have hcM : c ≤ 6 * M := by
      dsimp only [c, P]
      rw [FeistelPerm.childRouterChars_eq, canonicalSchedule_epsInv, routerEpsInv_eq]
      omega
    have hrM : rep ≤ 7 * M ^ 2 := by
      have halp : max (max q_min 1 + 1) 1 ≤ M := by omega
      dsimp only [rep, P]
      rw [FeistelPerm.childRouterRep_eq, canonicalSchedule_alphaInv, routerAlphaInv_eq]
      change c * max (max q_min 1 + 1) 1 + 2 ≤ 7 * M ^ 2
      nlinarith
    have hcL : c ≤ L := (hcM.trans (Nat.mul_le_mul (by decide : 6 ≤ 2560000)
      (Nat.le_self_pow (by decide : 4 ≠ 0) M))).trans hpoly
    have hrL : rep ≤ L := (hrM.trans (Nat.mul_le_mul (by decide : 7 ≤ 2560000)
      (Nat.pow_le_pow_right (by omega : 0 < M) (by decide : 2 ≤ 4)))).trans hpoly
    exact ((Nat.mul_le_mul (show 2 * c + 2 ≤ 4 * L by omega)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hrL) hcL)).trans_eq
      (show 4 * L * (2 * L * L) = 8 * L ^ 3 by ring)).trans (by omega)
  · have hbr : P.branchBits m ≤ 8 * L :=
      (Ops.canonical_branchBits_le_log h hmd).trans (show L ≤ 8 * L by omega)
    have hnf : P.nFloor m ≤ n :=
      ((Nat.le_mul_of_pos_left _ (P.numNodes_pos m)).trans
        (P.numNodes_mul_nFloor_le_cap hmd.le)).trans_eq (canonicalSchedule_cap h)
    have hnh : max (P.nHigh m) 2 ≤ 2 ^ (L + 2) := by
      have hn_lt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
      have h2 : P.nHigh m ≤ 2 * n :=
        (P.nHigh_le_two_mul_nFloor hmd.le).trans (Nat.mul_le_mul_left 2 hnf)
      rw [show L + 2 = (L + 1) + 1 by omega, Nat.pow_succ]
      omega
    have hk : 2 * FeistelPerm.childRouterHalfInd (P.nHigh m) ≤ 12 * L := by
      rw [FeistelPerm.childRouterHalfInd_eq]
      have := Nat.clog_le_of_le_pow hnh
      omega
    refine canonical_trinomial_cost_le (by omega) ?_ hbr hk
    dsimp only [TreeSchedule.routerRightUniv]
    rw [ite_eq_right (by omega)]
    exact Nat.pow_le_pow_right Nat.two_pos (by omega)

private theorem initDfsTabCostBound_le_n (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h3 : 3 ≤ (canonicalSchedule h).depth) :
    let P := canonicalSchedule h
    initDfsTabCostBound P (leafSubBitsOf P) P.cap ≤ n := by
  intro P
  set L := Nat.log 2 n
  set M := max q_min 1 + p_max + 4
  have hL_big : 2560000 ≤ L :=
    (Nat.le_mul_of_pos_right _ (Nat.one_le_pow 4 M (by omega))).trans h.poly_le_log
  have hd_L : P.depth ≤ L := (canonical_depth_le_log h).1
  have hterm : ∀ m ∈ Finset.Ico 3 P.depth,
      routerRoundCostBound P m P.cap + idCompressorCostBound P (m + 1) P.cap ≤
        211152 * L ^ 3 := by
    intro m hm
    obtain ⟨hm3, hmd⟩ := Finset.mem_Ico.mp hm
    have hid_m : P.idBits m ≤ 8 * L := canonical_idBits_le_mul_log h hmd.le
    have hid_s : P.idBits (m + 1) ≤ 8 * L :=
      canonical_idBits_le_mul_log h (Nat.succ_le_of_lt hmd)
    have hrt : routerRoundCostBound P m P.cap ≤ 105576 * L ^ 3 :=
      canonical_routerRoundCost_le h (by omega) hmd
    have hid : idCompressorCostBound P (m + 1) P.cap ≤ 105576 * L ^ 3 := by
      refine canonical_trinomial_cost_le (by omega) ?_ hid_s (by omega)
      dsimp only [TreeSchedule.idCompRightUniv, TreeSchedule.remBits]
      rw [ite_eq_right (by omega), Nat.add_sub_cancel]
      exact Nat.pow_le_pow_right Nat.two_pos (by omega)
    omega
  have hsum : dfsStepMaxCost P P.cap ≤ 211252 * L ^ 4 := by
    have hs := Finset.sum_le_card_nsmul (Finset.Ico 3 P.depth) _ _ hterm
    rw [Nat.card_Ico, smul_eq_mul] at hs
    have hs' := (hs.trans (Nat.mul_le_mul_right _ (show P.depth - 3 ≤ L by omega))).trans_eq
      (show L * (211152 * L ^ 3) = 211152 * L ^ 4 by ring)
    have h1 : 1 ≤ L ^ 4 := Nat.one_le_pow 4 L (by omega)
    dsimp only [dfsStepMaxCost]
    omega
  have hinner : 8 + (P.depth - 2) * dfsStepMaxCost P P.cap ≤ L ^ 6 := by
    have hm := (Nat.mul_le_mul (show P.depth - 2 ≤ L by omega) hsum).trans_eq
      (show L * (211252 * L ^ 4) = 211252 * L ^ 5 by ring)
    have h1 : 1 ≤ L ^ 5 := Nat.one_le_pow 5 L (by omega)
    exact (show 8 + (P.depth - 2) * dfsStepMaxCost P P.cap ≤ 211260 * L ^ 5 by omega).trans
      ((Nat.mul_le_mul_right _ (show 211260 ≤ L by omega)).trans_eq (by ring))
  set q := L / 12
  have hL_q : L ≤ 2 ^ q :=
    (show L ≤ q ^ 2 by nlinarith [show 13 ≤ q by omega, show L ≤ 13 * q by omega]).trans
      (Nat.sq_le_two_pow (by omega))
  have hL6 : L ^ 6 ≤ 2 ^ (L / 2) :=
    ((Nat.pow_le_pow_left hL_q 6).trans_eq (Nat.pow_mul 2 q 6).symm).trans
      (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have hs3 := canonical_sub3TotalBits_add_idBits3_le h h3
  dsimp only [initDfsTabCostBound]
  exact (((Nat.mul_le_mul (Nat.pow_le_pow_right Nat.two_pos hs3) (hinner.trans hL6)).trans_eq
    (Nat.pow_add 2 (L / 4) (L / 2)).symm).trans
    (Nat.pow_le_pow_right Nat.two_pos (by omega : L / 4 + L / 2 ≤ L))).trans
    (Nat.pow_log_le_self 2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two h.two_le_n)))

end ValidityAndCosts

/-! ## Section 3: Local `coreSig` Helpers -/

section CoreHelpers

private theorem nrw_const {r : ℕ} (d : Fin r) (v : ℕ) :
    ¬(AddressSpace.Code.op (σ := coreSig) (B := .exact) (.const d v)).ReadsWidth :=
  mt (readsWidth_op _).mp id

private theorem nrw_bin {r : ℕ} {f : BinOp} {d i j : Fin r} :
    ¬(AddressSpace.Code.op (σ := coreSig) (.exactBin f d i j)).ReadsWidth :=
  mt (readsWidth_op _).mp fun h => StandardOp.noConfusion h

private theorem core_set_self {r : ℕ} (x : AddressSpace.Data CorePort r) (i : Fin r) (v : ℕ) :
    (x.set i v).regs i = v := by
  rw [AddressSpace.Data.set_regs, Function.update_self]

private theorem fits_of_lt_four {w v : ℕ} (hw2 : 2 ≤ w) (hv : v < 4) : Fits w v :=
  (show v < 2 ^ 2 by omega).trans_le (Nat.pow_le_pow_right Nat.two_pos hw2)

private def emitConsts {r : ℕ} : (m : ℕ) → (Fin m → ℕ) → (Fin m → Fin r) →
    AddressSpace.Code coreSig .exact r
  | 0, _, _ => .skip
  | m + 1, vals, dst =>
    .seq (.op (.const (dst 0) (vals 0))) (emitConsts m (vals ∘ Fin.succ) (dst ∘ Fin.succ))

private theorem emitConsts_not_readsWidth {r : ℕ} :
    ∀ (m : ℕ) (vals : Fin m → ℕ) (dst : Fin m → Fin r), ¬(emitConsts m vals dst).ReadsWidth
  | 0, _, _ => readsWidth_skip
  | m + 1, vals, dst =>
    nrw_seq (nrw_const _ _) (emitConsts_not_readsWidth m (vals ∘ Fin.succ) (dst ∘ Fin.succ))

private theorem emitConsts_exec {r w : ℕ} :
    ∀ (m : ℕ) (vals : Fin m → ℕ) (dst : Fin m → Fin r) (x : AddressSpace.Data CorePort r),
      Function.Injective dst → (∀ i, Fits w (vals i)) →
      ∃ y : AddressSpace.Data CorePort r,
        CodeExecPeak w (emitConsts m vals dst) x
          (fun z pk => z = y ∧ ∀ t, pk t = (x.addressSpaces t).frontier) m ∧
        y.addressSpaces = x.addressSpaces ∧ (∀ i, y.regs (dst i) = vals i) ∧
        (∀ j, (∀ i, dst i ≠ j) → y.regs j = x.regs j)
  | 0, _, _, x, _, _ => ⟨x, .skip ⟨rfl, fun _ => rfl⟩, rfl, fun i => i.elim0, fun _ _ => rfl⟩
  | m + 1, vals, dst, x, hdst, hfit => by
    obtain ⟨y, hy, hys, hyout, hyfr⟩ := emitConsts_exec m (vals ∘ Fin.succ) (dst ∘ Fin.succ)
      (x.set (dst 0) (vals 0)) (hdst.comp (Fin.succ_injective m)) (fun i => hfit i.succ)
    refine ⟨y, ((CodeExecPeak.const (σ := coreSig) (B := .exact) (x := x) (d := dst 0)
      (hfit 0)).seq_eq_same (fun _ => le_rfl) hy).mono_bound (Nat.add_comm 1 m).le,
      hys, Fin.cases ?_ hyout, fun j hj =>
        (hyfr j fun i => hj i.succ).trans (Function.update_of_ne (hj 0).symm _ _)⟩
    exact (hyfr (dst 0) fun i he => Fin.succ_ne_zero i (hdst he)).trans
      (core_set_self x (dst 0) (vals 0))

private theorem clmul_congr_of_ge_sb {U V n R p_min q_min p_max q_max w : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {mem mem' : ℕ → ℕ} (hw2 : 2 ≤ w)
    (hcl : ClAt h w mem)
    (hout : ∀ a, a < (canonicalTreeLayout h w 0).mm.streamBase → mem' a = mem a) :
    ClAt h w mem' :=
  hcl.congr (by omega) fun a _ ha2 => hout a ha2

end CoreHelpers

/-! ## Section 4: Static-Table Initialization Pipeline -/

section InitPipeline

private abbrev CoreReady {U V n R p_min q_min p_max q_max r : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (x : AddressSpace.Data CorePort r) : Prop :=
  U ≤ 2 ^ w ∧ V ≤ 2 ^ w ∧ x.Bounded w ∧ CfgRep h w (x.addressSpaces .cfg) ∧
    (x.addressSpaces .core).width = w ∧ coreWords h w ≤ (x.addressSpaces .core).frontier

private theorem coreStep_ready {U V n R p_min q_min p_max q_max r m w T : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {tmp : Fin m → Fin r}
    {c : AddressSpace.Code coreSig .exact r} {x y : AddressSpace.Data CorePort r}
    (hs : CoreStep w (coreWords h w) tmp c x y T) (hr : CoreReady h w x) : CoreReady h w y :=
  let ⟨hU, hV, _, hcfg, hw, hfr⟩ := hr
  ⟨hU, hV, hs.bounded, Eq.mpr (congrArg (CfgRep h w) hs.cfg_eq) hcfg,
    hs.width_eq.trans hw, hfr.trans_eq hs.fr_eq.symm⟩

private abbrev StagePred : Type :=
  ∀ {U V n R p_min q_min p_max q_max : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max),
    ℕ → SchOf h → (ℕ → ℕ) → Prop

private def HasDetStage (Pre Post : StagePred) : Prop :=
  ∃ (nS cS : ℕ)
    (emit : ∀ {r : ℕ}, TreeSchedule → (Fin nS → Fin r) → AddressSpace.Code coreSig .exact r),
    ∀ {r : ℕ} (P : TreeSchedule) (tmp : Fin nS → Fin r), Function.Injective tmp →
      ¬(emit P tmp).ReadsWidth ∧
      ∀ {U V n R p_min q_min p_max q_max w : ℕ}
        (h : ValidRegime U V n R p_min q_min p_max q_max), P = canonicalSchedule h →
        ∀ {scheme : SchOf h} (x : AddressSpace.Data CorePort r), CoreReady h w x →
          Pre h w scheme (x.addressSpaces .core).mem →
          ∃ z, CoreStep w (coreWords h w) tmp (emit P tmp) x z (cS * n) ∧
            Post h w scheme (z.addressSpaces .core).mem

private theorem HasDetStage.comp {A B C : StagePred}
    (h₁ : HasDetStage A B) (h₂ : HasDetStage B C) : HasDetStage A C := by
  obtain ⟨n₁, c₁, e₁, s₁⟩ := h₁
  obtain ⟨n₂, c₂, e₂, s₂⟩ := h₂
  refine ⟨max n₁ n₂, c₁ + c₂, fun P tmp =>
    .seq (e₁ P (tmp ∘ Fin.castLE (le_max_left _ _))) (e₂ P (tmp ∘ Fin.castLE (le_max_right _ _))),
    fun P tmp htmp => ?_⟩
  obtain ⟨nw₁, r₁⟩ := s₁ P _ (htmp.comp (Fin.castLE_injective (le_max_left _ _)))
  obtain ⟨nw₂, r₂⟩ := s₂ P _ (htmp.comp (Fin.castLE_injective (le_max_right _ _)))
  refine ⟨nrw_seq nw₁ nw₂, fun {_ _ _ _ _ _ _ _ _} h hP {_} x hr ha => ?_⟩
  obtain ⟨y, hy, hb⟩ := r₁ h hP x hr ha
  obtain ⟨z, hz, hc⟩ := r₂ h hP y (coreStep_ready hy hr) hb
  have hy' : CoreStep _ _ tmp _ x y _ :=
    { hy with regs_eq := fun i hi => hy.regs_eq i fun j => hi (Fin.castLE (le_max_left _ _) j) }
  have hz' : CoreStep _ _ tmp _ y z _ :=
    { hz with regs_eq := fun i hi => hz.regs_eq i fun j => hi (Fin.castLE (le_max_right _ _) j) }
  exact ⟨z, (hy'.seq hz').mono_bound (Nat.add_mul c₁ c₂ _).symm.le, hc⟩

private abbrev SchemeSlices {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (scheme : SchOf h) (mem : ℕ → ℕ) : Prop :=
  let P := canonicalSchedule h
  ∀ i : Fin (leafU P), IsPermSlice (canonicalTreeLayout h w 0).mm.streamBase
    (schemeBitOffOf P + i.val * ((leafU P + leafN P) * schemeElemBitsOf P))
    (schemeElemBitsOf P) w (leafU P + leafN P) (scheme i) mem

private def schemeSlots (i : Fin 7) : ℕ := match i.val with
  | 0 => 36 | 1 => 2 | 2 => 3 | 3 => 42 | 4 => 24 | 5 => 68 | _ => 67

private def schemeSrcIdx : Fin 6 → Fin 7
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 5 | ⟨4, _⟩ => 6 | ⟨5, _⟩ => 3

private theorem scheme_cost_le_n {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    leafU P + leafN P ≤ 2 ^ schemeElemBitsOf P ∧
      leafU P * ((leafU P + leafN P) * 13 + 4) ≤ n := by
  intro P
  have hnL : leafN P ≤ leafU P := (P.nLow_le (Nat.one_le_of_lt P.two_le_depth) le_rfl).2
  have hu1 : 1 ≤ leafU P := Nat.two_pow_pos _
  have hpow : leafU P + leafN P ≤ 2 ^ schemeElemBitsOf P := by
    dsimp only [schemeElemBitsOf, leafU] at hnL ⊢
    rw [Nat.pow_succ]
    omega
  have h30 : leafU P * ((leafU P + leafN P) * 13 + 4) ≤ 30 * (leafU P) ^ 2 := by nlinarith
  have hcu : 30 ≤ 2 ^ 8 * leafChooseUn P :=
    (by decide : 30 ≤ 2 ^ 8).trans (Nat.le_mul_of_pos_right _ (Nat.choose_pos hnL))
  exact ⟨hpow, (h30.trans (Nat.mul_le_mul hcu
    (Nat.pow_le_pow_right hu1 (by decide : 2 ≤ 5)))).trans (canonical_leaf_pow_le_n h)⟩

private theorem schemePrologue_exec {U V n R p_min q_min p_max q_max r m w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    {tmp : Fin m → Fin r} (htmp : Function.Injective tmp) (hm : 7 ≤ m)
    {x : AddressSpace.Data CorePort r} (hx : x.Bounded w)
    (hcfg : CfgRep h w (x.addressSpaces .cfg)) :
    let P := canonicalSchedule h
    let senv : FySchemeEnv :=
      ⟨w, (canonicalTreeLayout h w 0).mm.streamBase, leafU P + leafN P, schemeElemBitsOf P⟩
    ∃ x₁, CoreStep w (coreWords h w) tmp
        (.seq (emitCfgWords 7 schemeSlots (fun i => tmp ⟨i.val, by omega⟩))
          (.op (.exactBin .add (tmp ⟨4, by omega⟩) (tmp ⟨3, by omega⟩) (tmp ⟨4, by omega⟩))))
        x x₁ 15 ∧
      x₁.regs (tmp ⟨0, by omega⟩) = coreWords h w ∧
      schemeElemBitsOf P ≤ w ∧ mmTabBitOffOf P ≤ forestBitOffOf P ∧
      x₁.regs ∘ (fun i => tmp ⟨(schemeSrcIdx i).val, by omega⟩) =
        WordEncoding.encode ((senv, schemeBitOffOf P), leafU P) := by
  intro P senv
  have hv := canonicalMinimapBaseSubEnv_valid (w := w)
    (streamBase := (canonicalTreeLayout h w 0).mm.streamBase) h hU le_rfl
  obtain ⟨_, hmm_lk, hlk_ch, hch_el⟩ := tabs_prefix_order P
  have ord := canonical_tabOrder P
  have hmm_fbo : mmTabBitOffOf P ≤ forestBitOffOf P :=
    (((hmm_lk.trans hlk_ch).trans (hch_el.trans ord.el_desc)).trans ord.desc_sc).trans
      (Ops.canonical_descBase_le h)
  obtain ⟨y, hy, _, hyout⟩ := loadCfg_step (L := coreWords h w) h hU hV schemeSlots (by decide)
    htmp hm hx hcfg
  let r4 : Fin r := tmp ⟨4, by omega⟩
  have hpre := hy.setOp ⟨4, by omega⟩ (CodeExecPeak.exactBin (f := .add) (i := tmp ⟨3, by omega⟩)
    (j := r4) (v := leafU P + leafN P)
    (congrArg some (congrArg₂ (· + ·) (hyout 3) (hyout 4))) hv.toInitValid.uLeaf_add_nLeaf_lt_pow)
  have ht (i : Fin 7) (hne : i.val ≠ 4) :
      (y.set r4 (leafU P + leafN P)).regs (tmp ⟨i.val, by omega⟩) =
        canonicalCfgWord h w (schemeSlots i) :=
    (Function.update_of_ne (htmp.ne (Fin.ne_of_val_ne hne)) _ _).trans (hyout i)
  let d : (FySchemeEnv × ℕ) × ℕ := ((senv, schemeBitOffOf P), leafU P)
  have hca (j : Fin 4) : WordEncoding.encode d (Fin.castAdd 2 j) = encFySchemeEnv senv j :=
    (appendWords_castAdd (WordEncoding.encode (α := FySchemeEnv × ℕ)) wordWords d
      (Fin.castAdd 1 j)).trans (appendWords_castAdd encFySchemeEnv wordWords d.1 j)
  refine ⟨y.set r4 (leafU P + leafN P), hpre, ht 0 (by decide), hv.idBits_succ_le_w, hmm_fbo,
    funext fun
    | ⟨0, _⟩ => (ht 1 (by decide)).trans ((encFySchemeEnv_coord_0 senv).symm.trans (hca 0).symm)
    | ⟨1, _⟩ => (ht 2 (by decide)).trans ((encFySchemeEnv_coord_1 senv).symm.trans (hca 1).symm)
    | ⟨2, _⟩ => (Function.update_self r4 _ y.regs).trans
        ((encFySchemeEnv_coord_2 senv).symm.trans (hca 2).symm)
    | ⟨3, _⟩ => (ht 5 (by decide)).trans ((encFySchemeEnv_coord_3 senv).symm.trans (hca 3).symm)
    | ⟨4, _⟩ => (ht 6 (by decide)).trans
        ((appendWords_natAdd encFySchemeEnv wordWords (senv, schemeBitOffOf P)
            (0 : Fin 1)).symm.trans
          (appendWords_castAdd (WordEncoding.encode (α := FySchemeEnv × ℕ)) wordWords d
            (Fin.natAdd 4 (0 : Fin 1))).symm)
    | ⟨5, _⟩ => (ht 3 (by decide)).trans
        (appendWords_natAdd (WordEncoding.encode (α := FySchemeEnv × ℕ)) wordWords d
          (0 : Fin 1)).symm⟩

private theorem exists_sampleScheme_core :
    ∃ (nS cS : ℕ) (emit : ∀ {r : ℕ}, (Fin nS → Fin r) → AddressSpace.Code coreSig .exact r),
      ∀ {r : ℕ} (tmp : Fin nS → Fin r), Function.Injective tmp →
        ¬(emit tmp).ReadsWidth ∧
        ∀ {U V n R p_min q_min p_max q_max w : ℕ}
          (h : ValidRegime U V n R p_min q_min p_max q_max)
          (x : AddressSpace.Data CorePort r), CoreReady h w x →
          let P := canonicalSchedule h
          let sb := (canonicalTreeLayout h w 0).mm.streamBase
          ∃ μ : PMF (AddressSpace.Data CorePort r),
            CodeExecDist w (emit tmp) x (fun t => (x.addressSpaces t).frontier)
              ((cS * n : ℕ) : ℝ≥0∞) μ ∧
            μ.map (fun z => extractScheme sb (schemeBitOffOf P) (schemeElemBitsOf P) w
              (leafU P) (leafN P) (z.addressSpaces .core).mem) =
              DynamicMatching.schemePMF (leafU P) (leafN P) ∧
            ∀ z ∈ μ.support, CoreReady h w z ∧ z.addressSpaces .cfg = x.addressSpaces .cfg ∧
              (z.addressSpaces .core).frontier = (x.addressSpaces .core).frontier ∧
              (∀ i, (∀ j, tmp j ≠ i) → z.regs i = x.regs i) ∧
              (∀ a, coreWords h w ≤ a →
                (z.addressSpaces .core).mem a = (x.addressSpaces .core).mem a) ∧
              SchemeSlices h w (extractScheme sb (schemeBitOffOf P) (schemeElemBitsOf P) w
                (leafU P) (leafN P) (z.addressSpaces .core).mem) (z.addressSpaces .core).mem := by
  obtain ⟨n₀, C, emit₀, hS⟩ := realizesRandBounded_sampleSchemeLoopGen
  refine ⟨7 + (1 + n₀ + 1), 15 + 2 * C, fun tmp =>
    .seq (.seq (emitCfgWords 7 schemeSlots (fun i => tmp ⟨i.val, by omega⟩))
        (.op (.exactBin .add (tmp ⟨4, by omega⟩) (tmp ⟨3, by omega⟩) (tmp ⟨4, by omega⟩))))
      (AddressSpace.Code.ofCode .core rfl (emit₀ (tmp ⟨0, by omega⟩)
        (fun i => tmp ⟨(schemeSrcIdx i).val, by omega⟩) (fun j => tmp (Fin.natAdd 7 j)))),
    fun tmp htmp => ?_⟩
  obtain ⟨hnw, hrun⟩ := hS (tmp ⟨0, by omega⟩) (fun i => tmp ⟨(schemeSrcIdx i).val, by omega⟩)
    (fun j => tmp (Fin.natAdd 7 j)) (slice_inj (off := 7) (k := 1 + n₀ + 1) htmp le_rfl)
    (fun i _ => htmp.ne (Fin.ne_of_val_ne
      (Nat.ne_of_lt ((schemeSrcIdx i).isLt.trans_le (Nat.le_add_right 7 _)))))
    (fun j => htmp.ne (Fin.ne_of_val_ne (show 7 + j.val ≠ 0 by omega)))
    (fun i => htmp.ne (Fin.ne_of_val_ne ((by decide : ∀ k, (schemeSrcIdx k).val ≠ 0) i)))
  refine ⟨nrw_seq (nrw_seq (emitCfgWords_not_readsWidth _ _ _) nrw_bin)
      (mt (readsWidth_ofCode ..).mp hnw),
    fun {_ _ n _ _ _ _ _ w} h x ⟨hU, hV, hx, hcfg, hw, hfr⟩ => ?_⟩
  let P := canonicalSchedule h
  let sb := (canonicalTreeLayout h w 0).mm.streamBase
  have ha := canonical_initArith h hU
  obtain ⟨hpow, hcost⟩ := scheme_cost_le_n h
  obtain ⟨x₁, hpre, hfr0, hebw, hmm_fbo, hin⟩ :=
    schemePrologue_exec h hU hV htmp (by omega) hx hcfg
  let senv : FySchemeEnv := ⟨w, sb, leafU P + leafN P, schemeElemBitsOf P⟩
  have hx₁f := hpre.bounded.toWordRAMData (hpre.width_eq.trans hw).le
  have hfr_s := ha.fr_fbo.trans_eq hfr0.symm
  obtain ⟨hdv, hsup⟩ := sampleSchemeLoop_support (senv := senv) (off₀ := schemeBitOffOf P)
    (fuel := leafU P) rfl (Nat.succ_pos _) hebw (wellFormed_memoryState hx₁f) hmm_fbo hfr_s
  obtain ⟨hlaw, _, hrb⟩ := hrun w ((senv, schemeBitOffOf P), leafU P) (x₁.toWordRAMData .core)
    hx₁f hin ⟨forestBitOffOf P, rfl, Nat.succ_pos _, hebw, hmm_fbo, ha.fit_fbo, hfr_s⟩ hdv
  obtain ⟨ν, hex, hν_sup, hν_map⟩ := execCodeDistBounded_of_execRandLaw hx₁f hlaw hrb
  have hpm := (pathMax_le_iff (w := w) (K := coreWords h w) (g := fun _ s' => s'.frontier)).mpr
    fun b s' hs' => match hsup b s' hs' with | ⟨_, hfe, _⟩ => (hfe.trans hfr0).le
  obtain ⟨hcd, hfrm⟩ := liftRandCore hw (hpm.trans hfr) hpre hpm hex fun y' hy' i hi =>
    (hν_sup y' hy').1 i (hi ⟨0, by omega⟩).symm fun j => hi (Fin.natAdd 7 j)
  have hcost' : leafU P * (senv.permLen * 13 + 4) ≤ n := hcost
  refine ⟨ν.map (x₁.embedWordRAM .core), hcd.mono (Nat.cast_le.mpr (show 15 +
      C * (leafU P * (senv.permLen * 13 + 4) + 1) ≤ (15 + 2 * C) * n by nlinarith [h.two_le_n])),
    ?_, fun z hz => ?_⟩
  · let ex (mm : ℕ → ℕ) := extractScheme sb (schemeBitOffOf P) (schemeElemBitsOf P) w
      (leafU P) (leafN P) mm
    have h1 := (PMF.map_comp (x₁.embedWordRAM .core) ν
        (fun z => ex (z.addressSpaces .core).mem)).trans (congrArg (fun f => ν.map f)
      (funext fun y' => congrArg (fun b : AddressSpace => ex b.mem)
        (embedWordRAM_addressSpaces_self CorePort.core x₁ y')))
    have h2 := congrArg (PMF.map fun p : (Fin 1 → ℕ) × Memory.State => ex p.2.mem) hν_map
    rw [PMF.map_comp, PMF.map_comp] at h2
    exact (h1.trans h2).trans (sampleScheme_eq_schemePMF (w := w) (U' := leafU P) (n' := leafN P)
      (off₀ := schemeBitOffOf P) (senv := senv) rfl
      (Nat.lt_of_lt_of_le Nat.zero_lt_two ha.two_le_w) rfl hpow)
  · obtain ⟨hbd, hce, hwe, hfe, hre, hte⟩ := hfrm z hz
    obtain ⟨y', hy', rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    obtain ⟨⟨b, s'⟩, hs', heq⟩ := (PMF.mem_support_map_iff ..).mp (Eq.mp (congrArg (fun p =>
      (fun i : Fin 1 => y'.regs (tmp ⟨7 + i.val, by omega⟩), memoryState (tmp ⟨0, by omega⟩) y') ∈
        PMF.support p) hν_map) ((PMF.mem_support_map_iff ..).mpr ⟨y', hy', rfl⟩))
    obtain ⟨_, _, _, _, _, hsl⟩ := hsup b s' hs'
    have hsm : s'.mem = y'.mem := congrArg (fun p : (Fin 1 → ℕ) × Memory.State => p.2.mem) heq
    refine ⟨⟨hU, hV, hbd, Eq.mpr (congrArg (CfgRep h w) hce) hcfg, hwe, hfr.trans_eq hfe.symm⟩,
      hce, hfe, hre, hte, ?_⟩
    rw [congrArg AddressSpace.mem (embedWordRAM_addressSpaces_self .core x₁ y'), ← hsm]
    exact hsl hpow

private def clmulSlots : Fin 4 → ℕ
  | ⟨0, _⟩ => 36 | ⟨1, _⟩ => 38 | ⟨2, _⟩ => 37 | ⟨3, _⟩ => 2

private def clmulSrcIdx : Fin 5 → Fin 6
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 5 | ⟨3, _⟩ => 4 | ⟨4, _⟩ => 3

private theorem clmulPrologue_exec {U V n R p_min q_min p_max q_max r m w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    {tmp : Fin m → Fin r} (htmp : Function.Injective tmp) (hm : 6 ≤ m)
    {x : AddressSpace.Data CorePort r} (hx : x.Bounded w)
    (hcfg : CfgRep h w (x.addressSpaces .cfg)) :
    let bT := clmulChunkBits (canonicalSchedule h).cap
    let cb := (canonicalTreeLayout h w 0).dfs.sc.clmulBase
    ∃ x₁, CoreStep w (coreWords h w) tmp
        (.seq (.seq (.seq (emitCfgWords 4 clmulSlots (fun i => tmp ⟨i.val, by omega⟩))
            (.op (.exactBin .add (tmp ⟨4, by omega⟩) (tmp ⟨1, by omega⟩) (tmp ⟨1, by omega⟩))))
          (.op (.const (tmp ⟨5, by omega⟩) 1)))
        (.op (.exactBin .shiftLeft (tmp ⟨5, by omega⟩) (tmp ⟨5, by omega⟩) (tmp ⟨4, by omega⟩))))
        x x₁ 11 ∧
      (x₁.addressSpaces .core).mem = (x.addressSpaces .core).mem ∧
      x₁.regs (tmp ⟨0, by omega⟩) = coreWords h w ∧
      x₁.regs ∘ (fun i => tmp ⟨(clmulSrcIdx i).val, by omega⟩) =
        appendWords (WordEncoding.encode (α := ℕ)) tableLayoutWords (bT, clmulLayout cb bT w) := by
  intro bT cb
  have ha := canonical_initArith h hU
  have h2b := Ops.canonical_two_mul_clmulChunkBits_lt_w h hU
  obtain ⟨y, hy, hys, hyout⟩ := loadCfg_step (L := coreWords h w) h hU hV clmulSlots (by decide)
    htmp (by omega) hx hcfg
  let r4 : Fin r := tmp ⟨4, by omega⟩
  let r5 : Fin r := tmp ⟨5, by omega⟩
  have h45 : r4 ≠ r5 := htmp.ne (Fin.ne_of_val_ne (by decide : 4 ≠ 5))
  have h1 := hy.setOp ⟨4, by omega⟩ (CodeExecPeak.exactBin (f := .add) (i := tmp ⟨1, by omega⟩)
    (j := tmp ⟨1, by omega⟩) (v := 2 * bT)
    (congrArg some ((congrArg₂ (· + ·) (hyout 1) (hyout 1)).trans (two_mul bT).symm))
    (h2b.trans Nat.lt_two_pow_self))
  have h2 := h1.setOp ⟨5, by omega⟩ (CodeExecPeak.const
    (fits_of_lt_four (v := 1) ha.two_le_w (by decide)))
  have h3 := h2.setOp ⟨5, by omega⟩ (CodeExecPeak.exactBin (f := .shiftLeft) (i := r5) (j := r4)
    (v := 2 ^ (2 * bT))
    (congrArg some ((congrArg₂ (· <<< ·) (Function.update_self r5 1 _)
      ((Function.update_of_ne h45 _ _).trans (Function.update_self r4 _ _))).trans
        (Nat.one_shiftLeft _)))
    (Nat.pow_lt_pow_right Nat.one_lt_two h2b))
  let x₁ := ((y.set r4 (2 * bT)).set r5 1).set r5 (2 ^ (2 * bT))
  have ht (i : Fin 4) : x₁.regs (tmp ⟨i.val, by omega⟩) = canonicalCfgWord h w (clmulSlots i) :=
    have hi5 : tmp ⟨i.val, by omega⟩ ≠ r5 :=
      htmp.ne (Fin.ne_of_val_ne (Nat.lt_succ_of_lt i.isLt).ne)
    (Function.update_of_ne hi5 _ _).trans ((Function.update_of_ne hi5 _ _).trans
      ((Function.update_of_ne (htmp.ne (Fin.ne_of_val_ne i.isLt.ne)) _ _).trans (hyout i)))
  let tlC := clmulLayout cb bT w
  have hna (j : Fin 4) : appendWords (WordEncoding.encode (α := ℕ)) tableLayoutWords (bT, tlC)
      (Fin.natAdd 1 j) = tableLayoutWords tlC j :=
    appendWords_natAdd (WordEncoding.encode (α := ℕ)) tableLayoutWords (bT, tlC) j
  refine ⟨x₁, h3, congrArg AddressSpace.mem (congrFun hys .core), ht 0, funext fun
    | ⟨0, _⟩ => (ht 1).trans
        (appendWords_castAdd (WordEncoding.encode (α := ℕ)) tableLayoutWords (bT, tlC)
          (0 : Fin 1)).symm
    | ⟨1, _⟩ => ((ht 2).trans (Nat.zero_add _).symm).trans
        ((tableLayoutWords_coord_0 tlC).symm.trans (hna 0).symm)
    | ⟨2, _⟩ => (Function.update_self r5 _ _).trans
        ((tableLayoutWords_coord_1 tlC).symm.trans (hna 1).symm)
    | ⟨3, _⟩ => ((Function.update_of_ne h45 _ _).trans ((Function.update_of_ne h45 _ _).trans
        (Function.update_self r4 _ _))).trans
        ((tableLayoutWords_coord_2 tlC).symm.trans (hna 2).symm)
    | ⟨4, _⟩ => (ht 3).trans ((tableLayoutWords_coord_3 tlC).symm.trans (hna 3).symm)⟩

private def ClmulInitPre : ℕ → ℕ × TableLayout → Memory.State → Prop :=
  fun w (bTri, L) s => L.wordWidth = w ∧
    TableLayout.Ok StorageBackend.bitPacked.toStorageOps L s.frontier ∧
    L.numEntries = 2 ^ (2 * bTri) ∧ L.entryBits = 2 * bTri

private theorem exists_clmul_core :
    HasDetStage (fun h w sc m => SchemeSlices h w sc m)
      (fun h w sc m => ClAt h w m ∧ SchemeSlices h w sc m) := by
  obtain ⟨n₀, C, emit₀, hC⟩ := realizes_initClmulTabGen
  let clEnc := appendWords (WordEncoding.encode (α := ℕ)) tableLayoutWords
  have hC' : Realizes.SpecBounded (k := 5) (l := 0) .exact initClmulTabGenProg
      clEnc (WordEncoding.encode (α := Unit)) ClmulInitPre (fun _ _ => 0) n₀ C emit₀ := hC
  have hpos : ∀ i, 0 < (clmulSrcIdx i).val := by decide
  refine ⟨6 + (0 + n₀ + 1), 11 + 7 * C, fun _ tmp =>
    .seq (.seq (.seq (.seq (emitCfgWords 4 clmulSlots (fun i => tmp ⟨i.val, by omega⟩))
          (.op (.exactBin .add (tmp ⟨4, by omega⟩) (tmp ⟨1, by omega⟩) (tmp ⟨1, by omega⟩))))
        (.op (.const (tmp ⟨5, by omega⟩) 1)))
      (.op (.exactBin .shiftLeft (tmp ⟨5, by omega⟩) (tmp ⟨5, by omega⟩) (tmp ⟨4, by omega⟩))))
      (AddressSpace.Code.ofCode .core rfl (emit₀ (tmp ⟨0, by omega⟩)
        (fun i => tmp ⟨(clmulSrcIdx i).val, by omega⟩) (fun j => tmp (Fin.natAdd 6 j)))),
    fun _ tmp htmp => ?_⟩
  have hnw := spec_nrw_idx (k := 5) (l := 0) (nS := n₀) (C := C) (p := initClmulTabGenProg)
    (input := clEnc) (output := WordEncoding.encode (α := Unit)) (safe := ClmulInitPre)
    (emit := emit₀) hC' htmp le_rfl (by decide : 0 < 6) clmulSrcIdx hpos
  refine ⟨nrw_seq (nrw_seq (nrw_seq (nrw_seq (emitCfgWords_not_readsWidth _ _ _)
      nrw_bin) (nrw_const _ _)) nrw_bin) hnw,
    fun {_ _ n _ _ _ _ _ w} h _ {_} x ⟨hU, hV, hx, hcfg, hw, hfr⟩ hsch => ?_⟩
  let bT := clmulChunkBits (canonicalSchedule h).cap
  let cb := (canonicalTreeLayout h w 0).dfs.sc.clmulBase
  have ha := canonical_initArith h hU
  obtain ⟨x₁, hpre, hxm, hfr0, hin⟩ := clmulPrologue_exec h hU hV htmp (by omega) hx hcfg
  have hfr_cl : cb + packedWords (2 ^ (2 * bT)) (2 * bT) w ≤
      (memoryState (tmp ⟨0, by omega⟩) (x₁.toWordRAMData CorePort.core)).frontier :=
    ((Nat.le_add_right _ _).trans ha.fr_fbo).trans_eq hfr0.symm
  have hft := initClmulTabGenProg_framedTriple (w := w) (clmulBase := cb) (b_tri := bT)
    (wellFormed_memoryState (hpre.bounded.toWordRAMData (hpre.width_eq.trans hw).le)) hfr_cl
  obtain ⟨_, z, hst, ⟨_, _, hcl⟩, hout, _, _⟩ := runDetIdx (k := 5) (l := 0) (nS := n₀) (C := C)
    (p := initClmulTabGenProg) (input := clEnc) (output := WordEncoding.encode (α := Unit))
    (safe := ClmulInitPre) (emit := emit₀) (d := (bT, clmulLayout cb bT w))
    hC' htmp le_rfl (by decide)
    clmulSrcIdx hpos hpre.bounded (hpre.width_eq.trans hw) (hfr.trans_eq hpre.fr_eq.symm)
    hfr0 hin ⟨rfl, (StorageBackend.bitPacked_ok (clmulLayout cb bT w) _).mpr
      ⟨Nat.lt_of_lt_of_le Nat.zero_lt_two ha.two_le_w,
        (Ops.canonical_two_mul_clmulChunkBits_lt_w h hU).le, hfr_cl⟩, rfl, rfl⟩
    hft (fun _ _ ⟨hfe, _⟩ => hfe)
  have hcb : bT ≤ Nat.log 2 n / 3 := canonical_clmul_le_log h
  have hn2 := h.two_le_n
  have hne_n : 2 ^ (2 * bT) ≤ n :=
    (Nat.pow_le_pow_right Nat.two_pos (by omega : 2 * bT ≤ Nat.log 2 n)).trans
      (Nat.pow_log_le_self 2 (by omega))
  exact ⟨z, (hpre.seq hst).mono_bound (by nlinarith), hcl, fun i k =>
    Eq.trans (readBitsAt_congr_ge fun a ha' =>
      (hout a fun ⟨_, hlt⟩ => Nat.not_lt_of_ge ha' hlt).trans (congrFun hxm a)) (hsch i k)⟩

private def mmSlots (i : Fin 22) : ℕ := match i.val with
  | 0 => 36 | 1 => 2 | 2 => 3 | 3 => 42 | 4 => 24 | 5 => 43 | 6 => 44 | 7 => 45
  | 8 => 46 | 9 => 47 | 10 => 48 | 11 => 49 | 12 => 50 | 13 => 51 | 14 => 52 | 15 => 63
  | 16 => 92 | 17 => 68 | 18 => 93 | 19 => 67 | 20 => 69 | _ => 70

private theorem mm_enc_eq {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (f : Fin 21 → ℕ)
    (ht : ∀ i : Fin 21, i.val ≠ 16 → f i = canonicalCfgWord h w (mmSlots ⟨1 + i.val, by omega⟩))
    (h16 : f ⟨16, by decide⟩ = (canonicalSchedule h).idBits (canonicalSchedule h).depth) :
    f = encMinimapBaseSubEnv (canonicalMinimapBaseSubEnv (canonicalSchedule h) w
      (canonicalTreeLayout h w 0).mm.streamBase) := by
  let e := canonicalMinimapBaseSubEnv (canonicalSchedule h) w
    (canonicalTreeLayout h w 0).mm.streamBase
  let el := e.scan.elem
  let b := el.base
  let r := e.rep
  have hsc (j : Fin 20) := (encMinimapBaseSubEnv_scan e j).symm
  have hel (j : Fin 18) := (encMinimapScanEnv_elem e.scan j).symm.trans (hsc _)
  have hbs (j : Fin 16) := (encMinimapElemEnv_base el j).symm.trans (hel _)
  have hcx (j : Fin 14) := (encMinimapInitEnv_ctx b j).symm.trans (hbs _)
  have hmm (j : Fin 9) := (encMinimapTablesCtx_env b.ctx j).symm.trans (hcx _)
  have hrl (j : Fin 5) := (encMinimapTablesCtx_layout b.ctx j).symm.trans (hcx _)
  refine funext fun
  | ⟨0, _⟩ => (ht 0 (by decide)).trans ((encMinimapEnv_coord_0 e.mm).symm.trans (hmm 0))
  | ⟨1, _⟩ => (ht 1 (by decide)).trans ((encMinimapEnv_coord_1 e.mm).symm.trans (hmm 1))
  | ⟨2, _⟩ => (ht 2 (by decide)).trans ((encMinimapEnv_coord_2 e.mm).symm.trans (hmm 2))
  | ⟨3, _⟩ => (ht 3 (by decide)).trans ((encMinimapEnv_coord_3 e.mm).symm.trans (hmm 3))
  | ⟨4, _⟩ => (ht 4 (by decide)).trans ((encMinimapEnv_coord_4 e.mm).symm.trans (hmm 4))
  | ⟨5, _⟩ => (ht 5 (by decide)).trans ((encMinimapEnv_coord_5 e.mm).symm.trans (hmm 5))
  | ⟨6, _⟩ => (ht 6 (by decide)).trans ((encMinimapEnv_coord_6 e.mm).symm.trans (hmm 6))
  | ⟨7, _⟩ => (ht 7 (by decide)).trans ((encMinimapEnv_coord_7 e.mm).symm.trans (hmm 7))
  | ⟨8, _⟩ => (ht 8 (by decide)).trans ((encMinimapEnv_coord_8 e.mm).symm.trans (hmm 8))
  | ⟨9, _⟩ => (ht 9 (by decide)).trans ((encMinimapReplaceLayout_coord_0 r).symm.trans (hrl 0))
  | ⟨10, _⟩ => (ht 10 (by decide)).trans ((encMinimapReplaceLayout_coord_1 r).symm.trans (hrl 1))
  | ⟨11, _⟩ => (ht 11 (by decide)).trans ((encMinimapReplaceLayout_coord_2 r).symm.trans (hrl 2))
  | ⟨12, _⟩ => (ht 12 (by decide)).trans ((encMinimapReplaceLayout_coord_3 r).symm.trans (hrl 3))
  | ⟨13, _⟩ => (ht 13 (by decide)).trans ((encMinimapReplaceLayout_coord_4 r).symm.trans (hrl 4))
  | ⟨14, _⟩ => (ht 14 (by decide)).trans ((encMinimapInitEnv_coord_14 b).symm.trans (hbs 14))
  | ⟨15, _⟩ => (ht 15 (by decide)).trans ((encMinimapInitEnv_coord_15 b).symm.trans (hbs 15))
  | ⟨16, _⟩ => h16.trans ((encMinimapElemEnv_coord_16 el).symm.trans (hel 16))
  | ⟨17, _⟩ => (ht 17 (by decide)).trans ((encMinimapElemEnv_coord_17 el).symm.trans (hel 17))
  | ⟨18, _⟩ => (ht 18 (by decide)).trans ((encMinimapScanEnv_coord_18 e.scan).symm.trans (hsc 18))
  | ⟨19, _⟩ => (ht 19 (by decide)).trans ((encMinimapScanEnv_coord_19 e.scan).symm.trans (hsc 19))
  | ⟨20, _⟩ => (ht 20 (by decide)).trans (encMinimapBaseSubEnv_coord_20 e).symm
  | ⟨k + 21, hk⟩ => absurd hk (Nat.not_lt_of_ge (Nat.le_add_left 21 k))

private theorem exists_minimap_core :
    HasDetStage (fun h w sc m => ClAt h w m ∧ SchemeSlices h w sc m)
      (fun h w sc m => ClAt h w m ∧ BaseTabsRep h w sc m) := by
  obtain ⟨n₀, C, emit₀, hM⟩ := realizesBounded_initMinimapTablesGen
  let idx : Fin 21 → Fin 23 := fun i => ⟨1 + i.val, by omega⟩
  have hpos : ∀ i, 0 < (idx i).val := fun i => Nat.add_pos_left Nat.one_pos i.val
  refine ⟨23 + (0 + n₀ + 1), 46 + 2 * C, fun _ tmp =>
    .seq (.seq (.seq (emitCfgWords 22 mmSlots (fun i => tmp ⟨i.val, by omega⟩))
        (.op (.const (tmp ⟨22, by omega⟩) 1)))
      (.op (.exactBin .sub (tmp ⟨17, by omega⟩) (tmp ⟨17, by omega⟩) (tmp ⟨22, by omega⟩))))
      (AddressSpace.Code.ofCode .core rfl (emit₀ (tmp ⟨0, by omega⟩)
        (fun i => tmp ⟨(idx i).val, by omega⟩) (fun j => tmp (Fin.natAdd 23 j)))),
    fun {r} _ tmp htmp => ⟨nrw_seq (nrw_seq (nrw_seq (emitCfgWords_not_readsWidth _ _ _)
        (nrw_const _ _)) nrw_bin) (spec_nrw_idx hM htmp le_rfl (by decide) idx hpos),
      fun {_ _ n _ _ _ _ _ w} h _ {scheme} x ⟨hU, hV, hx, hcfg, hw, hfr⟩ ⟨hcl, hsch⟩ => ?_⟩⟩
  let P := canonicalSchedule h
  let sb := (canonicalTreeLayout h w 0).mm.streamBase
  let env := canonicalMinimapBaseSubEnv P w sb
  have ha := canonical_initArith h hU
  have hv₀ := canonicalMinimapBaseSubEnv_valid (w := w) (streamBase := sb) h hU
    ((Nat.add_le_add_left (packedWords_mono
      ((Nat.le_add_right _ _).trans (Ops.canonical_descBase_le h)) le_rfl) _).trans ha.fr_fbo)
  obtain ⟨y, hy, hys, hyout⟩ := loadCfg_step (L := coreWords h w) h hU hV mmSlots (by decide)
    htmp (by omega) hx hcfg
  let r17 : Fin r := tmp ⟨17, by omega⟩
  let r22 : Fin r := tmp ⟨22, by omega⟩
  have h1 := hy.setOp ⟨22, by omega⟩ (CodeExecPeak.const
    (fits_of_lt_four (v := 1) ha.two_le_w (by decide)))
  have hsub_ev : BinOp.evalExact .sub ((y.set r22 1).regs r17) ((y.set r22 1).regs r22) =
      some (P.idBits P.depth) := by
    have hr17 : (y.set r22 1).regs r17 = P.idBits P.depth + 1 :=
      (Function.update_of_ne (htmp.ne (Fin.ne_of_val_ne (by decide : 17 ≠ 22))) _ _).trans
        (hyout 17)
    have hr22 : (y.set r22 1).regs r22 = 1 := Function.update_self r22 1 _
    rw [hr17, hr22, BinOp.evalExact, ite_eq_left (Nat.le_add_left 1 _), Nat.add_sub_cancel]
  have hpre := h1.setOp ⟨17, by omega⟩ (CodeExecPeak.exactBin hsub_ev
    ((Nat.le_succ _).trans_lt (hv₀.idBits_succ_le_w.trans_lt Nat.lt_two_pow_self)))
  let x₁ := (y.set r22 1).set r17 (P.idBits P.depth)
  have ht (i : Fin 22) (hne : i.val ≠ 17) :
      x₁.regs (tmp ⟨i.val, by omega⟩) = canonicalCfgWord h w (mmSlots i) :=
    (Function.update_of_ne (htmp.ne (Fin.ne_of_val_ne hne)) _ _).trans
      ((Function.update_of_ne (htmp.ne (Fin.ne_of_val_ne i.isLt.ne)) _ _).trans (hyout i))
  have hfr0 : x₁.regs (tmp ⟨0, by omega⟩) = coreWords h w := ht 0 (by decide)
  have hin := mm_enc_eq h (x₁.regs ∘ fun i => tmp ⟨(idx i).val, by omega⟩)
    (fun i hi => ht ⟨1 + i.val, by omega⟩ (show 1 + i.val ≠ 17 by omega))
    (core_set_self (y.set r22 1) r17 (P.idBits P.depth))
  have hwf := wellFormed_memoryState (frontier := tmp ⟨0, by omega⟩)
    (hpre.bounded.toWordRAMData (hpre.width_eq.trans hw).le)
  have hxm : (x₁.addressSpaces .core).mem = (x.addressSpaces .core).mem :=
    congrArg AddressSpace.mem (congrFun hys .core)
  have hsch₁ := Eq.mpr (congrArg (SchemeSlices h w scheme) hxm) hsch
  have hv₁ := Eq.mpr (congrArg (env.Valid (leafX P)) hfr0) hv₀
  have hft := initMinimapTablesGenProg_framedTriple env (leafX P) scheme
    (memoryState (tmp ⟨0, by omega⟩) (x₁.toWordRAMData CorePort.core)) hv₁ hwf hsch₁
  obtain ⟨_, z, hst, ⟨_, _, htab, htr, hch, hsch'⟩, hout, _, _⟩ := runDetIdx hM htmp le_rfl
    (by decide) idx hpos hpre.bounded (hpre.width_eq.trans hw) (hfr.trans_eq hpre.fr_eq.symm)
    hfr0 hin ⟨leafX P, scheme, rfl, hv₁, hwf, hsch₁⟩ hft (fun _ _ ⟨_, hfe, _⟩ => hfe)
  have hcost : initMinimapTablesCost env.mm.uLeaf env.mm.nLeaf env.chooseUn ≤ n :=
    initMinimapTablesCost_le_n h
  exact ⟨z, (hpre.seq hst).mono_bound (by nlinarith [h.two_le_n]),
    clmul_congr_of_ge_sb ha.two_le_w hcl (fun a ha' =>
      (hout a fun ⟨hge, _⟩ => Nat.not_lt_of_ge hge ha').trans (congrFun hxm a)),
    ⟨funext fun i => extractPerm_of_isPermSlice (hsch' i), htab, htr, hch⟩⟩

private theorem encLevelDesc_word_fits {fb w : ℕ} {d : LevelDesc}
    (hd : d.FieldsLt fb) (hfb : fb ≤ w) (k : Fin 24) : Fits w (encLevelDesc d k) :=
  let ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩ := hd
  (encLevelDesc_fits h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 k).mono hfb

private def descSlots : Fin 5 → ℕ
  | ⟨0, _⟩ => 36 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 18 | ⟨3, _⟩ => 19 | ⟨4, _⟩ => 2

private def emitDescRows {r n₀ : ℕ} (P : TreeSchedule)
    (emitW : Fin r → (Fin 29 → Fin r) → (Fin (0 + n₀ + 1) → Fin r) → Cslib.WordRAM.Code .exact r)
    (tmp : Fin (30 + (0 + n₀ + 1)) → Fin r) : ℕ → AddressSpace.Code coreSig .exact r
  | 0 => .skip
  | k + 1 =>
    .seq (emitDescRows P emitW tmp k)
      (.seq (emitConsts 25
          (Fin.cons k (encLevelDesc (mkCanonicalLevelDesc P (canonicalLayoutOffsets P) P.cap k)))
          (fun j => tmp ⟨5 + j.val, by omega⟩))
        (AddressSpace.Code.ofCode .core rfl (emitW (tmp ⟨0, by omega⟩)
          (fun i => tmp ⟨1 + i.val, by omega⟩) (fun j => tmp ⟨30 + j.val, by omega⟩))))

private theorem emitDescRows_not_readsWidth {r n₀ : ℕ} (P : TreeSchedule)
    (emitW : Fin r → (Fin 29 → Fin r) → (Fin (0 + n₀ + 1) → Fin r) → Cslib.WordRAM.Code .exact r)
    (tmp : Fin (30 + (0 + n₀ + 1)) → Fin r)
    (hnw : ¬(AddressSpace.Code.ofCode (σ := coreSig) .core rfl (emitW (tmp ⟨0, by omega⟩)
      (fun i => tmp ⟨1 + i.val, by omega⟩) (fun j => tmp ⟨30 + j.val, by omega⟩))).ReadsWidth) :
    ∀ k, ¬(emitDescRows P emitW tmp k).ReadsWidth
  | 0 => readsWidth_skip
  | k + 1 => nrw_seq (emitDescRows_not_readsWidth P emitW tmp hnw k)
      (nrw_seq (emitConsts_not_readsWidth _ _ _) hnw)

private theorem desc_row_enc_eq {U V n R p_min q_min p_max q_max w k : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (dk : LevelDesc) (g : Fin 30 → ℕ)
    (h5 : ∀ i : Fin 5, g ⟨i.val, by omega⟩ = canonicalCfgWord h w (descSlots i))
    (hc : ∀ j : Fin 25, g ⟨5 + j.val, by omega⟩ = (Fin.cons k (encLevelDesc dk) : Fin 25 → ℕ) j) :
    (fun i : Fin 29 => g ⟨1 + i.val, by omega⟩) =
      WordEncoding.encode ((⟨(canonicalTreeLayout h w 0).mm.streamBase,
        descBaseOffOf (canonicalSchedule h), descFieldBits (canonicalSchedule h),
        w, k⟩ : LevelDescLoc), dk) :=
  let loc : LevelDescLoc := ⟨(canonicalTreeLayout h w 0).mm.streamBase,
    descBaseOffOf (canonicalSchedule h), descFieldBits (canonicalSchedule h), w, k⟩
  have hloc : ∀ i : Fin 5, g (Fin.castAdd 24 (Fin.natAdd 1 i)) = encLevelDescLoc loc i := fun
    | ⟨0, _⟩ => (h5 1).trans (encLevelDescLoc_coord_0 loc).symm
    | ⟨1, _⟩ => (h5 2).trans (encLevelDescLoc_coord_1 loc).symm
    | ⟨2, _⟩ => (h5 3).trans (encLevelDescLoc_coord_2 loc).symm
    | ⟨3, _⟩ => (h5 4).trans (encLevelDescLoc_coord_3 loc).symm
    | ⟨4, _⟩ => (hc 0).trans (encLevelDescLoc_coord_4 loc).symm
  funext (Fin.addCases (m := 5) (n := 24)
    (fun i => (hloc i).trans (appendWords_castAdd encLevelDescLoc encLevelDesc (loc, dk) i).symm)
    (fun j => ((congrArg g (show (⟨1 + (5 + j.val), by omega⟩ : Fin 30) = ⟨5 + j.succ.val, by omega⟩
        from Fin.ext (show 1 + (5 + j.val) = 5 + (j.val + 1) by omega))).trans
      (hc j.succ)).trans (appendWords_natAdd encLevelDescLoc encLevelDesc (loc, dk) j).symm))

private def WriteDescPre : ℕ → LevelDescLoc × LevelDesc → Memory.State → Prop :=
  fun w (loc, desc) s => LevelDescAccessPre w loc s ∧ desc.FieldsLt loc.fieldBits

private theorem emitDescRows_exec {U V n R p_min q_min p_max q_max r n₀ C w : ℕ}
    {emitW : ∀ {r : ℕ}, Fin r → (Fin 29 → Fin r) → (Fin (0 + n₀ + 1) → Fin r) →
      Cslib.WordRAM.Code .exact r}
    (hW : Realizes.SpecBounded (k := 29) (l := 0) .exact writeLevelDescGenProg
      WordEncoding.encode WordEncoding.encode WriteDescPre (fun _ _ => 0) n₀ C emitW)
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {tmp : Fin (30 + (0 + n₀ + 1)) → Fin r} (htmp : Function.Injective tmp)
    (x : AddressSpace.Data CorePort r) (hr : CoreReady h w x)
    (hreg : ∀ i : Fin 5, x.regs (tmp ⟨i.val, by omega⟩) = canonicalCfgWord h w (descSlots i))
    (hcl : ClAt h w (x.addressSpaces .core).mem) :
    ∀ k, k ≤ (canonicalSchedule h).depth + 1 →
      let P := canonicalSchedule h
      let sb := (canonicalTreeLayout h w 0).mm.streamBase
      ∃ z, CoreStep w (coreWords h w) tmp (emitDescRows P emitW tmp k) x z (k * (25 + C * 97)) ∧
        (∀ i : Fin 5, z.regs (tmp ⟨i.val, by omega⟩) = canonicalCfgWord h w (descSlots i)) ∧
        ClAt h w (z.addressSpaces .core).mem ∧
        (∀ j < k, readLevelDescPure ⟨sb, descBaseOffOf P, descFieldBits P, w, j⟩
          (z.addressSpaces .core).mem =
            mkCanonicalLevelDesc P (canonicalLayoutOffsets P) P.cap j) ∧
        (∀ o wd, o + wd ≤ descBaseOffOf P →
          readBitsAt sb o wd w (z.addressSpaces .core).mem =
            readBitsAt sb o wd w (x.addressSpaces .core).mem)
  | 0, _ =>
    let ⟨_, _, hx, _, _, _⟩ := hr
    ⟨x, ⟨(CodeExecPeak.skip ⟨rfl, fun _ => rfl⟩).mono_bound (Nat.zero_le _),
      hx, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, hreg, hcl,
      fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
  | k + 1, hk => by
    let P := canonicalSchedule h
    let sb := (canonicalTreeLayout h w 0).mm.streamBase
    let fb := descFieldBits P
    let dk := mkCanonicalLevelDesc P (canonicalLayoutOffsets P) P.cap k
    let loc : LevelDescLoc := ⟨sb, descBaseOffOf P, fb, w, k⟩
    have hkd : k ≤ P.depth := Nat.le_of_succ_le_succ hk
    obtain ⟨y₁, hs₁, hreg₁, hcl₁, hrows₁, hlow₁⟩ :=
      emitDescRows_exec hW h htmp x hr hreg hcl k (Nat.le_of_succ_le hk)
    obtain ⟨hU, _, hy₁b, _, hy₁w, hy₁fr⟩ := coreStep_ready hs₁ hr
    have ha := canonical_initArith h hU
    obtain ⟨hfb_pos, hfb_w⟩ := canonical_descFieldBits_bounds h hU
    have hdk := Ops.canonical_levelDescFieldsLt h hkd
    have hk_fit : Fits w k :=
      (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hkd) (canonical_depth_le_log h).2).trans ha.n_lt
    obtain ⟨y₂, hc, hcs, hcout, hcfr⟩ := emitConsts_exec (w := w) 25 (Fin.cons k (encLevelDesc dk))
      (fun j => tmp ⟨5 + j.val, by omega⟩) y₁ (slice_inj (off := 5) (k := 25) htmp (by omega))
      (Fin.cases hk_fit (encLevelDesc_word_fits hdk hfb_w))
    have hs₂ : CoreStep w (coreWords h w) tmp _ y₁ y₂ 25 :=
      CoreStep.of_reg hy₁b hc hcs fun i hi => hcfr i fun j => hi ⟨5 + j.val, by omega⟩
    have h5 (i : Fin 5) : y₂.regs (tmp ⟨i.val, by omega⟩) = canonicalCfgWord h w (descSlots i) :=
      (hcfr _ fun j => htmp.ne (Fin.ne_of_val_ne (show 5 + j.val ≠ i.val by omega))).trans
        (hreg₁ i)
    have hin := desc_row_enc_eq h dk (fun i => y₂.regs (tmp ⟨i.val, by omega⟩)) h5 hcout
    have hbd : descBaseOffOf P + (k + 1) * (24 * fb) ≤ forestBitOffOf P :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _).trans (Ops.canonical_descBase_le h)
    have hfr_s := ha.fr_fbo.trans_eq (h5 0).symm
    have hft := writeLevelDesc_framedTriple (loc := loc) (desc := dk) rfl hfb_pos hfb_w hdk hbd
      (wellFormed_memoryState (hs₂.bounded.toWordRAMData (hs₂.width_eq.trans hy₁w).le)) hfr_s
    obtain ⟨_, z, hs₃, ⟨_, _, hrb, hbits⟩, hout, _, hkeep⟩ := runDetIdx (k := 29) (l := 0)
      (nS := n₀) (C := C) (p := writeLevelDescGenProg) (input := WordEncoding.encode)
      (output := WordEncoding.encode) (safe := WriteDescPre) (emit := emitW) (d := (loc, dk))
      hW htmp le_rfl (by decide) (fun i : Fin 29 => ⟨1 + i.val, by omega⟩)
      (fun i => Nat.add_pos_left Nat.one_pos i.val) hs₂.bounded (hs₂.width_eq.trans hy₁w)
      (hy₁fr.trans_eq hs₂.fr_eq.symm) (h5 0) hin
      ⟨⟨forestBitOffOf P, rfl, hfb_pos, hfb_w, hbd, hbd.trans_lt ha.fit_fbo, hfr_s⟩, hdk⟩
      hft (fun _ _ ⟨hfe, _⟩ => hfe)
    have hcm : (y₂.addressSpaces .core).mem = _ := congrArg AddressSpace.mem (congrFun hcs .core)
    refine ⟨z, (hs₁.seq (hs₂.seq hs₃)).mono_bound (Nat.succ_mul k (25 + C * 97)).symm.le,
      fun i => (hkeep ⟨i.val, by omega⟩).trans (h5 i),
      clmul_congr_of_ge_sb ha.two_le_w hcl₁ (fun a ha' =>
        (hout a fun ⟨hge, _⟩ => Nat.not_lt_of_ge hge ha').trans (congrFun hcm a)),
      fun j hj => (eq_or_lt_of_le (Nat.le_of_lt_succ hj)).elim
        (fun he => Eq.mpr (congrArg (fun t => readLevelDescPure ⟨sb, descBaseOffOf P, fb, w, t⟩
          (z.addressSpaces .core).mem = mkCanonicalLevelDesc P (canonicalLayoutOffsets P) P.cap t)
          he) hrb)
        fun hlt => readLevelDescPure_eq_of_enc fun t => ?_,
      fun o wd hhi => ((hbits o wd (Or.inl (hhi.trans (Nat.le_add_right _ _)))).trans
        (congrArg (readBitsAt sb o wd w) hcm)).trans (hlow₁ o wd hhi)⟩
    have ht1 := mul_add_le_of_lt (s := fb) t.isLt
    have hj1 := mul_add_le_of_lt (s := 24 * fb) hlt
    rw [← hrows₁ j hlt, encLevelDesc_readLevelDescPure]
    dsimp only [loc] at hbits
    exact (hbits (descBaseOffOf P + j * (24 * fb) + t.val * fb) fb (Or.inl (by omega))).trans
      (congrArg (readBitsAt sb _ _ w) hcm)

private theorem exists_desc_core :
    HasDetStage (fun h w sc m => ClAt h w m ∧ BaseTabsRep h w sc m)
      (fun h w sc m => ClAt h w m ∧ BaseTabsRep h w sc m ∧ DescAt h w m) := by
  obtain ⟨n₀, C, emitW, hW⟩ := realizesBounded_writeLevelDescGen
  have hW' : Realizes.SpecBounded (k := 29) (l := 0) .exact writeLevelDescGenProg
      WordEncoding.encode WordEncoding.encode WriteDescPre (fun _ _ => 0) n₀ C emitW := hW
  refine ⟨30 + (0 + n₀ + 1), 35 + 97 * C, fun P tmp =>
    .seq (emitCfgWords 5 descSlots (fun i => tmp ⟨i.val, by omega⟩))
      (emitDescRows P emitW tmp (P.depth + 1)),
    fun P tmp htmp => ?_⟩
  have hnw := spec_nrw_idx (k := 29) (l := 0) (nS := n₀) (C := C) (p := writeLevelDescGenProg)
    (input := WordEncoding.encode) (output := WordEncoding.encode) (safe := WriteDescPre)
    (emit := emitW) hW' htmp le_rfl (by decide : 0 < 30)
    (fun i : Fin 29 => ⟨1 + i.val, by omega⟩) (fun i => Nat.add_pos_left Nat.one_pos i.val)
  refine ⟨nrw_seq (emitCfgWords_not_readsWidth _ _ _)
      (emitDescRows_not_readsWidth P emitW tmp hnw _),
    fun {_ _ n _ _ _ _ _ w} h hP {_} x hr ⟨hcl, hb⟩ => ?_⟩
  subst hP
  have ⟨hU, hV, hx, hcfg, _, _⟩ := hr
  obtain ⟨y, hpre, hys, hyout⟩ := loadCfg_step (L := coreWords h w) h hU hV descSlots (by decide)
    htmp (by omega) hx hcfg
  have hym : (y.addressSpaces .core).mem = (x.addressSpaces .core).mem :=
    congrArg AddressSpace.mem (congrFun hys .core)
  obtain ⟨z, hs, _, hcl', hrows, hlow⟩ := emitDescRows_exec (n₀ := n₀) (C := C) (emitW := emitW)
    hW' h htmp y (coreStep_ready hpre hr)
    hyout (Eq.mpr (congrArg (ClAt h w) hym) hcl) ((canonicalSchedule h).depth + 1) le_rfl
  have hn2 := h.two_le_n
  have hel := (canonical_tabOrder (canonicalSchedule h)).el_desc
  have hmul : ((canonicalSchedule h).depth + 1) * (25 + C * 97) ≤ n * (25 + C * 97) :=
    Nat.mul_le_mul_right _ (canonical_depth_le_log h).2
  let sb := (canonicalTreeLayout h w 0).mm.streamBase
  exact ⟨z, (hpre.seq hs).mono_bound (by linarith), hcl',
    tabs_prefix_congr_w h hU (fun o k _ _ hhi =>
      (hlow o k (hhi.trans hel)).trans (congrArg (readBitsAt sb o k w) hym)) hb,
    fun ℓ hℓ => hrows ℓ (Nat.lt_succ_of_le hℓ)⟩

private def dfsSlots (i : Fin 23) : ℕ := match i.val with
  | 0 => 36 | 1 => 2 | 2 => 3 | 3 => 37 | 4 => 38 | 5 => 39 | 6 => 40 | 7 => 16
  | 8 => 18 | 9 => 19 | 10 => 55 | 11 => 56 | 12 => 57 | 13 => 58 | 14 => 59 | 15 => 60
  | 16 => 61 | 17 => 62 | 18 => 48 | 19 => 63 | 20 => 42 | 21 => 47 | _ => 45

private def dfsSrcIdx (i : Fin 23) : Fin 25 :=
  if i.val < 3 then ⟨1 + i.val, by omega⟩
  else if i.val = 3 then ⟨23, by omega⟩
  else ⟨i.val, by omega⟩

private theorem dfs_enc_eq {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (g : Fin 25 → ℕ)
    (ht : ∀ i : Fin 23, g ⟨i.val, by omega⟩ = canonicalCfgWord h w (dfsSlots i))
    (h23 : g ⟨23, by decide⟩ = 0) :
    (fun i => g (dfsSrcIdx i)) = encDfsEnv (canonicalTreeLayout h w 0).dfs := by
  let d := (canonicalTreeLayout h w 0).dfs
  have hsc := encSharedEvalScalars_of_cfg h (fun j => g (dfsSrcIdx (Fin.castAdd 16 j)))
    (ht 1) (ht 2) (ht 3) h23 (ht 4) (ht 5) (ht 6)
  exact funext (Fin.addCases (m := 7) (n := 16)
    (fun j => (hsc j).trans (encDfsEnv_sc d j).symm)
    (fun
      | ⟨0, _⟩ => (ht 7).trans (encDfsEnv_coord_7 d).symm
      | ⟨1, _⟩ => (ht 8).trans (encDfsEnv_coord_8 d).symm
      | ⟨2, _⟩ => (ht 9).trans (encDfsEnv_coord_9 d).symm
      | ⟨3, _⟩ => (ht 10).trans (encDfsEnv_coord_10 d).symm
      | ⟨4, _⟩ => (ht 11).trans (encDfsEnv_coord_11 d).symm
      | ⟨5, _⟩ => (ht 12).trans (encDfsEnv_coord_12 d).symm
      | ⟨6, _⟩ => (ht 13).trans (encDfsEnv_coord_13 d).symm
      | ⟨7, _⟩ => (ht 14).trans (encDfsEnv_coord_14 d).symm
      | ⟨8, _⟩ => (ht 15).trans (encDfsEnv_coord_15 d).symm
      | ⟨9, _⟩ => (ht 16).trans (encDfsEnv_coord_16 d).symm
      | ⟨10, _⟩ => (ht 17).trans (encDfsEnv_coord_17 d).symm
      | ⟨11, _⟩ => (ht 18).trans (encDfsEnv_coord_18 d).symm
      | ⟨12, _⟩ => (ht 19).trans (encDfsEnv_coord_19 d).symm
      | ⟨13, _⟩ => (ht 20).trans (encDfsEnv_coord_20 d).symm
      | ⟨14, _⟩ => (ht 21).trans (encDfsEnv_coord_21 d).symm
      | ⟨15, _⟩ => (ht 22).trans (encDfsEnv_coord_22 d).symm
      | ⟨k + 16, hk⟩ => absurd hk (Nat.not_lt_of_ge (Nat.le_add_left 16 k))))

private theorem exists_dfs_core :
    HasDetStage (fun h w sc m => ClAt h w m ∧ BaseTabsRep h w sc m ∧ DescAt h w m)
      (fun h w sc m => ClAt h w m ∧ BaseTabsRep h w sc m ∧ DescAt h w m ∧ DfsAt h w m) := by
  obtain ⟨n₀, C, emit₀, hD⟩ := realizesBounded_initDfsLookupTabGen
  have hpos : ∀ i, 0 < (dfsSrcIdx i).val := by decide
  refine ⟨25 + (0 + n₀ + 1), 50 + 2 * C, fun _ tmp =>
    .seq (.seq (.seq (emitCfgWords 23 dfsSlots (fun i => tmp ⟨i.val, by omega⟩))
        (.op (.const (tmp ⟨23, by omega⟩) 0))) (.op (.const (tmp ⟨24, by omega⟩) 3)))
      (.branch (.lt (tmp ⟨7, by omega⟩) (tmp ⟨24, by omega⟩)) .skip
        (AddressSpace.Code.ofCode .core rfl (emit₀ (tmp ⟨0, by omega⟩)
          (fun i => tmp ⟨(dfsSrcIdx i).val, by omega⟩) (fun j => tmp (Fin.natAdd 25 j))))),
    fun {r} _ tmp htmp => ⟨nrw_seq (nrw_seq (nrw_seq (emitCfgWords_not_readsWidth _ _ _)
        (nrw_const _ _)) (nrw_const _ _))
      (mt (readsWidth_branch ..).mp (not_or.mpr ⟨readsWidth_skip,
        spec_nrw_idx hD htmp le_rfl (by decide) dfsSrcIdx hpos⟩)),
      fun {_ _ n _ _ _ _ _ w} h _ {scheme} x ⟨hU, hV, hx, hcfg, hw, hfr⟩ ⟨hcl, hb, hdesc⟩ => ?_⟩⟩
  let P := canonicalSchedule h
  have ha := canonical_initArith h hU
  obtain ⟨y, hy, hys, hyout⟩ := loadCfg_step (L := coreWords h w) h hU hV dfsSlots (by decide)
    htmp (by omega) hx hcfg
  let r23 : Fin r := tmp ⟨23, by omega⟩
  let r24 : Fin r := tmp ⟨24, by omega⟩
  have hpre := (hy.setOp ⟨23, by omega⟩ (CodeExecPeak.const (fits_zero w))).setOp ⟨24, by omega⟩
    (CodeExecPeak.const (fits_of_lt_four (v := 3) ha.two_le_w (by decide)))
  let x₁ := (y.set r23 0).set r24 3
  have ht (i : Fin 23) : x₁.regs (tmp ⟨i.val, by omega⟩) = canonicalCfgWord h w (dfsSlots i) :=
    (Function.update_of_ne (htmp.ne (Fin.ne_of_val_ne (Nat.lt_succ_of_lt i.isLt).ne)) _ _).trans
      ((Function.update_of_ne (htmp.ne (Fin.ne_of_val_ne i.isLt.ne)) _ _).trans (hyout i))
  have hxm : (x₁.addressSpaces .core).mem = _ := congrArg AddressSpace.mem (congrFun hys .core)
  obtain ⟨hcl₁, hb₁, hd₁⟩ := Eq.mpr (congrArg (fun m => ClAt h w m ∧ BaseTabsRep h w scheme m ∧
    DescAt h w m) hxm) ⟨hcl, hb, hdesc⟩
  have ⟨hr7, hr24⟩ : x₁.regs (tmp ⟨7, by omega⟩) = P.depth ∧ x₁.regs r24 = 3 :=
    ⟨ht 7, Function.update_self r24 3 _⟩
  by_cases h3 : 3 ≤ P.depth
  · have hin := dfs_enc_eq h (fun i => x₁.regs (tmp ⟨i.val, by omega⟩)) ht
      ((Function.update_of_ne (htmp.ne (Fin.ne_of_val_ne (by decide : 23 ≠ 24))) _ _).trans
        (core_set_self y r23 0))
    have hv := canonical_initDfsTabValid (s := memoryState (tmp ⟨0, by omega⟩)
      (x₁.toWordRAMData CorePort.core)) h hU h3 (ha.sp_le_cw.trans_eq (ht 0).symm)
      hcl₁ (match hb₁ with | ⟨_, hm, _⟩ => hm) hd₁
    obtain ⟨hpd, hft⟩ := initDfsLookupTab_spec ha.two_le_w (wellFormed_memoryState
      (hpre.bounded.toWordRAMData (hpre.width_eq.trans hw).le)) rfl (fun _ => hv)
    obtain ⟨_, z, hst, ⟨_, _, hv', hdfs, hbits⟩, _, _, _⟩ := runDetIdx hD htmp le_rfl (by decide)
      dfsSrcIdx hpos hpre.bounded (hpre.width_eq.trans hw) (hfr.trans_eq hpre.fr_eq.symm)
      (ht 0) hin hpd hft (fun _ _ ⟨hfe, _⟩ => hfe)
    have hbr : CoreStep w (coreWords h w) tmp _ x₁ z _ := { hst with
      exec := hst.exec.branch_neg (c := .lt (tmp ⟨7, by omega⟩) r24) (pos := .skip)
        (mt Cond.holds_lt.mp (show ¬x₁.regs (tmp ⟨7, by omega⟩) < x₁.regs r24 by omega)) }
    have hcost : initDfsTabCostBound (canonicalSchedule h)
        (canonicalLayoutOffsets (canonicalSchedule h)).leafSubBits (canonicalSchedule h).cap ≤ n :=
      initDfsTabCostBound_le_n h h3
    have ord := canonical_tabOrder P
    have hel_sc := ord.el_desc.trans ord.desc_sc
    exact ⟨z, (hpre.seq hbr).mono_bound (by nlinarith [h.two_le_n]), (hv' h3).hvalid3.hready.htab,
      tabs_prefix_congr_w h hU (fun o k _ _ hhi =>
        hbits o k (hhi.trans (hel_sc.trans (Ops.canonical_descBase_le h))) fun _ =>
          ⟨Or.inl (hhi.trans hel_sc), Or.inl (hhi.trans (hel_sc.trans ord.sc_tab))⟩) hb₁,
      (hv' h3).hvalid3.hdesc_rep, hdfs⟩
  · exact ⟨x₁, (hpre.seq (CoreStep.of_reg hpre.bounded
      (CodeExecPeak.branch_pos (c := .lt (tmp ⟨7, by omega⟩) r24)
        (Cond.holds_lt.mpr (show x₁.regs (tmp ⟨7, by omega⟩) < x₁.regs r24 by omega))
        (.skip ⟨rfl, fun _ => rfl⟩)) rfl (fun _ _ => rfl))).mono_bound
      (by nlinarith [h.two_le_n]), hcl₁, hb₁, hd₁, fun h3' => absurd h3' h3⟩

private def rootSlots (i : Fin 15) : ℕ := if i.val = 0 then 36 else i.val + 1

private theorem exists_rootInit_core :
    HasDetStage (fun h w sc m => ClAt h w m ∧ BaseTabsRep h w sc m ∧ DescAt h w m ∧ DfsAt h w m)
      (fun h w sc m => StaticInitPost h w sc m) := by
  obtain ⟨n₀, C, emit₀, hR⟩ := realizesBounded_rootInitAllGen
  let idx : Fin 14 → Fin 15 := fun i => ⟨1 + i.val, by omega⟩
  have hpos : ∀ i, 0 < (idx i).val := fun i => Nat.add_pos_left Nat.one_pos i.val
  refine ⟨15 + (0 + n₀ + 1), 30 + 33 * C, fun _ tmp =>
    .seq (emitCfgWords 15 rootSlots (fun i => tmp ⟨i.val, by omega⟩))
      (AddressSpace.Code.ofCode .core rfl (emit₀ (tmp ⟨0, by omega⟩)
        (fun i => tmp ⟨(idx i).val, by omega⟩) (fun j => tmp (Fin.natAdd 15 j)))),
    fun _ tmp htmp => ?_⟩
  have hnw := spec_nrw_idx hR htmp le_rfl (by decide : 0 < 15) idx hpos
  refine ⟨nrw_seq (emitCfgWords_not_readsWidth _ _ _) hnw,
    fun {_ V n _ _ _ _ _ w} h _ {_} x ⟨hU, hV, hx, hcfg, hw, hfr⟩ ⟨hcl, hb, hdesc, hdfs⟩ => ?_⟩
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w 0
  have ha := canonical_initArith h hU
  obtain ⟨y, hpre, hys, hyout⟩ := loadCfg_step (L := coreWords h w) h hU hV rootSlots (by decide)
    htmp (by omega) hx hcfg
  have hin : y.regs ∘ (fun i => tmp ⟨(idx i).val, by omega⟩) = encRootForestEnv tl.fe :=
    funext fun
    | ⟨0, _⟩ => (hyout 1).trans (encRootForestEnv_coord_0 tl.fe).symm
    | ⟨1, _⟩ => (hyout 2).trans (encRootForestEnv_coord_1 tl.fe).symm
    | ⟨2, _⟩ => (hyout 3).trans (encRootForestEnv_coord_2 tl.fe).symm
    | ⟨3, _⟩ => (hyout 4).trans (encRootForestEnv_coord_3 tl.fe).symm
    | ⟨4, _⟩ => (hyout 5).trans (encRootForestEnv_coord_4 tl.fe).symm
    | ⟨5, _⟩ => (hyout 6).trans (encRootForestEnv_coord_5 tl.fe).symm
    | ⟨6, _⟩ => (hyout 7).trans (encRootForestEnv_coord_6 tl.fe).symm
    | ⟨7, _⟩ => (hyout 8).trans (encRootForestEnv_coord_7 tl.fe).symm
    | ⟨8, _⟩ => (hyout 9).trans (encRootForestEnv_coord_8 tl.fe).symm
    | ⟨9, _⟩ => (hyout 10).trans (encRootForestEnv_coord_9 tl.fe).symm
    | ⟨10, _⟩ => (hyout 11).trans (encRootForestEnv_coord_10 tl.fe).symm
    | ⟨11, _⟩ => (hyout 12).trans (encRootForestEnv_coord_11 tl.fe).symm
    | ⟨12, _⟩ => (hyout 13).trans (encRootForestEnv_coord_12 tl.fe).symm
    | ⟨13, _⟩ => (hyout 14).trans (encRootForestEnv_coord_13 tl.fe).symm
    | ⟨k + 14, hk⟩ => absurd hk (Nat.not_lt_of_ge (Nat.le_add_left 14 k))
  have hrf := Ops.canonical_rootForestEnvValid (s := memoryState (tmp ⟨0, by omega⟩)
    (y.toWordRAMData CorePort.core)) h hU hV (ha.sp_le_cw.trans_eq (hyout 0).symm)
  have hft := rootInitAllGenProg_framedTriple (h := h) hrf
    (wellFormed_memoryState (hpre.bounded.toWordRAMData (hpre.width_eq.trans hw).le)) rfl
  obtain ⟨⟨⟩, z, hst, ⟨_, _, hpot, hroot, hbits⟩, hout, _, _⟩ := runDetIdx hR htmp le_rfl
    (by decide) idx hpos hpre.bounded (hpre.width_eq.trans hw) (hfr.trans_eq hpre.fr_eq.symm)
    (hyout 0) hin ⟨layoutTotalBits h, V, hrf⟩ hft (fun ⟨⟩ _ ⟨_, hfe, _⟩ => hfe)
  have hym : (y.addressSpaces .core).mem = (x.addressSpaces .core).mem :=
    congrArg AddressSpace.mem (congrFun hys .core)
  have hkeep (o k : ℕ) (hhi : o + k ≤ forestBitOffOf P) :=
    (hbits o k (Or.inl hhi)).trans (congrArg (readBitsAt tl.mm.streamBase o k w) hym)
  have ord := canonical_tabOrder P
  obtain ⟨hs', ht', htr', hch'⟩ := tabs_prefix_congr_w h hU (fun o k _ _ hhi =>
    hkeep o k (hhi.trans ((ord.el_desc.trans ord.desc_sc).trans
      (Ops.canonical_descBase_le h)))) hb
  have hn1 : (canonicalTreeLayout h w 0).fe.numRoots ≤ n := ha.n1_le_n
  refine ⟨z, (hpre.seq hst).mono_bound (by nlinarith [h.two_le_n]),
    clmul_congr_of_ge_sb ha.two_le_w hcl (fun a ha' =>
      (hout a fun ⟨hge, _⟩ => Nat.not_lt_of_ge hge ha').trans (congrFun hym a)),
    hs', ht', htr', hch',
    hdesc.congr (fun o _ hhi => hkeep o _ (hhi.trans (Ops.canonical_descBase_le h))),
    fun h3 => ?_, hroot, hpot⟩
  obtain ⟨_, _, _, _, htab_bd⟩ := Ops.canonical_dfs_bit_bounds (base := 0) h hU h3
  exact (hdfs.congr fun o _ hhi => hkeep o _ (hhi.trans htab_bd)) h3

/-- Two-port `coreSig` (`Basis.exact`, `¬ReadsWidth`) initializer establishing `StaticInitPost`
and the exact `DynamicMatching.schemePMF` marginal law on the extracted leaf scheme in at most
`cInit * n` expected steps, with universal scratch count `nScr` and constant `cInit` and without
requiring zero-initialized `CorePort.core` memory or `Fits w (x.addressSpaces .core).frontier`.

`emit h tmp` is indexed by the regime proof `h` (not by `w`, and **not** parameter-free). As a
remark about the construction (the theorem statement does not bound code size), the
level-descriptor stage unrolls `depth + 1` blocks of `25` `.const` instructions encoding the
`w`-independent canonical `mkCanonicalLevelDesc` rows (giving `O(depth + 1)` emitted code size),
while the other five stages (`sampleScheme`, `clmul`, `minimap`, `3 ≤ depth`-guarded `dfs`, and
`rootInitAll`) are parameter-free. -/
theorem exists_initStaticTables_core :
    ∃ (nScr cInit : ℕ)
      (emit : ∀ {r U V n R p_min q_min p_max q_max : ℕ},
        ValidRegime U V n R p_min q_min p_max q_max → (Fin nScr → Fin r) →
        Cslib.WordRAM.AddressSpace.Code coreSig .exact r),
      ∀ {r U V n R p_min q_min p_max q_max : ℕ}
        (h : ValidRegime U V n R p_min q_min p_max q_max)
        (tmp : Fin nScr → Fin r), Function.Injective tmp →
        ¬(emit h tmp).ReadsWidth ∧
        ∀ {w : ℕ} (x : Cslib.WordRAM.AddressSpace.Data CorePort r),
          let P := canonicalSchedule h
          let sb := (canonicalTreeLayout h w 0).mm.streamBase
          U ≤ 2 ^ w → V ≤ 2 ^ w → x.Bounded w →
          CfgRep h w (x.addressSpaces .cfg) →
          (x.addressSpaces .core).width = w →
          coreWords h w ≤ (x.addressSpaces .core).frontier →
          ∃ μ : PMF (Cslib.WordRAM.AddressSpace.Data CorePort r),
            CodeExecDist w (emit h tmp) x (fun t => (x.addressSpaces t).frontier)
              ((cInit * n : ℕ) : ℝ≥0∞) μ ∧
            μ.map (fun z => extractScheme sb (schemeBitOffOf P) (schemeElemBitsOf P) w
              (leafU P) (leafN P) (z.addressSpaces .core).mem) =
              DynamicMatching.schemePMF (leafU P) (leafN P) ∧
            ∀ z ∈ μ.support,
              z.Bounded w ∧
              z.addressSpaces .cfg = x.addressSpaces .cfg ∧
              (z.addressSpaces .core).width = w ∧
              (z.addressSpaces .core).frontier = (x.addressSpaces .core).frontier ∧
              (∀ i, (∀ j, tmp j ≠ i) → z.regs i = x.regs i) ∧
              (∀ a, coreWords h w ≤ a →
                (z.addressSpaces .core).mem a = (x.addressSpaces .core).mem a) ∧
              StaticInitPost h w (extractScheme sb (schemeBitOffOf P) (schemeElemBitsOf P) w
                (leafU P) (leafN P) (z.addressSpaces .core).mem) (z.addressSpaces .core).mem := by
  classical
  obtain ⟨nS, cS, eS, hS⟩ := exists_sampleScheme_core
  obtain ⟨nT, cT, eT, hT⟩ := (((exists_clmul_core.comp exists_minimap_core).comp
    exists_desc_core).comp exists_dfs_core).comp exists_rootInit_core
  refine ⟨max nS nT, cS + cT, fun h tmp =>
    .seq (eS (tmp ∘ Fin.castLE (le_max_left _ _)))
      (eT (canonicalSchedule h) (tmp ∘ Fin.castLE (le_max_right _ _))),
    fun {r _ _ n _ _ _ _ _} h tmp htmp => ?_⟩
  obtain ⟨nwS, rS⟩ := hS _ (htmp.comp (Fin.castLE_injective (le_max_left _ _)))
  obtain ⟨nwT, rT⟩ := hT (canonicalSchedule h) _
    (htmp.comp (Fin.castLE_injective (le_max_right _ _)))
  refine ⟨nrw_seq nwS nwT, fun {w} x hU hV hx hcfg hw hfr => ?_⟩
  let P := canonicalSchedule h
  let ex (z : AddressSpace.Data CorePort r) :=
    extractScheme (canonicalTreeLayout h w 0).mm.streamBase (schemeBitOffOf P) (schemeElemBitsOf P)
      w (leafU P) (leafN P) (z.addressSpaces .core).mem
  obtain ⟨μ₁, hcd₁, hlaw₁, hsup₁⟩ := rS h x ⟨hU, hV, hx, hcfg, hw, hfr⟩
  let tmpT := tmp ∘ Fin.castLE (le_max_right nS nT)
  have hdet (y : AddressSpace.Data CorePort r) (hy : y ∈ μ₁.support) :
      ∃ z, CoreStep w (coreWords h w) tmpT (eT P tmpT) y z (cT * n) ∧
        StaticInitPost h w (ex y) (z.addressSpaces .core).mem :=
    match hsup₁ y hy with | ⟨hry, _, _, _, _, hsl⟩ => rT h rfl y hry hsl
  let f (y : AddressSpace.Data CorePort r) := if hy : y ∈ μ₁.support then (hdet y hy).choose else y
  have hcd := hcd₁.seq_const (μ₂ := fun y => PMF.pure (f y))
    (T₂ := fun _ => ((cT * n : ℕ) : ℝ≥0∞)) (B₂ := ((cT * n : ℕ) : ℝ≥0∞)) (fun y hy => by
      obtain ⟨_, hce, hfe, _⟩ := hsup₁ y hy
      dsimp only [f]
      rw [dite_eq_left hy]
      exact (hdet y hy).choose_spec.1.toDist fun
        | .cfg => (congrArg AddressSpace.frontier hce).le | .core => hfe.le) (fun _ _ => le_rfl)
  refine ⟨μ₁.bind (fun y => PMF.pure (f y)),
    hcd.mono ((Nat.cast_add _ _).symm.le.trans (Nat.cast_le.mpr (Nat.add_mul cS cT n).symm.le)),
    ?_, fun z hz => ?_⟩
  · exact ((PMF.map_comp f μ₁ ex).trans (map_congr_on_support μ₁ (ex ∘ f) ex fun y hy => by
      dsimp only [Function.comp_apply, f]
      rw [dite_eq_left hy]
      exact (hdet y hy).choose_spec.2.schemeExtracted)).trans hlaw₁
  · obtain ⟨y, hy, hzy⟩ := (PMF.mem_support_bind_iff ..).mp hz
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hzy
    obtain ⟨⟨_, _, _, _, hyw, _⟩, hce, hfe, hre, hte, _⟩ := hsup₁ y hy
    obtain ⟨hs, hpost⟩ := (hdet y hy).choose_spec
    dsimp only [f]
    rw [dite_eq_left hy]
    exact ⟨hs.bounded, hs.cfg_eq.trans hce, hs.width_eq.trans hyw, hs.fr_eq.trans hfe,
      fun i hi => (hs.regs_eq i fun j => hi (Fin.castLE _ j)).trans
        (hre i fun j => hi (Fin.castLE _ j)),
      fun a ha => (hs.tail_eq a ha).trans (hte a ha),
      Eq.mpr (congrArg (fun sc => StaticInitPost h w sc _) hpost.schemeExtracted) hpost⟩

end InitPipeline

/-- Unconditional `4 ≤ depth` witness (via `Ops.exists_validRegime_four_le_depth`, `w = 2 * L`,
`U = 2 ^ w`, `V = 2`) exercising `exists_initStaticTables_core` (including the `3 ≤ depth` DFS
lookup-table branch) and `StaticInitPost.congr_of_bits` (across a one-bit `writeBitsAt` at
`seedRegionOffOf`) over dirty (all-`1`) `CorePort.core` memory. -/
private example :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1)
      (nScr T : ℕ) (code : AddressSpace.Code coreSig .exact nScr)
      (x : AddressSpace.Data CorePort nScr) (μ : PMF (AddressSpace.Data CorePort nScr)),
      let w := 2 * L
      let P := canonicalSchedule h
      let sb := (canonicalTreeLayout h w 0).mm.streamBase
      4 ≤ P.depth ∧ ¬code.ReadsWidth ∧
      CodeExecDist w code x (fun t => (x.addressSpaces t).frontier) (T : ℝ≥0∞) μ ∧
      μ.map (fun z => extractScheme sb (schemeBitOffOf P) (schemeElemBitsOf P) w
        (leafU P) (leafN P) (z.addressSpaces .core).mem) =
        DynamicMatching.schemePMF (leafU P) (leafN P) ∧
      ∀ z ∈ μ.support,
        let sc := extractScheme sb (schemeBitOffOf P) (schemeElemBitsOf P) w
          (leafU P) (leafN P) (z.addressSpaces .core).mem
        StaticInitPost h w sc (z.addressSpaces .core).mem ∧
        StaticInitPost h w sc
          (writeBitsAt sb (seedRegionOffOf P) 1 w (z.addressSpaces .core).mem 0) := by
  obtain ⟨L, h, hL1, hd4⟩ := Ops.exists_validRegime_four_le_depth
  let w := 2 * L
  have hw2 : 2 ≤ w := by omega
  have hw_pos : 0 < w := by omega
  have hU : 2 ^ (2 * L) ≤ 2 ^ w := le_rfl
  have hV : 2 ≤ 2 ^ w :=
    (pow_one 2).symm.le.trans (Nat.pow_le_pow_right Nat.two_pos hw_pos)
  have h1 : Fits w 1 := (by decide : 1 < 2).trans_le hV
  obtain ⟨nScr, cInit, emit, hI⟩ := exists_initStaticTables_core
  obtain ⟨hnw, hrun⟩ := hI h (id : Fin nScr → Fin nScr) (fun _ _ he => he)
  let x : AddressSpace.Data CorePort nScr :=
    ⟨fun _ => 0, fun
      | .cfg => AddressSpace.ofMem w cfgWords (canonicalCfgWord h w)
      | .core => AddressSpace.ofMem w (coreWords h w) (fun _ => 1)⟩
  have hx : x.Bounded w := ⟨fun _ => fits_zero w, fun
    | .cfg => ofMem_bounded fun a _ => canonicalCfgWord_fits h hU hV a
    | .core => ofMem_bounded fun _ _ => h1⟩
  obtain ⟨μ, hcd, hlaw, hsup⟩ :=
    hrun (w := w) x hU hV hx ⟨le_rfl, fun _ hi => ite_eq_left hi⟩ rfl le_rfl
  have hseed_le : seedRegionOffOf (canonicalSchedule h) ≤
      workTmpHdrOffOf (canonicalSchedule h) := coreStreamCut_mono h (by decide : 4 ≤ 11)
  have hseed_lt : seedRegionOffOf (canonicalSchedule h) <
      forestBitOffOf (canonicalSchedule h) :=
    lt_of_le_of_lt (hseed_le.trans (Nat.le_add_right _ _))
      (workTmpHdrOffOf_add_leafHdrBits_lt_forestBitOffOf (canonicalSchedule h))
  refine ⟨L, h, nScr, cInit * 2 ^ L, emit h id, x, μ, hd4, hnw, hcd, hlaw, fun z hz => ?_⟩
  obtain ⟨_, _, _, _, _, _, hp⟩ := hsup z hz
  exact ⟨hp, StaticInitPost.congr_of_bits hU hp
    (clmul_congr_of_ge_sb hw2 hp.clmulRep fun _ ha' =>
      writeBitsAt_outside hw_pos hseed_lt _ 0 fun ⟨hge, _⟩ => Nat.not_lt_of_ge hge ha')
    (fun _ _ _ _ hhi => readBitsAt_writeBitsAt_of_disjoint hw_pos (Or.inr hhi) _ 0)
    (fun _ _ _ hlo _ => readBitsAt_writeBitsAt_of_disjoint hw_pos
      (Or.inl ((Nat.succ_le_of_lt hseed_lt).trans hlo)) _ 0)⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Init

end
