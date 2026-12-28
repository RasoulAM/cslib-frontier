/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Space
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.BitView
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Query
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontier.Tactic.StrideOmega

/-!
# Canonical 27-Region `BitLayout` over the Subconstant-Redundancy Block

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5). Packages the canonical word-and-bitstream offset schedule of `Layout.Schedule` and
`Layout.Space` as a single `27`-region `BitLayout Unit CoreRegion` (`coreLayout`) derived from
`BitLayout.ofPrefix` and one monotone cut-point table (`coreStreamCut`), avoiding hand-synced
offset lists and repeated multi-interval framing disjunctions.

For `0 < w`, `coreLayout h w base` partitions `[base * w, (base + totalSpaceWords h w) * w)` in
exact `canonicalTreeLayout` order: the two word-aligned prefix blocks `scratch` and `clmul`,
followed by `24` contiguous bitstream regions starting at
`sb = base + scratchWords P w + clmulWords P w` (`hdr` through `valStore`), and finally `guard`
holding the trailing guard bit plus `packedWords` rounding and `+ 2`-word slack (length
`packedWords (layoutTotalBits h) 1 w * w - (layoutTotalBits h - 1)`). Region `tabs` is read-only
post-initialization and includes initialization-time scratch (`elemTab`, `mmAct`, `mmBuf`,
`dfsScratch`); region `valStore` combines `rootPoolVal`, inner-node `payload`, and `leafSlots` so
slot-code decoding targets a single region.

## Main definitions

* `CoreRegion`, `CoreRegion.toFin`: the `27` canonical memory regions in layout order and their
  injective indexing into `Fin 27`.
* `coreStreamCut`: cumulative bitstream-relative cut points (in bits from `sb`) for indices
  `2 ≤ k ≤ 26`, mapping `k ≤ 2` to `0` and `k ≥ 26` to `layoutTotalBits h - 1`.
* `coreLayout`: `BitLayout Unit CoreRegion` built from `BitLayout.ofPrefix` and `coreStreamCut`.

## Main results

* `tabs_prefix_order`, `desc_in_tabs`, `valStore_subregion_le`: ordering of the static-table prefix
  offsets `[schemeBitOffOf, elemTabOffOf]` and containment of the `LevelDesc` table inside `tabs`,
  and ordering of `rootPoolValOff`, `payloadBaseOffOf`, `leafSlotsBaseOffOf`, and
  `layoutTotalBits h - 1` inside `valStore`.
* `CoreRegion.toFin_injective`, `coreStreamCut_mono`, `coreStreamCut_le_layoutTotalBits`:
  injectivity of `CoreRegion.toFin`, monotonicity of `coreStreamCut`, and its upper bound
  `layoutTotalBits h`.
* `coreLayout_span_clmul`, `coreLayout_span_stream`, `coreLayout_get_eq_of_le`: exact offset and
  length of `CoreRegion.clmul` and of every bitstream region with `2 ≤ r.toFin.val < 26`, and
  frontier independence of projecting `ofMemStore w fr mem` for `base + totalSpaceWords h w ≤ fr`.
* `readBits_core_stream`: evaluates `AddressSpace.readBits` on any projected `coreStreamCut` region
  (`k ≤ w`) as `readBitsAt` from `sb` (non-empty slices force `2 ≤ r.toFin.val < 26`).
* `coreModifies_of_stream_bits`, `coreModifies_of_scratch_stream_bits`,
  `coreModifies_of_readBitsAt`: lift flat `Memory.Modifies` on
  `[sb, sb + packedWords tot 1 w)` (optionally unioned with the scratch block
  `[base, base + scratchWords P w)`, or pure single-bit `readBitsAt` preservation when non-stream
  regions lie in `G`) into `ModifiesStore` on `coreLayout`, without requiring word boundedness.
* `readBitsAt_eq_of_coreModifies`, `readBitsAt_eq_of_coreModifies_of_fits`: recover `readBitsAt`
  equality inside one `coreStreamCut` region from `ModifiesStore` on `coreLayout` (for `k ≤ w`, and
  for arbitrary `k` when the second backing word fits in `w` bits; non-empty slices force
  `2 ≤ r.toFin.val < 26`).
* `readBitsAt_shift_base`, `minimapTablesRep_congr_w`, `chooseTabRep_congr_w`,
  `tabs_prefix_congr_w`: stream-base shift identity for `readBitsAt`, standalone two-base
  `width ≤ w` congruence for `MinimapTablesRep` and `ChooseTabRep`, and
  two-base `width ≤ w` congruence for the four static-table prefix invariants (`extractScheme`,
  `MinimapTablesRep`, `MinimapTransRep`, and `ChooseTabRep`) over
  `[schemeBitOffOf P, elemTabOffOf P)` under `U ≤ 2 ^ w`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout

open Cslib.WordRAM
open Cslib.DataStructure Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SchemeSampler
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp (mul_add_lt_mul_bound)
open Cslib.Tactic

/-- The `27` contiguous canonical regions of `[base, base + totalSpaceWords h w)` in exact
`canonicalTreeLayout` order. -/
inductive CoreRegion where
  /-- Word-aligned trinomial polynomial-evaluation scratch (`scratchWords P w` words). -/
  | scratch
  /-- Word-aligned Four-Russians carryless-multiplication table (`clmulWords P w` words). -/
  | clmul
  /-- Bitstream header: sentinel count and `1`-bit pad-cardinality flag. -/
  | hdr
  /-- Shared tables (read-only post-init; holds init scratch `elemTab`, `mmAct`, `mmBuf`,
  `dfsScratch`). -/
  | tabs
  /-- Primary per-level hash-seed region. -/
  | seeds
  /-- Alternate (global-rehash) per-level hash-seed region. -/
  | altSeeds
  /-- Per-node waiting-list region (`2 ≤ ℓ ≤ depth`). -/
  | wait
  /-- Level-2 inner-node SWAR metadata region (empty when `depth < 3`). -/
  | innerMeta
  /-- DFS-indexed level-3 subtree metadata region (empty when `depth < 3`). -/
  | sub3
  /-- Leaf subset-index slice when `depth < 3` (empty when `3 ≤ depth`). -/
  | leafSub2
  /-- Per-leaf spillover header array. -/
  | leafSpill
  /-- Temporary minimap spillover-header scratch slot. -/
  | tmpHdr
  /-- Path descriptor stack (`depth + 1` entries). -/
  | path
  /-- Primary radix-sort workspace array. -/
  | workRadixArr
  /-- Auxiliary radix-sort ping-pong workspace array. -/
  | workRadixTmp
  /-- Radix-sort histogram counter workspace array. -/
  | workRadixCnt
  /-- Packed subtree-item workspace buffer. -/
  | items
  /-- Workspace bucket-count array (also reused for Pass-2 `next` pointers). -/
  | bucketCnt
  /-- Root-bucket prefix-sum workspace array. -/
  | rootPref
  /-- Temporary root bridge-router seed buffer. -/
  | bridgeSeed
  /-- Per-root-bucket overflow-count array (also reused for Pass-2 `prev` pointers). -/
  | rootOverflowCnt
  /-- Root overflow-slot buffer (also reused for the external strict-ancestor slot table). -/
  | rootOverflowSlots
  /-- Global-rehash root-key scratch array (also reused for the Pass-2 `done` bitmap). -/
  | rKeys
  /-- Level-1 root-forest headers, B+-tree slices, local keys, and local quotients. -/
  | rootMeta
  /-- Shared level-1 root-pool directory. -/
  | rootPoolDir
  /-- Combined value store: `rootPoolVal ++ payload ++ leafSlots`. -/
  | valStore
  /-- Trailing `1`-bit guard plus `packedWords` rounding and `+ 2`-word slack. -/
  | guard
  deriving DecidableEq, Repr

/-- Layout-order index of a `CoreRegion` in `Fin 27`. -/
@[expose] def CoreRegion.toFin : CoreRegion → Fin 27
  | .scratch => 0 | .clmul => 1 | .hdr => 2 | .tabs => 3 | .seeds => 4 | .altSeeds => 5
  | .wait => 6 | .innerMeta => 7 | .sub3 => 8 | .leafSub2 => 9 | .leafSpill => 10
  | .tmpHdr => 11 | .path => 12 | .workRadixArr => 13 | .workRadixTmp => 14
  | .workRadixCnt => 15 | .items => 16 | .bucketCnt => 17 | .rootPref => 18
  | .bridgeSeed => 19 | .rootOverflowCnt => 20 | .rootOverflowSlots => 21 | .rKeys => 22
  | .rootMeta => 23 | .rootPoolDir => 24 | .valStore => 25 | .guard => 26

private def CoreRegion.ofFin (i : Fin 27) : CoreRegion :=
  match i.val with
  | 0 => .scratch | 1 => .clmul | 2 => .hdr | 3 => .tabs | 4 => .seeds | 5 => .altSeeds
  | 6 => .wait | 7 => .innerMeta | 8 => .sub3 | 9 => .leafSub2 | 10 => .leafSpill
  | 11 => .tmpHdr | 12 => .path | 13 => .workRadixArr | 14 => .workRadixTmp
  | 15 => .workRadixCnt | 16 => .items | 17 => .bucketCnt | 18 => .rootPref
  | 19 => .bridgeSeed | 20 => .rootOverflowCnt | 21 => .rootOverflowSlots | 22 => .rKeys
  | 23 => .rootMeta | 24 => .rootPoolDir | 25 => .valStore | _ => .guard

/-- `CoreRegion.toFin` is injective. -/
theorem CoreRegion.toFin_injective {i j : CoreRegion} (h : i.toFin = j.toFin) : i = j := by
  have hinv (r : CoreRegion) : CoreRegion.ofFin r.toFin = r := by cases r <;> rfl
  rw [← hinv i, ← hinv j, h]

section

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Cumulative bitstream-relative cut points (in bits from `streamBase`) for `CoreRegion` indices
`2 ≤ k ≤ 26`, mapping `k ≤ 2` to `0` and `k ≥ 26` to `layoutTotalBits h - 1` (immediately before
the trailing guard bit). -/
@[expose] def coreStreamCut (h : ValidRegime U V n R p_min q_min p_max q_max) (k : ℕ) : ℕ :=
  let P := canonicalSchedule h
  let fe := canonicalRootForestEnv h 0 0 (forestBitOffOf P)
  match k with
  | 0 | 1 | 2 => 0
  | 3 => schemeBitOffOf P | 4 => seedRegionOffOf P
  | 5 => altSeedRegionOffOf P | 6 => waitRegionOffOf P
  | 7 => metaRegionOffOf P | 8 => sub3BaseOffOf P
  | 9 => leafSub2BaseOffOf P | 10 => leafSpillHdrBaseOffOf P
  | 11 => workTmpHdrOffOf P | 12 => workPathOffOf P
  | 13 => workRadixArrOffOf P | 14 => workRadixTmpOffOf P
  | 15 => workRadixCntOffOf P | 16 => workSubtreeItemsOffOf P
  | 17 => workBucketCntOffOf P | 18 => workRootPrefOffOf P
  | 19 => workBridgeSeedOffOf P | 20 => workRootOverflowCntOffOf P
  | 21 => workRootOverflowSlotsOffOf P | 22 => workRKeysOffOf P
  | 23 => forestBitOffOf P | 24 => rootPoolOff fe
  | 25 => rootPoolValOff fe | _ => layoutTotalBits h - 1

/-- Ordering of the static-table prefix offsets inside `CoreRegion.tabs` from `schemeBitOffOf`
through `elemTabOffOf`. -/
theorem tabs_prefix_order (P : TreeSchedule) :
    schemeBitOffOf P ≤ mmTabBitOffOf P ∧
      mmTabBitOffOf P ≤ mmLookupEndOff (canonicalMinimapEnv P 0 0) ∧
      mmLookupEndOff (canonicalMinimapEnv P 0 0) ≤ chooseTabOffOf P ∧
      chooseTabOffOf P ≤ elemTabOffOf P := by
  refine ⟨Nat.le_add_right _ _, ?_, ?_, Nat.le_add_right _ _⟩
  · dsimp only [mmLookupEndOff, mmSubTabOff, canonicalMinimapEnv]
    omega
  · dsimp only [chooseTabOffOf, mmTablesEndOff, mmRelocOff, mmTransMetaOff]
    omega

/-- The `LevelDesc` table lies completely inside `CoreRegion.tabs`
(`[schemeBitOffOf P, seedRegionOffOf P)`). -/
theorem desc_in_tabs (P : TreeSchedule) :
    schemeBitOffOf P ≤ descBaseOffOf P ∧
      descBaseOffOf P + (P.depth + 1) * (24 * descFieldBits P) ≤ seedRegionOffOf P := by
  obtain ⟨c0, c1, c2, c3⟩ := tabs_prefix_order P
  refine ⟨?_, (Nat.le_add_right (dfsScratchOffOf P) _).trans (Nat.le_add_right (dfsTabOffOf P) _)⟩
  calc schemeBitOffOf P
      ≤ elemTabOffOf P := c0.trans (c1.trans (c2.trans c3))
    _ ≤ mmActOffOf P := Nat.le_add_right _ _
    _ ≤ mmBufOffOf P := Nat.le_add_right _ _
    _ ≤ descBaseOffOf P := Nat.le_add_right _ _

/-- Ordering of the three sub-regions (`rootPoolVal`, `payload`, `leafSlots`) inside
`CoreRegion.valStore`, stopping before the trailing guard bit at `layoutTotalBits h - 1`. -/
theorem valStore_subregion_le (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let fe := canonicalRootForestEnv h 0 0 (forestBitOffOf (canonicalSchedule h))
    rootPoolValOff fe ≤ payloadBaseOffOf h ∧
      payloadBaseOffOf h ≤ leafSlotsBaseOffOf h ∧
      leafSlotsBaseOffOf h ≤ layoutTotalBits h - 1 := by
  intro fe
  obtain ⟨-, -, -, -, -, hvp_eq, -⟩ := rootOff_le fe
  refine ⟨(Nat.le_add_right _ _).trans_eq hvp_eq,
    (Nat.le_add_right (payloadBaseOffOf h) _).trans (Nat.le_add_right _ _), ?_⟩
  dsimp only [layoutTotalBits]
  rw [Nat.add_sub_cancel]
  exact Nat.le_add_right _ _

private theorem coreStreamCut_step (h : ValidRegime U V n R p_min q_min p_max q_max) :
    ∀ k, coreStreamCut h k ≤ coreStreamCut h (k + 1)
  | 0 | 1 => Nat.le_refl _
  | 2 => Nat.zero_le _
  | 3 => by
    obtain ⟨h1, h2⟩ := desc_in_tabs (canonicalSchedule h)
    exact h1.trans ((Nat.le_add_right _ _).trans h2)
  | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 24 =>
    Nat.le_add_right _ _
  | 23 => by
    obtain ⟨h1, h2, h3, h4, -⟩ :=
      rootOff_le (canonicalRootForestEnv h 0 0 (forestBitOffOf (canonicalSchedule h)))
    exact h1.trans (h2.trans (h3.trans h4))
  | 25 => by
    obtain ⟨h1, h2, h3⟩ := valStore_subregion_le h
    exact h1.trans (h2.trans h3)
  | _ + 26 => Nat.le_refl _

/-- `coreStreamCut h` is monotone in the region index. -/
theorem coreStreamCut_mono (h : ValidRegime U V n R p_min q_min p_max q_max)
    {i j : ℕ} (hij : i ≤ j) : coreStreamCut h i ≤ coreStreamCut h j :=
  monotone_nat_of_le_succ (coreStreamCut_step h) hij

/-- Every `coreStreamCut h` point is at most `layoutTotalBits h`. -/
theorem coreStreamCut_le_layoutTotalBits (h : ValidRegime U V n R p_min q_min p_max q_max)
    (k : ℕ) : coreStreamCut h k ≤ layoutTotalBits h :=
  (coreStreamCut_mono h (Nat.le_add_right k 26)).trans (Nat.sub_le _ 1)

private abbrev coreLens (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (i : Fin 27) : ℕ :=
  let P := canonicalSchedule h
  if i.val = 0 then scratchWords P w * w
  else if i.val = 1 then clmulWords P w * w
  else if i.val = 26 then packedWords (layoutTotalBits h) 1 w * w - (layoutTotalBits h - 1)
  else coreStreamCut h (i.val + 1) - coreStreamCut h i.val

/-- Canonical `27`-region `BitLayout` partitioning `[base * w, (base + totalSpaceWords h w) * w)`
for `0 < w` in exact `canonicalTreeLayout` order via `BitLayout.ofPrefix` (at `w = 0`, projecting
`ofMemStore 0 fr mem` truncates every region to frontier `0`). -/
@[expose] def coreLayout (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ) :
    BitLayout Unit CoreRegion :=
  let P := canonicalSchedule h
  let pref := BitLayout.ofPrefix () (base * w) fun i : Fin 27 =>
    if i.val = 0 then scratchWords P w * w
    else if i.val = 1 then clmulWords P w * w
    else if i.val = 26 then packedWords (layoutTotalBits h) 1 w * w - (layoutTotalBits h - 1)
    else coreStreamCut h (i.val + 1) - coreStreamCut h i.val
  { span := fun r => pref.span r.toFin
    disjoint := fun i j hij hp => by
      exact pref.disjoint i.toFin j.toFin (fun he => hij (CoreRegion.toFin_injective he)) hp }

private theorem coreLayout_off_eq (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ) :
    ∀ k, 2 ≤ k → ∀ (hk : k < 27),
      ((BitLayout.ofPrefix () (base * w) (coreLens h w)).span ⟨k, hk⟩).off =
        (base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w) * w +
          coreStreamCut h k := by
  intro k
  induction k with
  | zero =>
    intro hk2
    exact absurd hk2 (by decide)
  | succ k ih =>
    intro hk2 hk
    rcases Nat.eq_or_lt_of_le hk2 with heq | hgt
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [BitLayout.ofPrefix_off_succ () (base * w) (coreLens h w) hk,
        BitLayout.ofPrefix_off_succ () (base * w) (coreLens h w) (by decide : 0 + 1 < 27)]
      simp only [BitLayout.ofPrefix, coreLens, coreStreamCut, List.take_zero, List.sum_nil,
        Nat.add_zero, Nat.one_ne_zero, ↓reduceIte, Nat.add_mul]
    · have h0 : k ≠ 0 := by omega
      have h1 : k ≠ 1 := by omega
      have h26 : k ≠ 26 := by omega
      rw [BitLayout.ofPrefix_off_succ () (base * w) (coreLens h w) hk,
        ih (by omega) (Nat.lt_of_succ_lt hk)]
      simp only [coreLens]
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h26, Nat.add_assoc,
        Nat.add_sub_of_le (coreStreamCut_step h k)]

/-- `CoreRegion.clmul` starts at `(base + scratchWords P w) * w` with length
`clmulWords P w * w`. -/
theorem coreLayout_span_clmul (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ) :
    let P := canonicalSchedule h
    ((coreLayout h w base).span .clmul).off = (base + scratchWords P w) * w ∧
      ((coreLayout h w base).span .clmul).len = clmulWords P w * w := by
  refine ⟨?_, rfl⟩
  change ((BitLayout.ofPrefix () (base * w) (coreLens h w)).span ⟨0 + 1, by decide⟩).off = _
  rw [BitLayout.ofPrefix_off_succ () (base * w) (coreLens h w) (by decide : 0 + 1 < 27)]
  simp only [BitLayout.ofPrefix, coreLens, List.take_zero, List.sum_nil, Nat.add_zero,
    ↓reduceIte, Nat.add_mul]

/-- Every bitstream region `r` strictly before `guard` (`2 ≤ r.toFin.val < 26`) starts at
`sb * w + coreStreamCut h r.toFin.val` with length
`coreStreamCut h (r.toFin.val + 1) - coreStreamCut h r.toFin.val`. -/
theorem coreLayout_span_stream (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ)
    {r : CoreRegion} (h2 : 2 ≤ r.toFin.val) (h26 : r.toFin.val < 26) :
    let P := canonicalSchedule h
    let sb := base + scratchWords P w + clmulWords P w
    ((coreLayout h w base).span r).off = sb * w + coreStreamCut h r.toFin.val ∧
      ((coreLayout h w base).span r).len =
        coreStreamCut h (r.toFin.val + 1) - coreStreamCut h r.toFin.val := by
  have h0 : r.toFin.val ≠ 0 := by omega
  have h1 : r.toFin.val ≠ 1 := by omega
  have hne : r.toFin.val ≠ 26 := Nat.ne_of_lt h26
  refine ⟨coreLayout_off_eq h w base r.toFin.val h2 r.toFin.isLt, ?_⟩
  simp only [coreLayout, BitLayout.ofPrefix]
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right hne]

private theorem core_stream_bounds_of_lt (h : ValidRegime U V n R p_min q_min p_max q_max)
    {r : CoreRegion} (hlt : coreStreamCut h r.toFin.val < coreStreamCut h (r.toFin.val + 1)) :
    2 ≤ r.toFin.val ∧ r.toFin.val < 26 := by
  cases r <;> first | exact ⟨by decide, by decide⟩ | exact (Nat.lt_irrefl _ hlt).elim

private theorem mod_two_pow_bit (x : ℕ) {b w : ℕ} (hb : b < w) :
    ((x % 2 ^ w) >>> b) &&& 1 = (x >>> b) &&& 1 := by
  rw [Nat.shiftRight_and_one, Nat.shiftRight_and_one, Nat.testBit_mod_two_pow,
    decide_eq_true hb, Bool.true_and]

/-- Lift a flat `Memory.Modifies` bound on `[sb, sb + packedWords tot 1 w)` and single-bit
`readBitsAt` preservation outside the bitstream-region bits of `G` into
`ModifiesStore ⟨G.bits, ∅⟩` on `(coreLayout h w base).get (ofMemStore w fr ·)`. No word-fit premise
on `s'` is needed because `toBits` slices read only the low `w` bits of each cell and are always
bounded; non-empty intervals `[a, b)` in the callback force `2 ≤ r.toFin.val < 26`. -/
theorem coreModifies_of_stream_bits {w fr base tot : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (G : StoreFootprint CoreRegion)
    {s s' : Memory.State}
    (hmod : Memory.Modifies
      (Set.Ico (base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w)
        (base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w +
          packedWords tot 1 w)) s s')
    (hfr : fr ≤ s.frontier)
    (hbits : ∀ o < packedWords tot 1 w * w,
      (∀ (r : CoreRegion) {a b : ℕ},
        coreStreamCut h r.toFin.val ≤ a → b ≤ coreStreamCut h (r.toFin.val + 1) →
        (∀ j, a ≤ coreStreamCut h r.toFin.val + j →
          coreStreamCut h r.toFin.val + j < b → j ∈ G.bits r) →
        o + 1 ≤ a ∨ b ≤ o) →
      readBitsAt (base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w)
        o 1 w s'.mem =
      readBitsAt (base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w)
        o 1 w s.mem) :
    ModifiesStore ⟨G.bits, ∅⟩
      ((coreLayout h w base).get (ofMemStore w fr s.mem))
      ((coreLayout h w base).get (ofMemStore w fr s'.mem)) := by
  let L := coreLayout h w base
  let mask (m : ℕ → ℕ) (a : ℕ) := m a % 2 ^ w
  have hget (m : ℕ → ℕ) :
      (coreLayout h w base).get (ofMemStore w fr (mask m)) =
        (coreLayout h w base).get (ofMemStore w fr m) := by
    have htb : (Cslib.WordRAM.AddressSpace.ofMem w fr (mask m)).toBits =
        (Cslib.WordRAM.AddressSpace.ofMem w fr m).toBits := by
      refine Cslib.WordRAM.AddressSpace.ext rfl rfl (funext fun i => ?_)
      by_cases hi : i < fr * w
      · have hw : 0 < w := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hi)
        have ha : i / w < fr := by stride_omega
        simp only [Cslib.WordRAM.AddressSpace.toBits, Cslib.WordRAM.AddressSpace.ofMem, mask,
          hi, ha, ↓reduceIte, mod_two_pow_bit _ (Nat.mod_lt i hw)]
      · simp only [Cslib.WordRAM.AddressSpace.toBits, Cslib.WordRAM.AddressSpace.ofMem,
          hi, ↓reduceIte]
    funext r
    dsimp only [BitLayout.get, BitSpan.get, ofMemStore]
    rw [htb]
  rw [← hget s.mem, ← hget s'.mem]
  refine L.modifies_get (F := L.lift G) ?_ (fun _ => Set.notMem_empty _) (fun _ _ _ hi => hi)
  refine ModifiesStore.of_memory_modifies_bits
    (s := ⟨mask s.mem, s.frontier⟩) (s' := ⟨mask s'.mem, s'.frontier⟩)
    ⟨hmod.1, fun a ha haS => congrArg (· % 2 ^ w) (hmod.2 a ha haS)⟩ hfr
    (fun _ _ _ => Nat.mod_lt _ (Nat.two_pow_pos w)) fun o ho hout => ?_
  have hw : 0 < w := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt ho)
  have hr1 (m : ℕ → ℕ) (sb : ℕ) :
      readBitSlice sb (o / w) (o % w) 1 w (mask m) =
        readBitSlice sb (o / w) (o % w) 1 w m := by
    have hlt := Nat.mod_lt o hw
    have hk0 : min 1 (w - o % w) = 1 := Nat.min_eq_left (by omega)
    simp only [readBitSlice, hk0, Nat.sub_self, Nat.pow_zero, Nat.pow_one, Nat.and_zero,
      Nat.zero_shiftLeft, Nat.xor_zero, mask, show 2 - 1 = 1 from rfl, mod_two_pow_bit _ hlt]
  dsimp only
  rw [hr1 s'.mem, hr1 s.mem]
  refine hbits o ho fun r {a b} ha hb hm =>
    (Nat.lt_or_ge o a).imp_right fun h0 => Nat.le_of_not_lt fun h1 => ?_
  have hlo : coreStreamCut h r.toFin.val ≤ o := ha.trans h0
  have hhi : o < coreStreamCut h (r.toFin.val + 1) := h1.trans_le hb
  have he := Nat.add_sub_of_le hlo
  obtain ⟨h2, h26⟩ := core_stream_bounds_of_lt h (hlo.trans_lt hhi)
  obtain ⟨hoff, hlen⟩ := coreLayout_span_stream h w base h2 h26
  refine hout ⟨r, o - coreStreamCut h r.toFin.val, rfl, ?_,
    hm _ (h0.trans (Nat.le_of_eq he.symm)) (Nat.lt_of_le_of_lt (Nat.le_of_eq he) h1), ?_⟩
  · rw [show (L.span r).len = _ from hlen]
    omega
  · rw [show (L.span r).off = _ from hoff, Nat.add_assoc _ (coreStreamCut h r.toFin.val), he]

/-- Lift a scratch-plus-bitstream `Memory.Modifies` bound and single-bit bitstream preservation into
`ModifiesStore ⟨G.bits, ∅⟩` on `coreLayout`, dropping `.clmul` and `.guard`. -/
theorem coreModifies_of_scratch_stream_bits {w fr base tot : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (G : StoreFootprint CoreRegion)
    {s s' : Memory.State} (hscr : ∀ j, j ∈ G.bits .scratch)
    (hmod : Memory.Modifies (Set.Ico base (base + scratchWords (canonicalSchedule h) w) ∪
      Set.Ico (base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w)
        (base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w +
          packedWords tot 1 w)) s s')
    (hfr : fr ≤ s.frontier)
    (hbits : ∀ o < packedWords tot 1 w * w,
      (∀ (r : CoreRegion) {a b : ℕ}, coreStreamCut h r.toFin.val ≤ a →
        b ≤ coreStreamCut h (r.toFin.val + 1) →
        (∀ j, a ≤ coreStreamCut h r.toFin.val + j →
          coreStreamCut h r.toFin.val + j < b → j ∈ G.bits r) → o + 1 ≤ a ∨ b ≤ o) →
      readBitsAt (base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w)
        o 1 w s'.mem =
      readBitsAt (base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w)
        o 1 w s.mem) :
    ModifiesStore ⟨G.bits, ∅⟩ ((coreLayout h w base).get (ofMemStore w fr s.mem))
      ((coreLayout h w base).get (ofMemStore w fr s'.mem)) := by
  let P := canonicalSchedule h
  let L := coreLayout h w base
  let mMid (a : ℕ) := if base ≤ a ∧ a < base + scratchWords P w then s'.mem a else s.mem a
  have h1 : ModifiesStore ⟨G.bits, ∅⟩
      (L.get (ofMemStore w fr s.mem)) (L.get (ofMemStore w fr mMid)) :=
    L.modifies_get_of_bits G fun k j hj hp hjG => by
      have hw : 0 < w := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hp)
      set p := (L.span k).off + j
      have hlt := Nat.mod_lt p hw
      have hdm : p / w * w + p % w = p := by rw [Nat.mul_comm, Nat.div_add_mod]
      have hnot : ¬ (base ≤ p / w ∧ p / w < base + scratchWords P w) := fun ⟨hlo, hhi⟩ => by
        refine Set.disjoint_left.mp (L.disjoint .scratch k (fun he => hjG (he ▸ hscr j)) rfl) ?_
          ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj _⟩
        have hoff : (L.span .scratch).off = base * w := by
          simp only [L, coreLayout, BitLayout.ofPrefix, CoreRegion.toFin, Fin.val_zero,
            List.take_zero, List.sum_nil, Nat.add_zero]
        have hm1 := Nat.mul_le_mul_right w hlo
        have hm2 : (p / w + 1) * w ≤ (base + scratchWords P w) * w :=
          Nat.mul_le_mul_right w hhi
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul] at hm2
        change (L.span .scratch).off ≤ p ∧ p < (L.span .scratch).off + scratchWords P w * w
        omega
      have hp_eq : p = (0 + p / w) * w + p % w := by rw [Nat.zero_add, hdm]
      have hfr_p : (0 + p / w) * w + p % w + 1 ≤ fr * w := by omega
      rw [hp_eq, readBits_ofMem_eq_readBitSlice mMid hlt hw hfr_p,
        readBits_ofMem_eq_readBitSlice s.mem hlt hw hfr_p]
      dsimp only [readBitSlice]
      rw [Nat.min_eq_left (by omega : 1 ≤ w - p % w), Nat.sub_self 1, Nat.pow_zero, Nat.sub_self 1,
        Nat.and_zero, Nat.and_zero, Nat.zero_shiftLeft, Nat.xor_zero, Nat.xor_zero, Nat.zero_add,
        show mMid (p / w) = s.mem (p / w) from ite_eq_right hnot]
  have hmid : Memory.Modifies (Set.Ico (base + scratchWords P w + clmulWords P w)
      (base + scratchWords P w + clmulWords P w + packedWords tot 1 w)) ⟨mMid, s.frontier⟩ s' :=
    ⟨hmod.1, fun a ha haS => if hsc : base ≤ a ∧ a < base + scratchWords P w
      then (ite_eq_left hsc).symm
      else (hmod.2 a ha fun hu => hu.elim hsc haS).trans (ite_eq_right hsc).symm⟩
  exact h1.trans (coreModifies_of_stream_bits h G hmid hfr fun o ho hout =>
    (hbits o ho hout).trans (readBitsAt_congr_ge fun a ha =>
      (ite_eq_right fun hsc : base ≤ a ∧ a < base + scratchWords P w =>
        Nat.not_le.mpr (hsc.2.trans_le (Nat.le_add_right _ _)) ha).symm))

/-- Reading `k ≤ w` bits inside a projected `coreStreamCut` region `r` recovers `readBitsAt` from
`sb` whenever `base + totalSpaceWords h w ≤ fr`. Non-empty (`0 < k`) slices force
`2 ≤ r.toFin.val < 26` (`.scratch`, `.clmul`, and `.guard` have empty `coreStreamCut` intervals and
only permit `k = 0`). -/
theorem readBits_core_stream {w fr base off k : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {r : CoreRegion} (hkw : k ≤ w)
    (hhi : coreStreamCut h r.toFin.val + off + k ≤ coreStreamCut h (r.toFin.val + 1))
    (hfr : base + totalSpaceWords h w ≤ fr) (mem : ℕ → ℕ) :
    let P := canonicalSchedule h
    let sb := base + scratchWords P w + clmulWords P w
    ((coreLayout h w base).get (ofMemStore w fr mem) r).readBits off k =
      readBitsAt sb (coreStreamCut h r.toFin.val + off) k w mem := by
  intro P sb
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (Nat.lt_one_iff.mp (Nat.ofBits_lt_two_pow _)).trans
      (Nat.lt_one_iff.mp (readBitsAt_lt _ _ 0 _ _)).symm
  · have hw : 0 < w := lt_of_lt_of_le hk hkw
    obtain ⟨h2, h26⟩ := core_stream_bounds_of_lt (r := r) h (by omega)
    obtain ⟨hoff, hlen⟩ := coreLayout_span_stream h w base h2 h26
    change ((coreLayout h w base).span r).off = sb * w + coreStreamCut h r.toFin.val at hoff
    set g := coreStreamCut h r.toFin.val + off
    have hpos : (sb + g / w) * w + g % w = sb * w + g := by
      rw [Nat.add_mul, Nat.add_assoc, Nat.mul_comm (g / w) w, Nat.div_add_mod]
    have htot : g + k ≤ layoutTotalBits h := hhi.trans (coreStreamCut_le_layoutTotalBits h _)
    have hpw : layoutTotalBits h ≤ packedWords (layoutTotalBits h) 1 w * w := by
      have hm := mul_le_w_mul_packedWords (layoutTotalBits h) 1 w hw
      rw [Nat.mul_one, Nat.mul_comm w] at hm
      exact hm
    have hsb_fr : sb + packedWords (layoutTotalBits h) 1 w ≤ fr := by
      dsimp only [sb, P, totalSpaceWords] at hfr ⊢
      omega
    have hfrw : (sb + packedWords (layoutTotalBits h) 1 w) * w ≤ fr * w := by stride_omega
    rw [Nat.add_mul] at hfrw
    rw [BitLayout.get, BitSpan.readBits_get ((coreLayout h w base).span r) _ (off := off) (k := k)
      (by omega), hoff, Nat.add_assoc,
      show sb * w + (coreStreamCut h r.toFin.val + off) = (sb + g / w) * w + g % w from hpos.symm]
    exact readBits_ofMem_eq_readBitSlice mem (Nat.mod_lt g hw) hkw (by omega)

/-- Lift pure single-bit `readBitsAt` preservation on every bitstream region
(`2 ≤ r.toFin.val < 26`) outside `G` into `ModifiesStore ⟨G.bits, ∅⟩` on `coreLayout`, assuming
`G` covers `scratch`, `clmul`, and `guard` (no `Memory.Modifies` or `Fits w` required). -/
theorem coreModifies_of_readBitsAt {w fr base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (G : StoreFootprint CoreRegion)
    {mem mem' : ℕ → ℕ}
    (hnon : ∀ (r : CoreRegion) (j : ℕ), r.toFin.val < 2 ∨ r.toFin.val = 26 → j ∈ G.bits r)
    (hbits : ∀ (r : CoreRegion) (j : ℕ), 2 ≤ r.toFin.val → r.toFin.val < 26 →
      coreStreamCut h r.toFin.val + j < coreStreamCut h (r.toFin.val + 1) →
      j ∉ G.bits r →
      readBitsAt
        (base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w)
        (coreStreamCut h r.toFin.val + j) 1 w mem' =
      readBitsAt
        (base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w)
        (coreStreamCut h r.toFin.val + j) 1 w mem) :
    ModifiesStore ⟨G.bits, ∅⟩
      ((coreLayout h w base).get (ofMemStore w fr mem))
      ((coreLayout h w base).get (ofMemStore w fr mem')) := by
  refine (coreLayout h w base).modifies_get_of_bits G fun r j hj hfr hout => ?_
  by_cases h2 : 2 ≤ r.toFin.val
  · by_cases h26 : r.toFin.val < 26
    · have hw : 0 < w := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hfr)
      let sb := base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w
      obtain ⟨hoff, hlen⟩ := coreLayout_span_stream h w base h2 h26
      change ((coreLayout h w base).span r).off = sb * w + coreStreamCut h r.toFin.val at hoff
      set g := coreStreamCut h r.toFin.val + j
      have hpos : (sb + g / w) * w + g % w = ((coreLayout h w base).span r).off + j := by
        rw [Nat.add_mul, Nat.add_assoc, Nat.mul_comm (g / w) w, Nat.div_add_mod, hoff]
        omega
      have hfr' : (sb + g / w) * w + g % w + 1 ≤ fr * w := by omega
      rw [← hpos, readBits_ofMem_eq_readBitSlice mem' (Nat.mod_lt g hw) hw hfr',
        readBits_ofMem_eq_readBitSlice mem (Nat.mod_lt g hw) hw hfr']
      exact hbits r j h2 h26 (by omega) hout
    · have hlt := r.toFin.isLt
      exact (hout (hnon r j (Or.inr (by omega)))).elim
  · exact (hout (hnon r j (Or.inl (by omega)))).elim

private theorem core_slice_bounds {w fr base tot off k : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) {F : StoreFootprint CoreRegion}
    {r : CoreRegion} (hw : 0 < w) (hk : 0 < k)
    (hlo : coreStreamCut h r.toFin.val ≤ off)
    (hhi : off + k ≤ coreStreamCut h (r.toFin.val + 1))
    (htot : off + k ≤ tot)
    (hfr : base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w +
      packedWords tot 1 w ≤ fr)
    (hout : ∀ j < k, off + j - coreStreamCut h r.toFin.val ∉ F.bits r) :
    let sb := base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w
    ((coreLayout h w base).span r).off ≤ (sb + off / w) * w + off % w ∧
      (sb + off / w) * w + off % w + k ≤
        ((coreLayout h w base).span r).off + ((coreLayout h w base).span r).len ∧
      (sb + off / w) * w + off % w + k ≤ fr * w ∧
      ∀ j < k, (sb + off / w) * w + off % w + j - ((coreLayout h w base).span r).off ∉ F.bits r :=
    by
  intro sb
  obtain ⟨h2, h26⟩ := core_stream_bounds_of_lt (r := r) h (by omega)
  obtain ⟨hoff, hlen⟩ := coreLayout_span_stream h w base h2 h26
  change ((coreLayout h w base).span r).off = sb * w + coreStreamCut h r.toFin.val at hoff
  have hpos : (sb + off / w) * w + off % w = sb * w + off := by
    rw [Nat.add_mul, Nat.add_assoc, Nat.mul_comm (off / w) w, Nat.div_add_mod]
  have hpw : tot ≤ packedWords tot 1 w * w := by
    have hm := mul_le_w_mul_packedWords tot 1 w hw
    rw [Nat.mul_one, Nat.mul_comm w] at hm
    exact hm
  have hfr' : sb + packedWords tot 1 w ≤ fr := hfr
  have hfrw : (sb + packedWords tot 1 w) * w ≤ fr * w := by stride_omega
  rw [Nat.add_mul] at hfrw
  refine ⟨by omega, by omega, by omega, fun j hj => ?_⟩
  rw [show (sb + off / w) * w + off % w + j - ((coreLayout h w base).span r).off =
    off + j - coreStreamCut h r.toFin.val by omega]
  exact hout j hj

/-- Recover equality of a `k ≤ w` `readBitsAt` slice inside a single `coreStreamCut` region `r`
from `ModifiesStore` on `coreLayout`, given a `packedWords tot 1 w` frontier covering `off + k`.
Non-empty (`0 < k`) slices require `2 ≤ r.toFin.val < 26` (`.scratch`, `.clmul`, and `.guard` have
empty `coreStreamCut` intervals and only permit `k = 0`). -/
theorem readBitsAt_eq_of_coreModifies {w fr base tot off k : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {F : StoreFootprint CoreRegion} {mem mem' : ℕ → ℕ} (r : CoreRegion)
    (hmod : ModifiesStore F
      ((coreLayout h w base).get (ofMemStore w fr mem))
      ((coreLayout h w base).get (ofMemStore w fr mem')))
    (hkw : k ≤ w)
    (hlo : coreStreamCut h r.toFin.val ≤ off)
    (hhi : off + k ≤ coreStreamCut h (r.toFin.val + 1))
    (htot : off + k ≤ tot)
    (hfr : base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w +
      packedWords tot 1 w ≤ fr)
    (hout : ∀ j < k, off + j - coreStreamCut h r.toFin.val ∉ F.bits r) :
    let sb := base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w
    readBitsAt sb off k w mem' = readBitsAt sb off k w mem := by
  intro sb
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (Nat.lt_one_iff.mp (readBitsAt_lt _ _ 0 _ _)).trans
      (Nat.lt_one_iff.mp (readBitsAt_lt _ _ 0 _ _)).symm
  · have hw : 0 < w := lt_of_lt_of_le hk hkw
    obtain ⟨hlo', hhi', hfr', hout'⟩ :=
      core_slice_bounds h hw hk hlo hhi htot hfr hout
    exact (coreLayout h w base).readBitSlice_eq_of_modifies (base := sb) (wOff := off / w) r hmod
      (Nat.mod_lt off hw) hkw hlo' hhi' hfr' hout'

/-- Recover equality of an arbitrary-width `readBitsAt` slice inside a single `coreStreamCut`
region `r` from `ModifiesStore` on `coreLayout` when the second backing word fits in `w` bits in
both memories. Non-empty (`0 < k`) slices require `2 ≤ r.toFin.val < 26` (`.scratch`, `.clmul`, and
`.guard` have empty `coreStreamCut` intervals and only permit `k = 0`). -/
theorem readBitsAt_eq_of_coreModifies_of_fits {w fr base tot off k : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {F : StoreFootprint CoreRegion} {mem mem' : ℕ → ℕ} (r : CoreRegion)
    (hmod : ModifiesStore F
      ((coreLayout h w base).get (ofMemStore w fr mem))
      ((coreLayout h w base).get (ofMemStore w fr mem')))
    (hfit : Fits w (mem (base + scratchWords (canonicalSchedule h) w +
      clmulWords (canonicalSchedule h) w + off / w + 1)))
    (hfit' : Fits w (mem' (base + scratchWords (canonicalSchedule h) w +
      clmulWords (canonicalSchedule h) w + off / w + 1)))
    (hlo : coreStreamCut h r.toFin.val ≤ off)
    (hhi : off + k ≤ coreStreamCut h (r.toFin.val + 1))
    (htot : off + k ≤ tot)
    (hfr : base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w +
      packedWords tot 1 w ≤ fr)
    (hout : ∀ j < k, off + j - coreStreamCut h r.toFin.val ∉ F.bits r) :
    let sb := base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w
    readBitsAt sb off k w mem' = readBitsAt sb off k w mem := by
  intro sb
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (Nat.lt_one_iff.mp (readBitsAt_lt _ _ 0 _ _)).trans
      (Nat.lt_one_iff.mp (readBitsAt_lt _ _ 0 _ _)).symm
  · rcases Nat.eq_zero_or_pos w with rfl | hw
    · have hz (m : ℕ → ℕ) (hf : Fits 0 (m (sb + off / 0 + 1))) :
          readBitsAt sb off k 0 m = 0 := by
        dsimp only [readBitsAt, readBitSlice]
        rw [Nat.zero_sub, Nat.min_zero, Nat.pow_zero, Nat.sub_self 1, Nat.and_zero,
          Nat.lt_one_iff.mp hf, Nat.shiftRight_zero, Nat.zero_and, Nat.zero_shiftLeft,
          Nat.xor_zero]
      exact (hz mem' hfit').trans (hz mem hfit).symm
    · obtain ⟨hlo', hhi', hfr', hout'⟩ :=
        core_slice_bounds h hw hk hlo hhi htot hfr hout
      exact (coreLayout h w base).readBitSlice_eq_of_modifies_of_fits (base := sb) (wOff := off / w)
        r hmod (Nat.mod_lt off hw) hfit hfit' hlo' hhi' hfr' hout'

/-- Reading a bit slice at stream base `0` from a memory shifted by `sb` equals reading at stream
base `sb`. -/
theorem readBitsAt_shift_base (sb off k w : ℕ) (mem : ℕ → ℕ) :
    readBitsAt 0 off k w (fun a => mem (sb + a)) = readBitsAt sb off k w mem := by
  dsimp only [readBitsAt, readBitSlice]
  rw [Nat.zero_add, Nat.add_assoc]

/-- Transfer `MinimapTablesRep` between stream bases `sb₁` and `sb₂` and memories `m₁` and `m₂`
from agreement on all `width ≤ w` reads inside
`[mmTabBitOffOf P, mmLookupEndOff (canonicalMinimapEnv P 0 0))`. -/
theorem minimapTablesRep_congr_w {P : TreeSchedule} {w sb₁ sb₂ : ℕ}
    {scheme : DynamicMatching.Scheme (leafU P) (leafN P)} {m₁ m₂ : ℕ → ℕ}
    (hmv : MinimapEnv.Valid (canonicalMinimapEnv P w sb₂) (leafX P))
    (heq : ∀ off k, k ≤ w →
      mmTabBitOffOf P ≤ off → off + k ≤ mmLookupEndOff (canonicalMinimapEnv P 0 0) →
      readBitsAt sb₂ off k w m₂ = readBitsAt sb₁ off k w m₁)
    (hmm : MinimapTablesRep (canonicalMinimapEnv P w sb₁) (leafX P) scheme m₁) :
    MinimapTablesRep (canonicalMinimapEnv P w sb₂) (leafX P) scheme m₂ := by
  refine ⟨hmv, fun i hi => Eq.trans ?_ (hmm.powK_eq i hi),
    fun si u => Eq.trans ?_ (hmm.subTab_eq si u)⟩
  · have hs := StrideOmega.mul_add_le_of_lt (s := leafHdrBits P)
      (show i < leafN P + 1 from Nat.lt_succ_of_le hi)
    exact heq _ (leafHdrBits P) hmv.hdrBits_le_w (by
      dsimp only [canonicalMinimapEnv]
      omega) (by
      dsimp only [mmLookupEndOff, mmSubTabOff, canonicalMinimapEnv]
      omega)
  · have hs := StrideOmega.mul_add_le_of_lt (s := leafSubEntryBitsOf P)
      (mul_add_lt_mul_bound si.isLt u.isLt)
    exact heq _ (leafSubEntryBitsOf P) hmv.subEntryBits_le_w (by
      dsimp only [canonicalMinimapEnv]
      omega) (by
      dsimp only [mmLookupEndOff, mmSubTabOff, canonicalMinimapEnv] at hs ⊢
      omega)

private theorem minimapTransRep_congr_w {P : TreeSchedule} {w sb₁ sb₂ : ℕ}
    {scheme : DynamicMatching.Scheme (leafU P) (leafN P)} {m₁ m₂ : ℕ → ℕ}
    (heq : ∀ off k, k ≤ w →
      mmLookupEndOff (canonicalMinimapEnv P 0 0) ≤ off → off + k ≤ chooseTabOffOf P →
      readBitsAt sb₂ off k w m₂ = readBitsAt sb₁ off k w m₁)
    (htr : MinimapTransRep (canonicalMinimapEnv P w sb₁) (canonicalMinimapReplaceLayout P)
      scheme m₁) :
    MinimapTransRep (canonicalMinimapEnv P w sb₂) (canonicalMinimapReplaceLayout P)
      scheme m₂ := by
  have hsh (sb : ℕ) (m : ℕ → ℕ) :
      MinimapTransRep (canonicalMinimapEnv P w 0) (canonicalMinimapReplaceLayout P) scheme
        (fun a => m (sb + a)) ↔
      MinimapTransRep (canonicalMinimapEnv P w sb) (canonicalMinimapReplaceLayout P) scheme m := by
    have hrs (off k : ℕ) := readBitsAt_shift_base sb off k w m
    constructor <;> rintro ⟨⟨h1, h2, h3, -, -, -⟩, hp, hte⟩ <;>
      refine ⟨⟨h1, h2, h3, rfl, rfl, rfl⟩, hp, ?_⟩ <;>
      dsimp only [canonicalMinimapEnv] at hte ⊢ <;> simp only [hrs] at hte ⊢ <;> exact hte
  exact (hsh sb₂ m₂).mp (((hsh sb₁ m₁).mpr htr).congr fun off k hk ha hb =>
    (readBitsAt_shift_base sb₂ off k w m₂).trans
      ((heq off k hk ha hb).trans (readBitsAt_shift_base sb₁ off k w m₁).symm))

/-- Transfer `ChooseTabRep` between stream bases `sb₁` and `sb₂` and memories `m₁` and `m₂` from
agreement on all `width ≤ w` reads in `[chooseTabOffOf P, elemTabOffOf P)` under `U ≤ 2 ^ w`. -/
theorem chooseTabRep_congr_w {w sb₁ sb₂ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) {m₁ m₂ : ℕ → ℕ}
    (heq : ∀ off k, k ≤ w →
      chooseTabOffOf (canonicalSchedule h) ≤ off → off + k ≤ elemTabOffOf (canonicalSchedule h) →
      readBitsAt sb₂ off k w m₂ = readBitsAt sb₁ off k w m₁)
    (hch : ChooseTabRep (canonicalMinimapEnv (canonicalSchedule h) w sb₁)
      (canonicalMinimapReplaceLayout (canonicalSchedule h))
      (chooseTabOffOf (canonicalSchedule h)) m₁) :
    ChooseTabRep (canonicalMinimapEnv (canonicalSchedule h) w sb₂)
      (canonicalMinimapReplaceLayout (canonicalSchedule h))
      (chooseTabOffOf (canonicalSchedule h)) m₂ := by
  let P := canonicalSchedule h
  have hrv := canonicalMinimapReplaceLayout_valid h hU 0
  refine ⟨fun m hm j hj => Eq.trans ?_ (hch.choose_eq m hm j hj)⟩
  have hs := StrideOmega.mul_add_le_of_lt (s := leafSubBitsOf P)
    (mul_add_lt_mul_bound (show m < leafU P + 1 from Nat.lt_succ_of_le hm)
      (show j < leafN P + 1 from Nat.lt_succ_of_le hj))
  exact heq _ (leafSubBitsOf P) hrv.subBits_le_w (by omega) (by
    dsimp only [elemTabOffOf, canonicalMinimapReplaceLayout, canonicalMinimapEnv, P] at hs ⊢
    omega)

private theorem extractPerm_shift_base (sb bo eb w m : ℕ) (mem : ℕ → ℕ) :
    extractPerm 0 bo eb w m (fun a => mem (sb + a)) = extractPerm sb bo eb w m mem := by
  by_cases hex : ∃ σ, IsPermSlice sb bo eb w m σ mem
  · obtain ⟨σ, hσ⟩ := hex
    rw [extractPerm_of_isPermSlice hσ]
    exact extractPerm_of_isPermSlice fun k => (readBitsAt_shift_base sb _ _ w mem).trans (hσ k)
  · rw [extractPerm, extractPerm, dite_eq_right hex, dite_eq_right]
    exact fun ⟨σ, hσ⟩ => hex ⟨σ, fun k => (readBitsAt_shift_base sb _ _ w mem).symm.trans (hσ k)⟩

/-- Transfer the four static-table prefix invariants (`extractScheme`, `MinimapTablesRep`,
`MinimapTransRep`, and `ChooseTabRep`) between stream bases `sb₁` and `sb₂` and memories `m₁` and
`m₂` from agreement on all `width ≤ w` reads inside `[schemeBitOffOf P, elemTabOffOf P)`. -/
theorem tabs_prefix_congr_w {w sb₁ sb₂ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {m₁ m₂ : ℕ → ℕ}
    (heq : ∀ off k, k ≤ w → schemeBitOffOf (canonicalSchedule h) ≤ off →
      off + k ≤ elemTabOffOf (canonicalSchedule h) →
      readBitsAt sb₂ off k w m₂ = readBitsAt sb₁ off k w m₁) :
    let P := canonicalSchedule h
    let rl := canonicalMinimapReplaceLayout P
    (extractScheme sb₁ (schemeBitOffOf P) (schemeElemBitsOf P) w (leafU P) (leafN P) m₁ = scheme ∧
      MinimapTablesRep (canonicalMinimapEnv P w sb₁) (leafX P) scheme m₁ ∧
      MinimapTransRep (canonicalMinimapEnv P w sb₁) rl scheme m₁ ∧
      ChooseTabRep (canonicalMinimapEnv P w sb₁) rl (chooseTabOffOf P) m₁) →
    (extractScheme sb₂ (schemeBitOffOf P) (schemeElemBitsOf P) w (leafU P) (leafN P) m₂ = scheme ∧
      MinimapTablesRep (canonicalMinimapEnv P w sb₂) (leafX P) scheme m₂ ∧
      MinimapTransRep (canonicalMinimapEnv P w sb₂) rl scheme m₂ ∧
      ChooseTabRep (canonicalMinimapEnv P w sb₂) rl (chooseTabOffOf P) m₂) := by
  intro P _ ⟨a1, a2, a3, a4⟩
  obtain ⟨c0, c1, c2, c3⟩ := tabs_prefix_order P
  change ∀ off k, k ≤ w → schemeBitOffOf P ≤ off → off + k ≤ elemTabOffOf P → _ at heq
  have hse_w : schemeElemBitsOf P ≤ w :=
    (canonicalMinimapBaseSubEnv_valid (w := w) (streamBase := sb₂) h hU le_rfl).idBits_succ_le_w
  refine ⟨Eq.trans (funext fun a => ?_) a1,
    minimapTablesRep_congr_w (canonicalMinimapEnv_valid h hU sb₂)
      (fun _ _ hk ha hb => heq _ _ hk (c0.trans ha) (hb.trans (c2.trans c3))) a2,
    minimapTransRep_congr_w (fun _ _ hk ha hb => heq _ _ hk ((c0.trans c1).trans ha) (hb.trans c3))
      a3,
    chooseTabRep_congr_w h hU
      (fun _ _ hk ha hb => heq _ _ hk ((c0.trans (c1.trans c2)).trans ha) hb) a4⟩
  dsimp only [extractScheme]
  rw [← extractPerm_shift_base sb₂, ← extractPerm_shift_base sb₁]
  refine extractPerm_congr fun k => ?_
  have hk := StrideOmega.mul_add_le_of_lt (s := schemeElemBitsOf P) k.isLt
  have ha := StrideOmega.mul_add_le_of_lt
    (s := (leafU P + leafN P) * schemeElemBitsOf P) a.isLt
  rw [readBitsAt_shift_base sb₂ _ _ w m₂, readBitsAt_shift_base sb₁ _ _ w m₁]
  exact heq _ (schemeElemBitsOf P) hse_w (by omega) (by
    dsimp only [mmTabBitOffOf] at c1
    omega)

private theorem coreLayout_guard_end (h : ValidRegime U V n R p_min q_min p_max q_max)
    {w base : ℕ} (hw : 0 < w) :
    let pref := BitLayout.ofPrefix () (base * w) (coreLens h w)
    (pref.span ⟨26, by decide⟩).off + (pref.span ⟨26, by decide⟩).len =
      (base + totalSpaceWords h w) * w := by
  intro pref
  have hpw : layoutTotalBits h - 1 ≤ packedWords (layoutTotalBits h) 1 w * w := by
    have hm := mul_le_w_mul_packedWords (layoutTotalBits h) 1 w hw
    rw [Nat.mul_one, Nat.mul_comm w] at hm
    exact (Nat.sub_le _ 1).trans hm
  have ho26 := coreLayout_off_eq h w base 26 (by decide) (by decide)
  rw [show coreStreamCut h 26 = layoutTotalBits h - 1 from rfl] at ho26
  have hl26 : (pref.span ⟨26, by decide⟩).len =
      packedWords (layoutTotalBits h) 1 w * w - (layoutTotalBits h - 1) := rfl
  dsimp only [totalSpaceWords]
  rw [show (pref.span ⟨26, by decide⟩).off = _ from ho26, hl26, Nat.add_assoc,
    Nat.add_sub_of_le hpw, ← Nat.add_mul, ← Nat.add_assoc base, ← Nat.add_assoc base]

/-- Projecting `ofMemStore w fr mem` through `coreLayout h w base` is independent of any frontier
`fr ≥ base + totalSpaceWords h w` (including `w = 0`, where both projections truncate to `0`). -/
theorem coreLayout_get_eq_of_le (h : ValidRegime U V n R p_min q_min p_max q_max)
    {w base fr : ℕ} (hfr : base + totalSpaceWords h w ≤ fr) (mem : ℕ → ℕ) :
    (coreLayout h w base).get (ofMemStore w fr mem) =
      (coreLayout h w base).get (ofMemStore w (base + totalSpaceWords h w) mem) := by
  funext r
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · dsimp only [BitLayout.get, BitSpan.get, ofMemStore, Cslib.WordRAM.AddressSpace.toBits,
      Cslib.WordRAM.AddressSpace.ofMem]
    simp only [Nat.mul_zero, Nat.not_lt_zero, ↓reduceIte]
  · let T := base + totalSpaceWords h w
    let pref := BitLayout.ofPrefix () (base * w) (coreLens h w)
    have hmono : ∀ m, r.toFin.val ≤ m → ∀ (hm : m < 27),
        (pref.span r.toFin).off + (pref.span r.toFin).len ≤
          (pref.span ⟨m, hm⟩).off + (pref.span ⟨m, hm⟩).len := by
      intro m hle
      induction m, hle using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ m _ ih =>
        intro hm
        rw [show (pref.span ⟨m + 1, hm⟩).off = _ from
          BitLayout.ofPrefix_off_succ () (base * w) (coreLens h w) hm]
        exact (ih (Nat.lt_of_succ_lt hm)).trans (Nat.le_add_right _ _)
    let p := (coreLayout h w base).span r
    have hpend : p.off + p.len ≤ T * w :=
      (hmono 26 (Nat.le_of_lt_succ r.toFin.isLt) (by decide)).trans_eq
        (coreLayout_guard_end h hw)
    have hTw : T * w ≤ fr * w := Nat.mul_le_mul_right w hfr
    change (Cslib.WordRAM.AddressSpace.ofMem w fr mem).toBits.slice p.off p.len =
      (Cslib.WordRAM.AddressSpace.ofMem w T mem).toBits.slice p.off p.len
    simp only [Cslib.WordRAM.AddressSpace.slice, Cslib.WordRAM.AddressSpace.toBits,
      Cslib.WordRAM.AddressSpace.ofMem]
    refine congr (congrArg (Cslib.WordRAM.AddressSpace.mk 1) ?_) (funext fun i => ?_)
    · rw [Nat.min_eq_left (Nat.le_sub_of_add_le ((Nat.add_comm _ _).trans_le (hpend.trans hTw))),
        Nat.min_eq_left (Nat.le_sub_of_add_le ((Nat.add_comm _ _).trans_le hpend))]
    · by_cases hi : i < p.len
      · have h1 : p.off + i < T * w := (Nat.add_lt_add_left hi p.off).trans_le hpend
        have h2 : p.off + i < fr * w := h1.trans_le hTw
        have hd1 : (p.off + i) / w < T := (Nat.div_lt_iff_lt_mul hw).mpr h1
        have hd2 : (p.off + i) / w < fr := hd1.trans_le hfr
        simp only [hi, h1, h2, hd1, hd2, and_self, ↓reduceIte]
      · simp only [hi, false_and, ↓reduceIte]

/-- Partition check: for every `0 < w`, `coreLayout` places `scratch` at `base * w`, `clmul` at
`(base + scratchWords P w) * w`, ends `guard` at `(base + totalSpaceWords h w) * w`, and covers
every bit of `[base * w, (base + totalSpaceWords h w) * w)`. -/
private example (h : ValidRegime U V n R p_min q_min p_max q_max) {w base : ℕ} (hw : 0 < w) :
    let P := canonicalSchedule h
    let L := coreLayout h w base
    (L.span .scratch).off = base * w ∧
      (L.span .clmul).off = (base + scratchWords P w) * w ∧
      (L.span .guard).off + (L.span .guard).len = (base + totalSpaceWords h w) * w ∧
      ∀ i ∈ Set.Ico (base * w) ((base + totalSpaceWords h w) * w),
        ∃ r : CoreRegion, i ∈ (L.span r).bits := by
  intro P L
  let pref := BitLayout.ofPrefix () (base * w) (coreLens h w)
  have h0 : (pref.span ⟨0, by decide⟩).off = base * w := by
    dsimp only [pref, BitLayout.ofPrefix]
    rw [List.take_zero, List.sum_nil, Nat.add_zero]
  have h1 : (pref.span ⟨1, by decide⟩).off = (base + scratchWords P w) * w := by
    rw [show (pref.span ⟨1, by decide⟩).off = _ from
      BitLayout.ofPrefix_off_succ () (base * w) (coreLens h w) (by decide : 0 + 1 < 27), h0]
    simp only [coreLens, P, ↓reduceIte, Nat.add_mul]
  have hend : (pref.span ⟨26, by decide⟩).off + (pref.span ⟨26, by decide⟩).len =
      (base + totalSpaceWords h w) * w := coreLayout_guard_end h hw
  refine ⟨h0, h1, hend, fun i ⟨hlo, hhi⟩ => ?_⟩
  have hcov : ∀ k (hk : k < 27),
      i < (pref.span ⟨k, hk⟩).off + (pref.span ⟨k, hk⟩).len →
      ∃ j : Fin 27, i ∈ (pref.span j).bits := by
    intro k
    induction k with
    | zero => exact fun hk hlt => ⟨⟨0, hk⟩, (Nat.le_of_eq h0).trans hlo, hlt⟩
    | succ k ih =>
      intro hk hlt
      by_cases hlt' : i < (pref.span ⟨k + 1, hk⟩).off
      · rw [show (pref.span ⟨k + 1, hk⟩).off = _ from
          BitLayout.ofPrefix_off_succ () (base * w) (coreLens h w) hk] at hlt'
        exact ih (Nat.lt_of_succ_lt hk) hlt'
      · exact ⟨⟨k + 1, hk⟩, Nat.le_of_not_lt hlt', hlt⟩
  obtain ⟨j, hj⟩ := hcov 26 (by decide) (Nat.lt_of_lt_of_le hhi (Nat.le_of_eq hend.symm))
  have htf : ∀ t : Fin 27, (CoreRegion.ofFin t).toFin = t := by decide
  refine ⟨CoreRegion.ofFin j, ?_⟩
  change i ∈ (pref.span (CoreRegion.ofFin j).toFin).bits
  rw [htf j]
  exact hj

end

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout

end
