/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.Pack
public import CslibFrontier.Computability.WordRAM.Randomized.BoundedDist
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.ExecSteps
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.Realize
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.StoreTriple
import CslibFrontier.Computability.WordRAM.AddressSpace.CodeMacro.Structured
import CslibFrontier.Computability.WordRAM.AddressSpace.MapPort
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.Computability.WordRAM.AddressSpace.ToFlat
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Regions
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Query

/-!
# Seven-Port Physical Address-Space Layout and Flat Lowering

Original formalization infrastructure for the subconstant-redundancy dynamic dictionary
([LiLiangYuZhou2024], `arXiv:2310.20536v1`, Section 5). Packages the canonical dictionary block of
`Layout.Schedule`, `Layout.Space`, and `Layout.Regions` into seven physical address-space ports
(`PhysPort`) packed with a `6`-word runtime length header (`Fin 6 ⊕ Unit`) at an arbitrary flat
base offset `base` via `AddressSpace.packWithHeaderAt` and `AddressSpace.Code.toFlat`:

1. **Read-only configuration port (`cfg`, `cfgWords = 95` words)**: all `95` slots are assigned:
   `U - 1` and `V - 1` in slots `0..1` (so every slot fits in `w` bits under weak `U ≤ 2 ^ w` and
   `V ≤ 2 ^ w`, including `U = V = 2 ^ w`; callers materializing `U` or `V` as a single word add
   `1` under strict `Fits w U` or `Fits w V`), the `14` fields of `(canonicalTreeLayout h w 0).fe`
   in slots `2..15` (with `w` at slot `2`), the `10` static slot-decode fields in slots `16..25`,
   the `7` Pass-2 workspace bit offsets in slots `26..32`, the `3` appended `coreRadixBases` words
   in slots `33..35`, `coreWords h w` and the `5` remaining static subtree-sampling fields in slots
   `36..41`, the remaining `43` distinct fields of `canonicalTreeLayout h w 0` in slots `42..84`
   (`mm`, `mmRep`, `sp`, `dfs`, `dl`, `wl`), and `10` static path-check, global-rehash bridge,
   minimap-table, and footprint scalars in slots `85..94` (including `fullSpaceWords h w` at slot
   `94`). Together with `0` for `scratchBase`, `c[37]` for `clmulBase`, and `c[0] + 1` / `c[1] + 1`
   for `U` / `V`, these `95` slots determine all `92` fields of `canonicalTreeLayout h w 0` and
   keep operation code parameter-free and `¬ReadsWidth`.
2. **Core port (`core`, `coreWords h w` words)**: keeps the canonical `base = 0` block
   `[0, totalSpaceWords h w)` intact (with `CoreRegion.hdr` at bitstream bit `0` and `clmul`
   unchanged), and appends three word-aligned key-only `RadixScratchBases` blocks
   (`keys`, `tmpKeys`, `cnt`) sized for level `1` and `workMaxSubtreeItems P`.
   `coreRadixBases_valid` proves `RadixScratchValid` (including `disj_block`) for every
   `1 ≤ j ≤ depth` and `lenR ≤ workMaxSubtreeItems P`.
3. **Five dedicated global-rehash bridge ports** (`rootPref`, `bridgeSeed`, `overflowCnt`,
   `overflowSlots`, `rKeys`): sized to match the five corresponding workspace slices of
   `Layout.Schedule`, keeping global-rehash bridge state physically disjoint from `core`'s
   `bucketCnt`, `rootOverflowCnt`, `rootOverflowSlots`, and `rKeys` slots when subtree rebuilds
   reuse those slots for `next`, `prev`, the external ancestor-slot table, and `done`.
4. **Space and word-fit bounds**: the eight extra `packedWords` blocks sum to at most
   `forestBitOffOf P - workTmpHdrOffOf P ≤ 20 * R` bits, yielding
   `fullSpaceWords h w ≤ (infoBits U V n + (layoutSpaceConst + 28) * R + w - 1) / w + 133` for all
   `w` and `V` (`133 = 6` header `+ 95` `cfg` `+ 8` from `totalSpaceWords_le` `+ 9` radix rounding
   `+ 15` bridge rounding; at `w = 0`, Lean's `x / 0 = 0` convention gives `123 ≤ 133`), and
   `fullSpaceWords h w < 5 * n * w` plus `Fits w (fullSpaceWords h w)` whenever `U ≤ 2 ^ w` and
   `V ≤ 2 ^ w`.
5. **Seven-port-to-flat compiler (`compilePhysToFlat`) and `cfg` loaders**: computable lowering of
   any `physSig` program (`cfg` read-only, the other six ports fixed read-write; `coreSig` programs
   embed via `CorePort.toPhys` and `Code.mapPort`) into the `Sum.elim` signature,
   `packWithHeaderAt` (at most `26 + 3 * T` steps or expected steps), and `Code.toFlat`, supporting
   both deterministic `ExecBounded w L` and distributional `ExecCodeDistBounded w L` (coupled via
   `RepInv` along `decodePhysData`), preserving `¬ReadsWidth`, modifying only `Finset.range L`, and
   preserving `[0, base)`, the `6`-word header, `cfg`, and every flat register outside
   `Set.range (rg.rm ∘ rg.pack.slot)`. Shared helpers `emitCfgWords` and `loadCfgWidthCode` load
   constant-index `cfg` slots (`2 * m` steps) and `w` from `base + 8` (`3` steps).

## Main definitions

* `PhysPort`, `PhysPort.toPack`, `physSig`: the seven physical ports, their indexing into
  `Fin 6 ⊕ Unit` (six fixed prefix ports plus `rKeys` as the tail port), and their capability
  signature (`cfg` read-only, all other ports fixed read-write).
* `CorePort`, `coreSig`, `CorePort.toPhys`, `CorePort.toPhys_injective`, `coreSig_le_physSig`: the
  two-port view (`cfg` read-only, `core` fixed read-write) and its capability-preserving injective
  embedding into `PhysPort` / `physSig`.
* `cfgWords`, `coreRadixBases`, `coreWords`, `physPortWords`, `physPrefixLens`, `fullSpaceWords`,
  `packOffset_physPrefixLens`: configuration length (`95`), appended radix-sort scratch bases,
  per-port word counts, six-entry prefix-length vector, total packed word footprint including the
  `6`-word header, and definitional expansion of `packOffset (physPrefixLens h w) 6`.
* `canonicalCfgWord`, `CfgRep`, `emitCfgWords`, `loadCfgWidthCode`, `loadCfgSlice`: canonical
  `95`-word configuration table (at `base = 0` inside `core`, with `U - 1` and `V - 1` in slots
  `0..1`), its port representation predicate, the `2 * m`-instruction `CorePort.cfg` gather emitter,
  the `3`-instruction flat loader reading `w` from `cfg` slot `2` at `base + 8`, and the
  non-exposed `Store.Prog coreSig` loader reading `m` contiguous `cfg` words from `off`.
* `decodePhysStore`, `decodePhysData`, `PhysFlatFrame`: slice projections from flat memory and
  flat machine data to `PhysPort`, and the shared flat exit-framing predicate.
* `CoreFlatRegs`, `CoreFlatRegs.mkContiguous`, `compilePhysToFlat`: packed-to-flat register layout,
  its canonical contiguous constructor, and computable lowering from `AddressSpace.Code physSig` to
  flat `Cslib.WordRAM.Code`.

## Main results

* `physPrefixLens_le_fullSpaceWords`: per-prefix-port upper bound against `fullSpaceWords h w`.
* `coreRadixBases_valid`: `RadixScratchValid` (including `disj_block`) for `coreRadixBases h w` at
  every `1 ≤ j ≤ depth`, `lenR ≤ workMaxSubtreeItems P`, and `coreWords h w ≤ frontier`.
* `fullSpaceWords_le`, `fits_fullSpaceWords`: succinct word-footprint bound for all `w, V`, and
  `fullSpaceWords h w < 5 * n * w` with `Fits w (fullSpaceWords h w)` for `U ≤ 2 ^ w, V ≤ 2 ^ w`.
* `canonicalCfgWord_fits`: every slot of `canonicalCfgWord h w` fits in `w` bits under
  `U ≤ 2 ^ w` and `V ≤ 2 ^ w` (including `U = V = 2 ^ w`).
* `exists_pack_decodePhysStore`: packing round-trip for `decodePhysStore` at any runtime offset
  `base`, `w`-fitting prefix `pre : Fin base → ℕ`, trailing memory `rest`, and bounded
  width-`w` seven-port store with canonical frontiers `physPortWords h w`.
* `emitCfgWords_not_readsWidth`, `emitCfgWords_exec`, `loadCfgWidth_not_readsWidth`,
  `loadCfgWidth_exec`, `CoreFlatRegs.loadCfgWidth_core`, `coreSig_peak_eq`, `loadCfgSlice_run`,
  `loadCfgSlice_triple`, `realizes_loadCfgSlice`: width-blindness and step-bounded soundness of
  the shared `cfg` loaders, the shared `CoreFlatRegs` prologue and `CorePort` projection setup,
  the pointwise `coreSig` `Store.peak` invariance lemma, and the run, `StoreTriple`, and
  `Store.Realizes` (`work = 0`) contracts for `loadCfgSlice`.
* `compilePhysToFlat_not_readsWidth`, `compilePhysToFlat_execBounded`,
  `compilePhysToFlat_execDist`: CPU-width-blindness (`¬ReadsWidth`) preservation, deterministic
  `ExecBounded w L` soundness (`26 + 3 * T` steps), and distributional `ExecCodeDistBounded w L`
  soundness (`26 + 3 * T` expected steps, `RepInv`-coupled along `decodePhysData`) with
  `PhysFlatFrame`.
* `loadCfgSlice_of_cfgRep`, `subtreeStepModSet_lt_totalSpaceWords`, `onPort_core_step`:
  `CfgRep`-based `cfgWords` word-fit plus `loadCfgSlice` triple, `base = 0` `subtreeStepModSet`
  bound below `totalSpaceWords h w`, and shared `CorePort.core` `Store.onPort` lifter preserving
  `cfg`, width, frontier, and `[totalSpaceWords h w, (s .core).frontier)`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout

open Cslib.Probability (trinomialDeg trinomialStep)
open Cslib.Probability.PMF (LoopStateInv RepInv mem_support_loopExit)
open Cslib.WordRAM
open Cslib.WordRAM.AddressSpace
  (CodeExecDist CodeExecPeak HasPackHeaderAt PackExitRelAt PackRegs embedFlat embedFlat_regs_apply
    embedFlat_regs_of_notMem embedPeak_apply_self hasPackHeader_packBank packBank packBank_frontier
    packDecodeAt packOffset packWithHeaderAt packWithHeaderAt_execDist packWithHeaderAt_execPeak
    packWithHeaderAt_not_readsWidth prependBank prependMem prependMem_add prependMem_lt
    slice_packBank_prefix slice_packBank_tail)
open Cslib.WordRAM.RegisterReduce (exactAdditive)
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM (RadixSortEnv)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
  (clmulChunkBits clmulChunkBits_le effChunkBits effHalfLimbs)
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
  (mkCanonicalScalars sub3TotalBits)
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
  (mmLookupEndOff mmSubTabOff)
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
  (mmRelocOff mmTransMetaOff)
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSpillover
  (barrettMuHi barrettMuLo)
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
  (RootForestEnvValid rootForest_subterms_lt_pow)
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample
open scoped ENNReal

/-! ## Section 1: Port Indices and Capability Signatures -/

/-- The seven physical address-space ports of the packed dictionary layout. -/
inductive PhysPort where
  /-- Read-only `95`-word configuration table (storing `U - 1`, `V - 1`, and `base = 0` fields). -/
  | cfg
  /-- Canonical `[0, totalSpaceWords h w)` block followed by three `RadixScratchBases` arrays. -/
  | core
  /-- Dedicated global-rehash root-bucket prefix-sum port. -/
  | rootPref
  /-- Dedicated global-rehash temporary bridge-router seed port. -/
  | bridgeSeed
  /-- Dedicated global-rehash per-root-bucket overflow-count port. -/
  | overflowCnt
  /-- Dedicated global-rehash root overflow-slot port. -/
  | overflowSlots
  /-- Dedicated global-rehash root-key port (placed as the packed tail slice). -/
  | rKeys
  deriving DecidableEq, Repr

/-- Index the seven `PhysPort`s into `Fin 6 ⊕ Unit` for `k = 6` packing (no unused slot). -/
@[expose] def PhysPort.toPack : PhysPort → Fin 6 ⊕ Unit
  | .cfg => .inl 0 | .core => .inl 1 | .rootPref => .inl 2 | .bridgeSeed => .inl 3
  | .overflowCnt => .inl 4 | .overflowSlots => .inl 5 | .rKeys => .inr ()

/-- Two-port index type for operations that read `cfg` and touch only `core`. -/
inductive CorePort where
  /-- Read-only configuration port. -/
  | cfg
  /-- Fixed-size read-write core dictionary and radix-scratch port. -/
  | core
  deriving DecidableEq, Repr

/-- Capability signature exposing `cfg` as read-only and the other six physical ports as fixed
read-write. -/
@[expose] def physSig : AddressSpaceSig PhysPort
  | .cfg => .readOnly
  | _ => .readWrite .fixed

/-- Capability signature exposing `cfg` as read-only and `core` as fixed read-write. -/
@[expose] def coreSig : AddressSpaceSig CorePort
  | .cfg => .readOnly
  | .core => .readWrite .fixed

/-- Embed the two-port `CorePort` view into the seven-port `PhysPort` layout. -/
@[expose] def CorePort.toPhys : CorePort → PhysPort
  | .cfg => .cfg
  | .core => .core

/-- `CorePort.toPhys` is injective. -/
theorem CorePort.toPhys_injective : Function.Injective CorePort.toPhys := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- `CorePort.toPhys` preserves port capabilities from `coreSig` into `physSig`. -/
theorem coreSig_le_physSig (p : CorePort) : coreSig p ≤ physSig p.toPhys := by
  cases p <;> exact le_rfl

private def physPrefixSig : AddressSpaceSig (Fin 6)
  | ⟨0, _⟩ => .readOnly
  | _ => .readWrite .fixed

private def flatHostSig : AddressSpaceSig Unit := fun () => .readWrite .fixed

private theorem physPrefixSig_le_fixed :
    ∀ j : Fin 6, physPrefixSig j ≤ .readWrite .fixed := by decide

private theorem physSig_le_packed (p : PhysPort) :
    physSig p ≤ Sum.elim physPrefixSig flatHostSig p.toPack := by
  cases p <;> exact le_rfl

private theorem physToPack_inj : Function.Injective PhysPort.toPack := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-! ## Section 2: Port Sizes, Appended Radix Scratch, and Space Bounds -/

/-- Word length of the read-only `cfg` port (`95`, all `95` slots assigned: `0..1` universe bounds,
`2..32` static Pass-2 layout fields, `33..35` appended radix-scratch bases, `36..41` `coreWords`
and remaining subtree-sampling fields, `42..84` remaining distinct `TreeLayout` fields, and
`85..94` path-check, bridge, minimap-table, and footprint scalars). -/
@[expose] def cfgWords : ℕ := 95

section Layout

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Three word-aligned key-only radix-sort scratch bases placed immediately after
`totalSpaceWords h w` inside `PhysPort.core`, sized for level `1` and `workMaxSubtreeItems P`. -/
@[expose] def coreRadixBases (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) :
    RadixScratchBases :=
  let P := canonicalSchedule h
  let sp := totalSpaceWords h w
  let kw := packedWords (workMaxSubtreeItems P) (P.idBits 1) w
  ⟨sp, sp + kw, sp + kw + kw⟩

/-- Total word length of `PhysPort.core`: `totalSpaceWords h w` plus the three appended
`coreRadixBases` arrays (`keys`, `tmpKeys`, and `cnt`). -/
@[expose] def coreWords (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) : ℕ :=
  let P := canonicalSchedule h
  let kw := packedWords (workMaxSubtreeItems P) (P.idBits 1) w
  totalSpaceWords h w + kw + kw + packedWords (2 ^ maxRadBitsOf P) (ptrBitsOf P) w

/-- Canonical word length of each of the seven physical ports. -/
@[expose] def physPortWords (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) :
    PhysPort → ℕ :=
  let P := canonicalSchedule h
  fun
  | .cfg => cfgWords
  | .core => coreWords h w
  | .rootPref => packedWords (P.numNodes 1 + 1) (ptrBitsOf P) w
  | .bridgeSeed => packedWords (bridgeSeedBitsOf P) 1 w
  | .overflowCnt => packedWords (P.numNodes 1) (ptrBitsOf P) w
  | .overflowSlots =>
    packedWords (P.numNodes 1 * (2 * P.delta 1)) (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)) w
  | .rKeys => packedWords (P.numNodes 1) (2 * descFieldBits P + 1) w

/-- Six-entry prefix-length vector stored in the `packWithHeaderAt` header at `[base, base + 6)`. -/
@[expose] def physPrefixLens (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) :
    Fin 6 → ℕ
  | ⟨0, _⟩ => physPortWords h w .cfg
  | ⟨1, _⟩ => physPortWords h w .core
  | ⟨2, _⟩ => physPortWords h w .rootPref
  | ⟨3, _⟩ => physPortWords h w .bridgeSeed
  | ⟨4, _⟩ => physPortWords h w .overflowCnt
  | ⟨5, _⟩ => physPortWords h w .overflowSlots

/-- Total packed word footprint of the `6`-word header and all seven physical ports. -/
@[expose] def fullSpaceWords (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) : ℕ :=
  packOffset (physPrefixLens h w) 6 + physPortWords h w .rKeys

/-- Expand `packOffset (physPrefixLens h w) 6` into the `6`-word header plus the six prefix port
lengths. -/
theorem packOffset_physPrefixLens (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) :
    packOffset (physPrefixLens h w) 6 =
      6 + physPrefixLens h w ⟨0, by decide⟩ + physPrefixLens h w ⟨1, by decide⟩ +
      physPrefixLens h w ⟨2, by decide⟩ + physPrefixLens h w ⟨3, by decide⟩ +
      physPrefixLens h w ⟨4, by decide⟩ + physPrefixLens h w ⟨5, by decide⟩ := rfl

/-- Every prefix port length is bounded by `fullSpaceWords h w`. -/
theorem physPrefixLens_le_fullSpaceWords
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) (i : Fin 6) :
    physPrefixLens h w i ≤ fullSpaceWords h w := by
  have h6 := packOffset_physPrefixLens h w
  have hpo : packOffset (physPrefixLens h w) 6 ≤ fullSpaceWords h w := Nat.le_add_right _ _
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => omega

/-- The appended `coreRadixBases h w` satisfy `RadixScratchValid` (including pairwise disjointness
and `disj_block` against `[0, totalSpaceWords h w)`) at every level `1 ≤ j ≤ depth` and slice
length `lenR ≤ workMaxSubtreeItems P`. -/
theorem coreRadixBases_valid {w j lenR frontier : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hj1 : 1 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    (hlen : lenR ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hfr : coreWords h w ≤ frontier) :
    RadixScratchValid h w 0 j lenR frontier (coreRadixBases h w) := by
  let P := canonicalSchedule h
  have hid : P.idBits j ≤ P.idBits 1 := Ops.idBits_anti_of_le P le_rfl hj1 hjd
  have hkw : packedWords lenR (P.idBits j) w ≤
      packedWords (workMaxSubtreeItems P) (P.idBits 1) w := packedWords_mono hlen hid
  have hcw : packedWords (2 ^ ((P.idBits j + 3) / 4)) (ptrBitsOf P) w ≤
      packedWords (2 ^ maxRadBitsOf P) (ptrBitsOf P) w :=
    packedWords_mono (Nat.pow_le_pow_right Nat.two_pos (by
      dsimp only [maxRadBitsOf]
      omega)) le_rfl
  have hico {a b c d : ℕ} (hle : b ≤ c) : Disjoint (Set.Ico a b) (Set.Ico c d) :=
    Set.Ico_disjoint_Ico.mpr ((min_le_left _ _).trans (hle.trans (le_max_right _ _)))
  have hwk (a : ℕ) (ha : a ∈ (canonicalRadixSortEnv P w j lenR
      (coreRadixBases h w)).workReg) : totalSpaceWords h w ≤ a ∧ a < coreWords h w := by
    simp only [RadixSortEnv.workReg, RadixSortEnv.keysReg, RadixSortEnv.tmpKeysReg,
      RadixSortEnv.valsReg, RadixSortEnv.tmpValsReg, RadixSortEnv.cntReg, RadixSortEnv.reg,
      canonicalRadixSortEnv, coreRadixBases, coreWords, Nat.lt_irrefl, ite_false,
      Set.union_empty, Set.mem_union, Set.mem_Ico] at ha ⊢
    dsimp only [P] at ha hkw hcw
    omega
  refine ⟨fun a ha => (hwk a ha).2.trans_le hfr, ?_,
    Set.disjoint_left.mpr fun a h1 h2 =>
      Nat.not_lt_of_ge (hwk a h1).1 (h2.2.trans_eq (Nat.zero_add _))⟩
  dsimp only [RadixSortEnv.keysReg, RadixSortEnv.tmpKeysReg, RadixSortEnv.cntReg,
    RadixSortEnv.reg, canonicalRadixSortEnv, coreRadixBases]
  dsimp only [P] at hkw
  refine List.Pairwise.cons (fun _ hm => ?_)
    (List.Pairwise.cons (fun _ hm => ?_) (List.pairwise_singleton _ _))
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact hico (by omega)
    · rw [List.mem_singleton.mp hm]
      exact hico (by omega)
  · rw [List.mem_singleton.mp hm]
    exact hico (by omega)

/-- Succinct word-footprint bound for the full seven-port packed layout across all `ValidRegime`,
all `w`, and all `V` (at `w = 0`, Lean's `x / 0 = 0` convention reduces this to `123 ≤ 133`). -/
theorem fullSpaceWords_le {w : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max) :
    fullSpaceWords h w ≤
      (infoBits U V n + (layoutSpaceConst + 28) * R + w - 1) / w + 133 := by
  let P := canonicalSchedule h
  have step {X B C N k : ℕ} (hx : X ≤ (B + w - 1) / w + C) :
      X + packedWords N k w ≤ (B + N * k + w - 1) / w + (C + 3) :=
    (Nat.add_le_add_right hx _).trans (div_add_packedWords_le B C N k w)
  have h1 := step (N := workMaxSubtreeItems P) (k := P.idBits 1) (totalSpaceWords_le (w := w) h)
  have h2 := step (N := workMaxSubtreeItems P) (k := P.idBits 1) h1
  have h3 := step (N := 2 ^ maxRadBitsOf P) (k := ptrBitsOf P) h2
  have h4 := step (N := P.numNodes 1 + 1) (k := ptrBitsOf P) h3
  have h5 := step (N := bridgeSeedBitsOf P) (k := 1) h4
  have h6 := step (N := P.numNodes 1) (k := ptrBitsOf P) h5
  have h7 := step (N := P.numNodes 1 * (2 * P.delta 1))
    (k := P.idBits 1 + Nat.clog 2 (P.quotUniv 1)) h6
  have h8 := step (N := P.numNodes 1) (k := 2 * descFieldBits P + 1) h7
  have hwk_R : forestBitOffOf P - workTmpHdrOffOf P ≤ 20 * R :=
    (le_two_mul_effRedundancy_of_mul_ratio_le h.redundancy_pos h.one_le_redundancyRatio
      (workRegion_slack_le h)).trans (Nat.mul_le_mul_left 20 (effRedundancy_le n R))
  have hkey : workMaxSubtreeItems P * P.idBits 1 ≤
      workMaxSubtreeItems P * (P.idBits 1 + ptrBitsOf P) :=
    Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have hextra :
      workMaxSubtreeItems P * P.idBits 1 + workMaxSubtreeItems P * P.idBits 1 +
      2 ^ maxRadBitsOf P * ptrBitsOf P + (P.numNodes 1 + 1) * ptrBitsOf P +
      bridgeSeedBitsOf P * 1 + P.numNodes 1 * ptrBitsOf P +
      P.numNodes 1 * (2 * P.delta 1) * (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)) +
      P.numNodes 1 * (2 * descFieldBits P + 1) ≤ forestBitOffOf P - workTmpHdrOffOf P := by
    dsimp only [forestBitOffOf, workRKeysOffOf, workRootOverflowSlotsOffOf,
      workRootOverflowCntOffOf, workBridgeSeedOffOf, workRootPrefOffOf, workBucketCntOffOf,
      workSubtreeItemsOffOf, workRadixCntOffOf, workRadixTmpOffOf, workRadixArrOffOf,
      workPathOffOf]
    omega
  have hdiv :
      (infoBits U V n + (layoutSpaceConst + 8) * R +
        workMaxSubtreeItems P * P.idBits 1 + workMaxSubtreeItems P * P.idBits 1 +
        2 ^ maxRadBitsOf P * ptrBitsOf P + (P.numNodes 1 + 1) * ptrBitsOf P +
        bridgeSeedBitsOf P * 1 + P.numNodes 1 * ptrBitsOf P +
        P.numNodes 1 * (2 * P.delta 1) * (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)) +
        P.numNodes 1 * (2 * descFieldBits P + 1) + w - 1) / w ≤
      (infoBits U V n + (layoutSpaceConst + 28) * R + w - 1) / w :=
    Nat.div_le_div_right (by
      have hR : (layoutSpaceConst + 28) * R = (layoutSpaceConst + 8) * R + 20 * R :=
        Nat.add_mul (layoutSpaceConst + 8) 20 R
      omega)
  have hfull : fullSpaceWords h w = 101 +
      (totalSpaceWords h w + packedWords (workMaxSubtreeItems P) (P.idBits 1) w +
        packedWords (workMaxSubtreeItems P) (P.idBits 1) w +
        packedWords (2 ^ maxRadBitsOf P) (ptrBitsOf P) w +
        packedWords (P.numNodes 1 + 1) (ptrBitsOf P) w +
        packedWords (bridgeSeedBitsOf P) 1 w +
        packedWords (P.numNodes 1) (ptrBitsOf P) w +
        packedWords (P.numNodes 1 * (2 * P.delta 1))
          (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)) w +
        packedWords (P.numNodes 1) (2 * descFieldBits P + 1) w) := by
    dsimp only [fullSpaceWords]
    rw [packOffset_physPrefixLens]
    dsimp only [physPrefixLens, physPortWords, coreWords, cfgWords, P]
    omega
  omega

/-- Under weak `U ≤ 2 ^ w` and `V ≤ 2 ^ w` (with no extra lower bound on `w`), the full packed
footprint lies strictly below `5 * n * w` and fits in a `w`-bit word. -/
theorem fits_fullSpaceWords {w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) :
    fullSpaceWords h w < 5 * n * w ∧ Fits w (fullSpaceWords h w) := by
  have hn2 := h.two_le_n
  have h2n := h.two_mul_n_le_univ
  have hp := h.mul_param_le_log le_rfl
  have hL_lt : Nat.log 2 n < w :=
    (Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega)).mpr (by omega)
  have hib : infoBits U V n ≤ 2 * n * w := infoBits_le_two_mul_mul hU hV
  have hfs := fullSpaceWords_le (w := w) h
  have hdiv : (infoBits U V n + (layoutSpaceConst + 28) * R + w - 1) / w ≤
      infoBits U V n + (layoutSpaceConst + 28) * R + w :=
    (Nat.div_le_self _ _).trans (Nat.sub_le _ 1)
  have hRw : (layoutSpaceConst + 28) * R ≤ n * w :=
    (Nat.mul_le_mul (show layoutSpaceConst + 28 ≤ w by
      dsimp only [layoutSpaceConst]
      omega) h.redundancy_le).trans_eq (Nat.mul_comm w n)
  have hw_nw : w ≤ n * w := Nat.le_mul_of_pos_left w (by omega)
  have h8 := validRegime_eight_mul_n_mul_w_lt_two_pow h hU
  have h2a := Nat.mul_assoc 2 n w
  have h5a := Nat.mul_assoc 5 n w
  have h8a := Nat.mul_assoc 8 n w
  exact ⟨by omega, show fullSpaceWords h w < 2 ^ w by omega⟩

/-! ## Section 3: Read-Only Configuration Table -/

/-- Canonical `95`-word configuration table for `canonicalTreeLayout h w 0`, `coreRadixBases h w`,
and the remaining static dictionary scalars, returning `0` for indices `≥ 95`. Slots `0..1` store
`U - 1` and `V - 1` so `U = 2 ^ w` and `V = 2 ^ w` fit in `w` bits; slots `2..15` store `tl.fe`
(with `w` at slot `2`); slots `16..25` store the static slot-decode fields; slots `26..32` store
the Pass-2 workspace bit offsets; slots `33..35` store `coreRadixBases h w`; slots `36..41`
(`k = 0..5`) store `coreWords h w` and the remaining subtree-sampling fields; slots `42..63`
(`k = 6..27`) store the remaining distinct `mm`, `mmRep`, `sp`, and `dfs` fields; slots `64..84`
(`m = 0..20`) store the remaining distinct `dl` and `wl` fields; and slots `85..94` (`m = 21..30`)
store path-check, global-rehash bridge, minimap-table, and `fullSpaceWords h w` scalars. -/
@[expose] def canonicalCfgWord (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w i : ℕ) : ℕ :=
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w 0
  let rb := coreRadixBases h w
  let tBr := trinomialStep (P.routerRightUniv 0) (bridgeStepBits P)
  match i with
  | 0 => U - 1 | 1 => V - 1
  | 2 => tl.fe.w | 3 => tl.fe.streamBase | 4 => tl.fe.forestBitOff
  | 5 => tl.fe.numRoots | 6 => tl.fe.tableCap1 | 7 => tl.fe.poolCap
  | 8 => tl.fe.slabSize | 9 => tl.fe.ptrBits | 10 => tl.fe.quot1Bits
  | 11 => tl.fe.valBits | 12 => tl.fe.fpBits | 13 => tl.fe.valLaneBits
  | 14 => tl.fe.tMin | 15 => tl.fe.nSlice
  | 16 => tl.dfs.depth | 17 => tl.dl.cumBranchBitsDepth | 18 => tl.dfs.descBaseOff
  | 19 => tl.dfs.descFieldBits | 20 => tl.wl.workRootOverflowSlotsOff
  | 21 => tl.wl.workMaxItems | 22 => tl.dl.payloadBaseOff | 23 => tl.dl.leafSlotsBaseOff
  | 24 => tl.mm.nLeaf | 25 => tl.sp.memBits
  | 26 => tl.wl.workRadixArrOff | 27 => tl.wl.workRadixTmpOff | 28 => tl.wl.workRadixCntOff
  | 29 => tl.wl.workBucketCntOff | 30 => tl.wl.workRootOverflowCntOff
  | 31 => tl.wl.workSubtreeItemsOff | 32 => tl.wl.workRKeysOff
  | 33 => rb.keysBase | 34 => rb.tmpKeysBase | 35 => rb.cntBase
  | k + 36 =>
    match k with
    | 0 => coreWords h w | 1 => tl.wl.scratchWords | 2 => tl.dfs.sc.bTri
    | 3 => tl.dfs.sc.dtChars | 4 => tl.dfs.sc.dtRep | 5 => tl.dl.altSeedRegionOff
    | 6 => tl.mm.uLeaf | 7 => tl.mm.spillRadix | 8 => tl.mm.hdrBits
    | 9 => tl.mm.subEntryBits | 10 => tl.mm.mmTabBitOff | 11 => tl.mm.subTabOff
    | 12 => tl.mmRep.subBits | 13 => tl.mmRep.slotBits | 14 => tl.mmRep.transSubOff
    | 15 => tl.mmRep.transMetaOff | 16 => tl.mmRep.relocOff
    | 17 => tl.sp.muLo | 18 => tl.sp.muHi
    | 19 => tl.dfs.cumBranchBits3 | 20 => tl.dfs.idBits3 | 21 => tl.dfs.sub3BaseOff
    | 22 => tl.dfs.sub3TotalBits | 23 => tl.dfs.dfsScratchOff | 24 => tl.dfs.dfsTabOff
    | 25 => tl.dfs.tagBits | 26 => tl.dfs.dfsEntryBits | 27 => tl.dfs.leafChooseUn
    | m + 28 =>
      match m with
      | 0 => tl.dl.branchBits0 | 1 => tl.dl.cap | 2 => tl.dl.sentCountBits
      | 3 => tl.dl.schemeBitOff | 4 => tl.dl.schemeElemBits | 5 => tl.dl.mmActOff
      | 6 => tl.dl.mmBufOff | 7 => tl.dl.leafSub2BaseOff | 8 => tl.dl.leafSpillHdrBaseOff
      | 9 => tl.dl.leafSpillHdrBits | 10 => tl.dl.sub3RelOffDepth
      | 11 => tl.wl.idSeedBitsDepth | 12 => tl.wl.quotDepthBits | 13 => tl.wl.clmulWords
      | 14 => tl.wl.maxRadBits | 15 => tl.wl.workTmpHdrOff | 16 => tl.wl.workPathOff
      | 17 => tl.wl.workRootPrefOff | 18 => tl.wl.workBridgeSeedOff
      | 19 => tl.wl.bridgeStepBits | 20 => tl.wl.bridgeSeedBits
      | 21 => P.branchFactor 1 * P.nLow 2 | 22 => P.nLow 1 | 23 => P.nHigh 1
      | 24 => P.delta 1 | 25 => effChunkBits P.cap tBr | 26 => effHalfLimbs P.cap tBr
      | 27 => 2 * FeistelPerm.childRouterHalfInd (P.nHigh 0)
      | 28 => chooseTabOffOf P | 29 => elemTabOffOf P | 30 => fullSpaceWords h w
      | _ => 0

/-- Representation predicate asserting that address space `b` exposes the `95` canonical
configuration words in `[0, cfgWords)`. -/
@[expose] def CfgRep (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (b : Cslib.WordRAM.AddressSpace) : Prop :=
  cfgWords ≤ b.frontier ∧ ∀ i < cfgWords, b.mem i = canonicalCfgWord h w i

private theorem canonicalCfgWord_fe_fits {w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hrf : RootForestEnvValid w (layoutTotalBits h) V (canonicalTreeLayout h w 0).fe
      ⟨fun _ => 0, totalSpaceWords h w⟩)
    (hsp_fit : Fits w (totalSpaceWords h w))
    (j : Fin 14) : Fits w (canonicalCfgWord h w (2 + j.val)) := by
  obtain ⟨hfbo, hnr, -, -, hfp, -, hvl, htm, -, -, htc, -, hpc, hsl, -, hpb, hqb, hnsl⟩ :=
    rootForest_subterms_lt_pow hrf
  have h2 {x : ℕ} (hx : 2 * x < 2 ^ w) : x < 2 ^ w := by omega
  have ht8 := hrf.tMin_ge
  exact match j with
  | ⟨0, _⟩ => Nat.lt_two_pow_self | ⟨7, _⟩ => hpb | ⟨8, _⟩ => hqb | ⟨13, _⟩ => hnsl
  | ⟨1, _⟩ => ((Nat.le_add_right _ _).trans hrf.frontier_le).trans_lt hsp_fit
  | ⟨2, _⟩ => (show (canonicalTreeLayout h w 0).fe.forestBitOff <
      2 ^ (canonicalTreeLayout h w 0).fe.w by omega)
  | ⟨3, _⟩ => h2 hnr | ⟨6, _⟩ => h2 hsl | ⟨12, _⟩ => h2 htm
  | ⟨4, _⟩ => (Nat.lt_succ_self _).trans htc | ⟨5, _⟩ => (Nat.lt_succ_self _).trans hpc
  | ⟨9, _⟩ => hrf.valBits_le.trans_lt Nat.lt_two_pow_self
  | ⟨10, _⟩ => (Nat.le_add_right _ 8).trans_lt hfp
  | ⟨11, _⟩ => (Nat.le_mul_of_pos_left _ (by omega)).trans_lt hvl

private theorem canonicalCfgWord_hi_fits {w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hn_lt : n < 2 ^ w) (hL_lt : Nat.log 2 n < w)
    (hfb_w : descFieldBits (canonicalSchedule h) ≤ w)
    (hcut : ∀ k, coreStreamCut h k < 2 ^ w)
    (hS : ∀ {ℓ}, ℓ ≤ (canonicalSchedule h).depth → (canonicalSchedule h).cumBranchBits ℓ < 2 ^ w)
    (hfs : fullSpaceWords h w < 2 ^ w)
    (hsc : scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w < 2 ^ w)
    (hwm : workMaxSubtreeItems (canonicalSchedule h) < 2 ^ w)
    (hfp : (canonicalSchedule h).idBits 1 + 8 < 2 ^ w)
    (hbuf : mmBufOffOf (canonicalSchedule h) < 2 ^ w)
    (hact : mmActOffOf (canonicalSchedule h) < 2 ^ w)
    (hel : elemTabOffOf (canonicalSchedule h) < 2 ^ w)
    (hch : chooseTabOffOf (canonicalSchedule h) < 2 ^ w)
    (m : ℕ) : Fits w (canonicalCfgWord h w (m + 28 + 36)) := by
  let P := canonicalSchedule h
  let tBr := trinomialStep (P.routerRightUniv 0) (bridgeStepBits P)
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have ⟨hid_d, hfp'⟩ : P.idBits P.depth ≤ P.idBits 1 ∧ P.idBits 1 + 8 < 2 ^ w :=
    ⟨Ops.idBits_anti_of_le P le_rfl h1d le_rfl, hfp⟩
  have hfb {x : ℕ} (hx : x < 2 ^ descFieldBits P) : Fits w x :=
    hx.trans_le (Nat.pow_le_pow_right Nat.two_pos hfb_w)
  have hfb1 {x : ℕ} (hx : (if 1 ≤ P.depth then x else 0) < 2 ^ descFieldBits P) : Fits w x :=
    hfb ((ite_eq_left h1d).symm.le.trans_lt hx)
  obtain ⟨-, -, -, -, -, -, -, hqd, -, hidS, -, -, -, -, -, -, -, -, -, -, -, -, -, hsr3⟩ :=
    Ops.canonical_levelDescFieldsLt h le_rfl
  have hbs : bridgeSeedBitsOf P < 2 ^ w :=
    (Nat.le_add_left (bridgeSeedBitsOf P) (workBridgeSeedOffOf P)).trans_lt (hcut 20)
  have hk_pos : 0 < 2 * FeistelPerm.childRouterHalfInd (P.nHigh 0) := by
    rw [FeistelPerm.childRouterHalfInd_eq]
    omega
  have hdeg : trinomialDeg (P.routerRightUniv 0) (bridgeStepBits P) < 2 ^ w :=
    (Nat.le_mul_of_pos_left _ hk_pos).trans_lt hbs
  have h3 {a : ℕ} (ha : a ≤ tBr) : Fits w (3 ^ a) :=
    (Nat.pow_le_pow_right (by decide) ha).trans_lt
      ((Nat.le_mul_of_pos_left (3 ^ tBr) Nat.two_pos).trans_lt hdeg)
  have hnHi1 : P.nHigh 1 < 2 ^ w := (Nat.le_add_right (P.nHigh 1) (2 * P.delta 1)).trans_lt hwm
  have hnLo1 : P.nLow 1 < 2 ^ w := (P.nLow_le_nHigh 1).trans_lt hnHi1
  exact match m with
  | 0 => (Nat.le_add_left (P.branchBits 0) 0).trans_lt (hS h1d)
  | 1 => (canonicalSchedule_cap h).le.trans_lt hn_lt
  | 2 => (Nat.le_add_right (sentCountBitsOf P) 1).trans_lt (hcut 3) | 3 => hcut 3
  | 4 => (show P.idBits P.depth + 1 < 2 ^ w by omega) | 5 => hact | 6 => hbuf
  | 7 => hcut 9 | 8 => hcut 10
  | 9 => ((Nat.le_mul_of_pos_left (leafSpillHdrBitsOf P) (P.numNodes_pos P.depth)).trans
      (Nat.le_add_left _ (leafSpillHdrBaseOffOf P))).trans_lt (hcut 11)
  | 10 => hfb hsr3 | 11 => hfb1 hidS | 12 => hfb1 hqd | 13 => (Nat.le_add_left _ _).trans_lt hsc
  | 14 => (show (P.idBits 1 + 3) / 4 < 2 ^ w by omega) | 15 => hcut 11 | 16 => hcut 12
  | 17 => hcut 18 | 18 => hcut 19
  | 19 => ((canonical_bridgeStepBits_lt_log h).trans hL_lt).trans Nat.lt_two_pow_self | 20 => hbs
  | 21 => ((Nat.le_add_right _ _).trans (canonical_bridge_pool_params h).1).trans_lt hnLo1
  | 22 => hnLo1 | 23 => hnHi1
  | 24 => (Nat.le_mul_of_pos_left (P.delta 1) Nat.two_pos).trans_lt
      ((Nat.le_add_left (2 * P.delta 1) (P.nHigh 1)).trans_lt hwm)
  | 25 => h3 (Nat.min_le_right _ _) | 26 => h3 (Nat.sub_le _ _)
  | 27 => (Nat.le_mul_of_pos_right (2 * FeistelPerm.childRouterHalfInd (P.nHigh 0))
      (Nat.mul_pos Nat.two_pos (Nat.pow_pos (n := tBr) (by decide : 0 < 3)))).trans_lt hbs
  | 28 => hch | 29 => hel | 30 => hfs | _ + 31 => fits_zero w

private theorem canonical_dfs_cfg_fits {w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    (hL_lt : Nat.log 2 n < w) (hd_le : (canonicalSchedule h).depth ≤ Nat.log 2 n)
    (hS : ∀ {ℓ}, ℓ ≤ (canonicalSchedule h).depth → (canonicalSchedule h).cumBranchBits ℓ < 2 ^ w)
    (hdt_off : dfsTabOffOf (canonicalSchedule h) < 2 ^ w) :
    let dfs := (canonicalTreeLayout h w 0).dfs
    Fits w dfs.sc.bTri ∧ Fits w dfs.sc.dtChars ∧ Fits w dfs.sc.dtRep ∧
      Fits w dfs.cumBranchBits3 ∧ Fits w dfs.idBits3 ∧ Fits w dfs.sub3TotalBits ∧
      Fits w dfs.tagBits ∧ Fits w dfs.dfsEntryBits := by
  let P := canonicalSchedule h
  have ⟨hn2, h2n, hcap, hd⟩ : 2 ≤ n ∧ 2 * n ≤ U ∧ P.cap = n ∧ P.depth ≤ Nat.log 2 n :=
    ⟨h.two_le_n, h.two_mul_n_le_univ, canonicalSchedule_cap h, hd_le⟩
  have hbTri : clmulChunkBits P.cap ≤ w := (congrArg clmulChunkBits hcap).le.trans <| by
    have hcl := clmulChunkBits_le n
    rw [max_eq_left hn2] at hcl
    omega
  have hdt : (canonicalTreeLayout h w 0).dfs.sc.dtChars ≤ w ∧
      (canonicalTreeLayout h w 0).dfs.sc.dtRep ≤ w := by
    set M := max q_min 1 + p_max + 4
    have hM : 7 * (M * M) ≤ Nat.log 2 n :=
      (congrArg (7 * ·) (Nat.pow_two M).symm).le.trans ((Nat.mul_le_mul (by decide : 7 ≤ 2560000)
        (Nat.pow_le_pow_right (by omega : 0 < M) (by decide : 2 ≤ 4))).trans h.poly_le_log)
    have h1M : M ≤ M * M := Nat.le_mul_of_pos_left M (by omega)
    have hmul : 2 * max (max 12 (2 * (p_max + 3))) 1 * max (max q_min 1 + 1) 1 ≤ 6 * (M * M) :=
      (Nat.mul_le_mul (show 2 * max (max 12 (2 * (p_max + 3))) 1 ≤ 6 * M by omega)
        (show max (max q_min 1 + 1) 1 ≤ M by omega)).trans_eq (Nat.mul_assoc 6 M M)
    dsimp only [canonicalTreeLayout, DfsProbe.mkCanonicalDfsEnv, mkCanonicalScalars]
    rw [FeistelPerm.childRouterRep_eq, FeistelPerm.childRouterChars_eq,
      canonicalSchedule_epsInv h, canonicalSchedule_alphaInv h, routerEpsInv_eq, routerAlphaInv_eq]
    split_ifs <;> exact ⟨by omega, by omega⟩
  have hid3 : P.idBits 3 ≤ 4 * w := (canonicalSchedule_idBits_eq h 3).le.trans
    (Nat.mul_le_mul_left 4 ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (by
      have hnf := Nat.div_le_self n (numNodes n U (redundancyRatio n R)
        (treeDepth U (redundancyRatio n R)) 3)
      dsimp only [nFloor]
      omega)))
  have htag : Nat.clog 2 (P.cap + P.depth + 2) ≤ w + 1 :=
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (by
      have hLn : Nat.log 2 n < n :=
        Nat.lt_two_pow_self.trans_le (Nat.pow_log_le_self 2 (by omega))
      rw [Nat.pow_succ]
      omega)
  have h6w : 6 * w < 2 ^ w := (Nat.mul_le_mul_right w (show 6 ≤ 8 * n by omega)).trans_lt
    (validRegime_eight_mul_n_mul_w_lt_two_pow h hU)
  have hS3 : P.cumBranchBits 3 < 2 ^ w :=
    if h3 : 3 ≤ P.depth then hS h3 else
      have hd2 : P.depth = 2 := Nat.le_antisymm (by omega) P.two_le_depth
      have hb2 : P.branchBits 2 = 0 := ((canonicalSchedule_branchBits h 2).trans
        (congrArg (fun d => branchBits n U (redundancyRatio n R) d 2)
          ((canonicalSchedule_depth h).symm.trans hd2))).trans (Nat.sub_self _)
      (show P.cumBranchBits 2 + P.branchBits 2 ≤ P.cumBranchBits 2 by omega).trans_lt (hS hd2.ge)
  have hsub3 : sub3TotalBits P (leafSubBitsOf P) < 2 ^ w :=
    if h3 : 3 ≤ P.depth then
      (ite_eq_left h3).symm.le.trans_lt
        (show (if 3 ≤ P.depth then sub3TotalBits P (leafSubBitsOf P) else 0) < 2 ^ w from
          (Nat.le_add_left (dfsScratchBitsOf P) (dfsScratchOffOf P)).trans_lt hdt_off)
    else by
      dsimp only [sub3TotalBits]
      rw [Finset.Icc_eq_empty h3, Finset.sum_empty]
      exact Nat.two_pow_pos w
  exact ⟨hbTri.trans_lt Nat.lt_two_pow_self, hdt.1.trans_lt Nat.lt_two_pow_self,
    hdt.2.trans_lt Nat.lt_two_pow_self, hS3, show P.idBits 3 < 2 ^ w by omega, hsub3,
    show Nat.clog 2 (P.cap + P.depth + 2) < 2 ^ w by omega,
    show Nat.clog 2 (P.cap + P.depth + 2) + P.idBits 3 < 2 ^ w by omega⟩

private theorem canonicalCfgWord_mid_fits {w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    (hn_lt : n < 2 ^ w) (hL_lt : Nat.log 2 n < w)
    (hd_le : (canonicalSchedule h).depth ≤ Nat.log 2 n)
    (hfb_w : descFieldBits (canonicalSchedule h) ≤ w)
    (hcut : ∀ k, coreStreamCut h k < 2 ^ w)
    (hS : ∀ {ℓ}, ℓ ≤ (canonicalSchedule h).depth → (canonicalSchedule h).cumBranchBits ℓ < 2 ^ w)
    (hfs : fullSpaceWords h w < 2 ^ w) (hcw : coreWords h w < 2 ^ w)
    (hsp : totalSpaceWords h w < 2 ^ w) (hdesc : descBaseOffOf (canonicalSchedule h) < 2 ^ w)
    (hwm : workMaxSubtreeItems (canonicalSchedule h) < 2 ^ w)
    (hfp : (canonicalSchedule h).idBits 1 + 8 < 2 ^ w)
    (k : ℕ) : Fits w (canonicalCfgWord h w (k + 36)) := by
  let P := canonicalSchedule h
  let mm₀ := canonicalMinimapEnv P 0 0
  let rl₀ := canonicalMinimapReplaceLayout P
  have hl {a b : ℕ} (hx : a + b < 2 ^ w) : a < 2 ^ w := (Nat.le_add_right a b).trans_lt hx
  have hw {x : ℕ} (hx : x ≤ w) : Fits w x := hx.trans_lt Nat.lt_two_pow_self
  have hsc : scratchWords P w + clmulWords P w < 2 ^ w := hl hsp
  have hbuf : mmBufOffOf P < 2 ^ w := hl hdesc
  have hact : mmActOffOf P < 2 ^ w := hl hbuf
  have hel : elemTabOffOf P < 2 ^ w := hl hact
  have hch : chooseTabOffOf P < 2 ^ w := hl hel
  have hrel : mmRelocOff mm₀ rl₀ < 2 ^ w := hl hch
  have htm : mmTransMetaOff mm₀ rl₀ < 2 ^ w := hl hrel
  have hts : mmLookupEndOff mm₀ < 2 ^ w := hl htm
  have hst : mmSubTabOff mm₀ < 2 ^ w := hl hts
  have hdt_off : dfsTabOffOf P < 2 ^ w :=
    (Nat.le_add_right (dfsTabOffOf P) (dfsTabBitsOf P)).trans_lt (hcut 4)
  have hmm := canonicalMinimapEnv_valid h hU 0
  have hmr := canonicalMinimapReplaceLayout_valid h hU 0
  obtain ⟨-, hsr, -⟩ := canonical_minimap_widths_le h
  have hsl_w : leafSlotBits P ≤ w :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans hmr.three_slotBits_le_w
  have hmu : barrettMuLo w P.valBound < 2 ^ w ∧ barrettMuHi w P.valBound < 2 ^ w := by
    dsimp only [barrettMuLo, barrettMuHi]
    split_ifs with h2
    · exact ⟨Nat.mod_lt _ (Nat.two_pow_pos w), Nat.div_lt_of_lt_mul
        ((Nat.div_lt_self (Nat.two_pow_pos _) (by omega)).trans_eq
          (by rw [Nat.two_mul, Nat.pow_add]))⟩
    · exact ⟨Nat.two_pow_pos w, Nat.two_pow_pos w⟩
  obtain ⟨hbTri, hdtC, hdtR, hS3, hid3, hsub3, htag, hent⟩ :=
    canonical_dfs_cfg_fits h hU hL_lt hd_le (fun hℓ => hS hℓ) hdt_off
  exact match k with
  | 0 => hcw | 1 => hl hsc | 2 => hbTri | 3 => hdtC | 4 => hdtR | 5 => hcut 5
  | 6 => ((Nat.le_add_right (leafU P) (leafN P)).trans
      (Nat.le_add_left _ (mmActOffOf P))).trans_lt hbuf
  | 7 => ((hsr.trans (Nat.le_succ _)).trans_lt hmr.two_nLeaf_lt_slotBits).trans_le
      (Nat.pow_le_pow_right Nat.two_pos hsl_w)
  | 8 => hw hmm.hdrBits_le_w | 9 => hw hmm.subEntryBits_le_w | 10 => hl hst | 11 => hst
  | 12 => hw hmr.subBits_le_w | 13 => hw hsl_w | 14 => hts | 15 => htm | 16 => hrel
  | 17 => hmu.1 | 18 => hmu.2 | 19 => hS3 | 20 => hid3 | 21 => hcut 8 | 22 => hsub3
  | 23 => hl hdt_off | 24 => hdt_off | 25 => htag | 26 => hent
  | 27 => ((Nat.lt_succ_self (leafChooseUn P)).trans_le
      (Nat.le_pow_clog Nat.one_lt_two _)).trans_le
      (Nat.pow_le_pow_right Nat.two_pos hmr.subBits_le_w)
  | m + 28 => canonicalCfgWord_hi_fits h hn_lt hL_lt hfb_w hcut (fun hℓ => hS hℓ) hfs hsc hwm hfp
      hbuf hact hel hch m

/-- Every entry of `canonicalCfgWord h w` fits in `w` bits under weak `U ≤ 2 ^ w` and `V ≤ 2 ^ w`,
including the boundary `U = V = 2 ^ w`. -/
theorem canonicalCfgWord_fits {w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (i : ℕ) : Fits w (canonicalCfgWord h w i) := by
  let P := canonicalSchedule h
  have ⟨hn2, h2n, hV1⟩ := And.intro h.two_le_n (And.intro h.two_mul_n_le_univ h.val_pos)
  have hn_lt : n < 2 ^ w := by omega
  have hL_lt : Nat.log 2 n < w :=
    (Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega)).mpr hn_lt
  have hd_le : P.depth ≤ Nat.log 2 n := (canonicalSchedule_depth h).le.trans
    (h.treeDepth_le_redundancyRatio.trans h.redundancyRatio_le_log)
  obtain ⟨-, hfit_tb, -⟩ := fits_layoutTotalBits_and_space h hU hV
  have hcut (k : ℕ) : coreStreamCut h k < 2 ^ w :=
    ((coreStreamCut_mono h (Nat.le_add_right k 26)).trans (Nat.sub_le _ 1)).trans_lt hfit_tb
  have hS {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) : P.cumBranchBits ℓ < 2 ^ w :=
    ((Nat.lt_two_pow_self (n := P.cumBranchBits ℓ)).trans_le
      ((P.numNodes_le_cap hℓ).trans_eq (canonicalSchedule_cap h))).trans hn_lt
  have hfs := (fits_fullSpaceWords h hU hV).2
  have hcw : coreWords h w < 2 ^ w :=
    (physPrefixLens_le_fullSpaceWords h w ⟨1, by decide⟩).trans_lt hfs
  have hrb2 : (coreRadixBases h w).cntBase < 2 ^ w := (Nat.le_add_right _ _).trans_lt hcw
  have hrb1 : (coreRadixBases h w).tmpKeysBase < 2 ^ w := (Nat.le_add_right _ _).trans_lt hrb2
  have hrb0 : totalSpaceWords h w < 2 ^ w := (Nat.le_add_right _ _).trans_lt hrb1
  have hrf := Ops.canonical_rootForestEnvValid (base := 0)
    (s := ⟨fun _ => 0, totalSpaceWords h w⟩) h hU hV (Nat.zero_add _).le
  obtain ⟨-, -, -, -, hfp, _⟩ := rootForest_subterms_lt_pow hrf
  have hfe := canonicalCfgWord_fe_fits h hrf hrb0
  have hwm : workMaxSubtreeItems P < 2 ^ w :=
    (canonical_workMax_lt_two_pow_ptrBits h).trans_le
      (Nat.pow_le_pow_right Nat.two_pos hrf.ptrBits_le)
  have hdesc : descBaseOffOf P < 2 ^ w :=
    ((Nat.le_add_right _ _).trans (desc_in_tabs P).2).trans_lt (hcut 4)
  obtain ⟨-, hpay, hlsl⟩ := valStore_subregion_le h
  have hfb_w := (canonical_descFieldBits_bounds h hU).2
  have hlsl_fit : Fits w (leafSlotsBaseOffOf h) := (hlsl.trans (Nat.sub_le _ 1)).trans_lt hfit_tb
  exact match i with
  | 0 => (show U - 1 < 2 ^ w by omega) | 1 => (show V - 1 < 2 ^ w by omega)
  | 2 => hfe 0 | 3 => hfe 1 | 4 => hfe 2 | 5 => hfe 3 | 6 => hfe 4 | 7 => hfe 5 | 8 => hfe 6
  | 9 => hfe 7 | 10 => hfe 8 | 11 => hfe 9 | 12 => hfe 10 | 13 => hfe 11 | 14 => hfe 12
  | 15 => hfe 13 | 16 => (hd_le.trans_lt hL_lt).trans Nat.lt_two_pow_self | 17 => hS le_rfl
  | 18 => hdesc | 19 => hfb_w.trans_lt Nat.lt_two_pow_self
  | 20 => hcut 21 | 21 => hwm | 22 => hpay.trans_lt hlsl_fit | 23 => hlsl_fit
  | 24 => ((P.nLow_le_nHigh P.depth).trans
      (nHigh_le_workMax P (Nat.one_le_of_lt P.two_le_depth) le_rfl)).trans_lt hwm
  | 25 => (((Nat.le_mul_of_pos_left _ (P.nLow_pos le_rfl)).trans
      (Nat.le_mul_of_pos_left _ (P.numNodes_pos P.depth))).trans
      ((Nat.le_add_left _ (leafSlotsBaseOffOf h)).trans (Nat.le_succ _))).trans_lt hfit_tb
  | 26 => hcut 13 | 27 => hcut 14 | 28 => hcut 15 | 29 => hcut 17
  | 30 => hcut 20 | 31 => hcut 16 | 32 => hcut 22
  | 33 => hrb0 | 34 => hrb1 | 35 => hrb2
  | k + 36 => canonicalCfgWord_mid_fits h hU hn_lt hL_lt hd_le hfb_w hcut (fun hℓ => hS hℓ) hfs hcw
      hrb0 hdesc hwm hfp k

/-- Emit `2 * m` instructions loading `m` constant-index words `slots 0, …, slots (m - 1)` from
read-only `CorePort.cfg` into `dst 0, …, dst (m - 1)` with no extra scratch registers. -/
def emitCfgWords {r : ℕ} : (m : ℕ) → (Fin m → ℕ) → (Fin m → Fin r) →
    Cslib.WordRAM.AddressSpace.Code coreSig .exact r
  | 0, _, _ => .skip
  | m + 1, slots, dst =>
    .seq (.op (.const (dst 0) (slots 0))) <|
    .seq (.op (.load (dst 0) .cfg (dst 0)))
      (emitCfgWords m (slots ∘ Fin.succ) (dst ∘ Fin.succ))

/-- `emitCfgWords` does not read the CPU word width. -/
theorem emitCfgWords_not_readsWidth {r : ℕ} :
    ∀ (m : ℕ) (slots : Fin m → ℕ) (dst : Fin m → Fin r),
      ¬(emitCfgWords m slots dst).ReadsWidth
  | 0, _, _ => Cslib.WordRAM.AddressSpace.Code.readsWidth_skip
  | m + 1, slots, dst => by
    dsimp only [emitCfgWords]
    simp only [Cslib.WordRAM.AddressSpace.Code.readsWidth_seq,
      Cslib.WordRAM.AddressSpace.Code.readsWidth_op, not_or]
    exact ⟨id, id, emitCfgWords_not_readsWidth m (slots ∘ Fin.succ) (dst ∘ Fin.succ)⟩

/-- Soundness of `emitCfgWords`: executes in at most `2 * m` steps with unchanged address spaces and
exact initial-frontier peaks, storing `cfg.mem (slots i)` into `dst i` and preserving every
register outside `Set.range dst`. -/
theorem emitCfgWords_exec {r w : ℕ} :
    ∀ (m : ℕ) (slots : Fin m → ℕ) (dst : Fin m → Fin r)
      (x : Cslib.WordRAM.AddressSpace.Data CorePort r),
      Function.Injective dst →
      (∀ i : Fin m, Fits w (slots i)) →
      (∀ i : Fin m, slots i < (x.addressSpaces .cfg).frontier ∧
        Fits w ((x.addressSpaces .cfg).mem (slots i))) →
      ∃ y : Cslib.WordRAM.AddressSpace.Data CorePort r,
        CodeExecPeak w (emitCfgWords m slots dst) x
          (fun z pk => z = y ∧ ∀ t, pk t = (x.addressSpaces t).frontier) (2 * m) ∧
        y.addressSpaces = x.addressSpaces ∧
        (∀ i : Fin m, y.regs (dst i) = (x.addressSpaces .cfg).mem (slots i)) ∧
        ∀ j, (∀ i, dst i ≠ j) → y.regs j = x.regs j
  | 0, _, _, x, _, _, _ =>
    ⟨x, CodeExecPeak.skip ⟨rfl, fun _ => rfl⟩, rfl, fun i => i.elim0, fun _ _ => rfl⟩
  | m + 1, slots, dst, x, hdst, hfit, hok => by
    obtain ⟨ha, hfv⟩ := hok 0
    let x₁ := x.set (dst 0) (slots 0)
    let x₂ := x₁.set (dst 0) ((x.addressSpaces .cfg).mem (slots 0))
    have hx₁r : x₁.regs (dst 0) = slots 0 := Function.update_self _ _ _
    have hx₁s : x₁.addressSpaces = x.addressSpaces := rfl
    have hld := CodeExecPeak.load (σ := coreSig) (B := .exact) (w := w) (x := x₁)
      (d := dst 0) (a := dst 0) (t := .cfg) (by rwa [hx₁r, hx₁s]) (by rwa [hx₁r, hx₁s])
    rw [hx₁r, hx₁s] at hld
    obtain ⟨y, hy, hys, hyout, hyfr⟩ :=
      emitCfgWords_exec m (slots ∘ Fin.succ) (dst ∘ Fin.succ) x₂
        (hdst.comp (Fin.succ_injective m)) (fun i => hfit i.succ) (fun i => hok i.succ)
    refine ⟨y, ((CodeExecPeak.const (σ := coreSig) (B := .exact) (w := w) (x := x) (d := dst 0)
        (v := slots 0) (hfit 0)).seq_eq_same
        (fun _ => le_rfl) (hld.seq_eq_same (fun _ => le_rfl) hy)).mono_bound (by omega),
      hys, Fin.cases ((hyfr (dst 0) fun i he => Fin.succ_ne_zero i (hdst he)).trans
        (Function.update_self _ _ _)) hyout,
      fun j hj => (hyfr j fun i => hj i.succ).trans
        ((Function.update_of_ne (hj 0).symm _ _).trans (Function.update_of_ne (hj 0).symm _ _))⟩

/-! ## Section 4: Flat Decoding and `physSig`-to-Flat Compilation -/

/-- Decode the seven physical ports from flat memory `[0, L)` packed at runtime base `base` with
prefix lengths `lp := physPrefixLens h w`. When `L = base + fullSpaceWords h w`, the tail port
`rKeys` has exact frontier `physPortWords h w .rKeys`; for larger `L`, it covers the remaining
suffix `[base + packOffset lp 6, L)`; when `base + packOffset lp 6 ≤ L < base + fullSpaceWords h w`,
`rKeys` is truncated to frontier `L - (base + packOffset lp 6)` (and to `0` for smaller `L`). -/
@[expose] def decodePhysStore (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base L : ℕ) (mem : ℕ → ℕ) : AddressSpaceStore PhysPort :=
  let host := Cslib.WordRAM.AddressSpace.ofMem w L mem
  let lp := physPrefixLens h w
  fun p => match p.toPack with
    | .inl j => host.slice (base + packOffset lp j.val) (lp j)
    | .inr () => host.slice (base + packOffset lp 6) (L - (base + packOffset lp 6))

private theorem slice_prependBank_add {r : ℕ} (pre : Fin r → ℕ)
    (b : Cslib.WordRAM.AddressSpace) (off len : ℕ) :
    (prependBank pre b).slice (r + off) len = b.slice off len :=
  Cslib.WordRAM.AddressSpace.ext rfl (by
    dsimp only [Cslib.WordRAM.AddressSpace.slice, prependBank]
    omega) (funext fun i => by
    dsimp only [Cslib.WordRAM.AddressSpace.slice, prependBank]
    by_cases hi : i < len ∧ off + i < b.frontier
    · rw [ite_eq_left ⟨hi.1, by omega⟩, ite_eq_left hi,
        show r + off + i = off + i + r by omega, prependMem_add]
    · rw [ite_eq_right (fun ⟨h1, h2⟩ => hi ⟨h1, by omega⟩), ite_eq_right hi])

/-- Packing round-trip for `decodePhysStore`: for any runtime offset `base`, `w`-fitting prefix
`pre : Fin base → ℕ`, trailing memory `rest`, and bounded seven-port store `st` whose ports have
width `w` and canonical frontiers `physPortWords h w` (with `w`-fitting prefix-port lengths), there
is a flat memory `mem` that fits in `w` bits on `[0, L)`, equals `pre` on `[0, base)` and `rest` on
`[L, ∞)`, carries `HasPackHeaderAt base (physPrefixLens h w)`, and decodes verbatim to `st` at
`L = base + fullSpaceWords h w`. -/
theorem exists_pack_decodePhysStore {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (pre : Fin base → ℕ) (rest : ℕ → ℕ) (st : AddressSpaceStore PhysPort)
    (hpre : ∀ j, Fits w (pre j))
    (hfit : ∀ i : Fin 6, Fits w (physPrefixLens h w i))
    (hw : ∀ p, (st p).width = w)
    (hfr : ∀ p, (st p).frontier = physPortWords h w p)
    (hbd : st.Bounded) :
    let L := base + fullSpaceWords h w
    ∃ mem : ℕ → ℕ,
      (∀ a < L, Fits w (mem a)) ∧
      (∀ j : Fin base, mem j.val = pre j) ∧
      (∀ a, L ≤ a → mem a = rest a) ∧
      HasPackHeaderAt base (physPrefixLens h w)
        (Cslib.WordRAM.AddressSpace.ofMem w L mem) ∧
      decodePhysStore h w base L mem = st := by
  intro L
  let pOf : Fin 6 → PhysPort
    | ⟨0, _⟩ => .cfg | ⟨1, _⟩ => .core | ⟨2, _⟩ => .rootPref
    | ⟨3, _⟩ => .bridgeSeed | ⟨4, _⟩ => .overflowCnt | ⟨5, _⟩ => .overflowSlots
  let banks : Fin 6 → Cslib.WordRAM.AddressSpace := fun i => st (pOf i)
  have hbanks_fr : (fun i => (banks i).frontier) = physPrefixLens h w := funext fun
    | ⟨0, _⟩ => hfr .cfg | ⟨1, _⟩ => hfr .core | ⟨2, _⟩ => hfr .rootPref
    | ⟨3, _⟩ => hfr .bridgeSeed | ⟨4, _⟩ => hfr .overflowCnt | ⟨5, _⟩ => hfr .overflowSlots
  let host := prependBank pre (packBank banks (st .rKeys))
  have htw : (st .rKeys).width = w := hw .rKeys
  have hhost_fr : host.frontier = L := by
    change (packBank banks (st .rKeys)).frontier + base =
      base + (packOffset (physPrefixLens h w) 6 + physPortWords h w .rKeys)
    rw [packBank_frontier, hbanks_fr, hfr .rKeys, Nat.add_comm _ base]
  have hhost_bd : host.Bounded :=
    ((hbd .rKeys).packBank (pre := banks)
      (fun i a ha => Eq.mp (congrArg (Fits · ((banks i).mem a)) ((hw (pOf i)).trans htw.symm))
        ((hbd (pOf i)).1 a ha))
      (fun i => Eq.mpr (congrArg (Fits · (banks i).frontier) htw)
        ((congrFun hbanks_fr i).le.trans_lt (hfit i)))
    ).prependBank (fun j => Eq.mpr (congrArg (Fits · (pre j)) htw) (hpre j))
  let mem : ℕ → ℕ := fun a => if a < L then host.mem a else rest a
  have hof : Cslib.WordRAM.AddressSpace.ofMem w L mem = host :=
    Cslib.WordRAM.AddressSpace.ext_of_zero_above
      (fun a (ha : L ≤ a) => ite_eq_right (Nat.not_lt_of_ge ha)) hhost_bd.2
      htw.symm hhost_fr.symm
      (fun a (ha : a < L) =>
        (show (if a < L then mem a else 0) = mem a from ite_eq_left ha).trans (ite_eq_left ha))
  have hslice (j : Fin 6) : (Cslib.WordRAM.AddressSpace.ofMem w L mem).slice
      (base + packOffset (physPrefixLens h w) j.val) (physPrefixLens h w j) = banks j := by
    rw [hof, slice_prependBank_add, ← hbanks_fr]
    exact slice_packBank_prefix banks j ((hw (pOf j)).trans htw.symm) (hbd (pOf j)).2
  refine ⟨mem,
    fun a ha => Eq.mpr (congrArg (Fits w) (show mem a = host.mem a from ite_eq_left ha))
      (Eq.mp (congrArg (Fits · (host.mem a)) htw) (hhost_bd.mem_fits a)),
    fun j => (show mem j.val = host.mem j.val from
        ite_eq_left (j.isLt.trans_le (Nat.le_add_right base (fullSpaceWords h w)))).trans
      (prependMem_lt pre (packBank banks (st .rKeys)).mem j),
    fun a ha => ite_eq_right (Nat.not_lt_of_ge ha), ?_, ?_⟩
  · rw [hof]
    refine ⟨(Nat.add_le_add_left (Nat.le_add_right _ _) base).trans_eq hhost_fr.symm, fun i => ?_⟩
    change prependMem pre (packBank banks (st .rKeys)).mem (base + i.val) = physPrefixLens h w i
    rw [Nat.add_comm base i.val, prependMem_add]
    exact ((hasPackHeader_packBank banks (st .rKeys)).2 i).trans (congrFun hbanks_fr i)
  · exact funext fun p => match p with
    | .cfg => hslice 0 | .core => hslice 1 | .rootPref => hslice 2
    | .bridgeSeed => hslice 3 | .overflowCnt => hslice 4 | .overflowSlots => hslice 5
    | .rKeys => by
      dsimp only [decodePhysStore, PhysPort.toPack]
      have htf : L - (base + packOffset (physPrefixLens h w) 6) = (st .rKeys).frontier :=
        ((congrArg (· - _) (Nat.add_assoc base _ _).symm).trans
          (Nat.add_sub_cancel_left _ _)).trans (hfr .rKeys).symm
      rw [hof, slice_prependBank_add, htf, ← hbanks_fr]
      exact slice_packBank_tail banks (tail := st .rKeys) (hbd .rKeys).2

end Layout

/-- Register layout connecting an `r_c`-register `physSig` callee through `PackRegs 6 r_c r_p`
(`r_c + 14` slots plus external `rBase0`) and `Code.toFlat` into an `r'`-register flat machine. -/
structure CoreFlatRegs (r_c r_p r' : ℕ) where
  /-- Packed `r_c + 14`-register layout for the six prefix ports and tail port. -/
  pack : PackRegs 6 r_c r_p
  /-- External register holding the runtime base offset `base`. -/
  rBase0 : Fin r_p
  /-- `rBase0` sits outside `pack.slot`. -/
  rBase0_notMem : rBase0 ∉ Set.range pack.slot
  /-- Embedding of the `r_p` packed-caller registers into the flat machine. -/
  rm : Fin r_p → Fin r'
  /-- `rm` is injective. -/
  rm_inj : Function.Injective rm
  /-- Flat register holding the host frontier `L`. -/
  rLen : Fin r'
  /-- `rLen` sits outside `Set.range rm`. -/
  rLen_notMem : rLen ∉ Set.range rm
  /-- Flat register supplying the stored cell width `w` when `Op.addressSpaceWidth` occurs. -/
  rW : Fin r'
  /-- `rW` sits outside `Set.range rm`. -/
  rW_notMem : rW ∉ Set.range rm

/-- Canonical contiguous `CoreFlatRegs` placing the `r_c + 14` packed slots in `[0, r_c + 14)`,
`rBase0` at `r_c + 14`, `rLen` at `r_c + 15`, and `rW` at `r_c + 16`. -/
@[expose] def CoreFlatRegs.mkContiguous (r_c : ℕ) :
    CoreFlatRegs r_c (r_c + 2 * 6 + 2 + 1) (r_c + 2 * 6 + 2 + 1 + 2) where
  pack := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
  rBase0 := Fin.last _
  rBase0_notMem := fun ⟨i, hi⟩ => Fin.castSucc_ne_last i hi
  rm := Fin.castAdd 2
  rm_inj := Fin.castAdd_injective _ 2
  rLen := ⟨r_c + 2 * 6 + 2 + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self (r_c + 2 * 6 + 2 + 1))⟩
  rLen_notMem := fun h => Exists.elim h fun i hi =>
    Nat.ne_of_lt i.isLt (congrArg Fin.val hi)
  rW := ⟨r_c + 2 * 6 + 2 + 1 + 1, Nat.lt_succ_self (r_c + 2 * 6 + 2 + 1 + 1)⟩
  rW_notMem := fun h => Exists.elim h fun i hi =>
    Nat.ne_of_lt (Nat.lt_succ_of_lt i.isLt) (congrArg Fin.val hi)

/-- Decode a flat machine state into a seven-port `PhysPort` machine state along `rg` and
`decodePhysStore`. -/
abbrev decodePhysData {U V n R p_min q_min p_max q_max r_c r_p r' : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base L : ℕ) (rg : CoreFlatRegs r_c r_p r') (z : Cslib.WordRAM.Data r') :
    Cslib.WordRAM.AddressSpace.Data PhysPort r_c :=
  ⟨z.regs ∘ rg.rm ∘ rg.pack.regMap, decodePhysStore h w base L z.mem⟩

/-- Shared flat exit-framing predicate for `compilePhysToFlat`: boundedness, writes restricted to
`Finset.range L`, preservation of `[0, base)`, the `6`-word header, read-only `cfg`, and every flat
register outside `Set.range (rg.rm ∘ rg.pack.slot)`. -/
structure PhysFlatFrame {U V n R p_min q_min p_max q_max r_c r_p r' : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base L : ℕ) (rg : CoreFlatRegs r_c r_p r') (x₀ z : Cslib.WordRAM.Data r') : Prop where
  /-- All registers and memory cells of `z` remain `w`-bit bounded. -/
  bounded : z.Bounded w
  /-- Memory changes lie strictly inside `Finset.range L`. -/
  modifies : Cslib.WordRAM.Modifies (Finset.range L) x₀.mem z.mem
  /-- Every flat cell strictly below `base` is unchanged from `x₀`. -/
  below_eq : ∀ a < base, z.mem a = x₀.mem a
  /-- The `6`-word runtime length header at `[base, base + 6)` is preserved. -/
  header : HasPackHeaderAt base (physPrefixLens h w) (Cslib.WordRAM.AddressSpace.ofMem w L z.mem)
  /-- The decoded read-only `cfg` port is unchanged from `x₀`. -/
  cfg_eq : decodePhysStore h w base L z.mem .cfg = decodePhysStore h w base L x₀.mem .cfg
  /-- Every flat register outside `Set.range (rg.rm ∘ rg.pack.slot)` is unchanged from `x₀`. -/
  regs_out : ∀ j : Fin r', j ∉ Set.range (rg.rm ∘ rg.pack.slot) → z.regs j = x₀.regs j

/-- Three-instruction flat `Basis.exact` prologue loading the stored word width `w` from `cfg` slot
`2` (`base + 8`) into `rW` using `rBase`. -/
def loadCfgWidthCode {r' : ℕ} (rBase rW : Fin r') : Cslib.WordRAM.Code .exact r' :=
  .seq (.op (.const rW 8))
    (.seq (.op (.exactBin .add rW rBase rW)) (.op (.load rW rW)))

/-- `loadCfgWidthCode` does not read the CPU word width. -/
theorem loadCfgWidth_not_readsWidth {r' : ℕ} (rBase rW : Fin r') :
    ¬(loadCfgWidthCode rBase rW).ReadsWidth := by
  simp only [loadCfgWidthCode, Code.ReadsWidth, Op.exactBin, Op.ReadsWidth, not_or]
  exact ⟨False.elim, by decide, False.elim⟩

/-- Soundness of `loadCfgWidthCode`: loads `w` from `cfg` slot `2` (`base + 8`) into `rW` in `3`
steps inside `[0, L)` whenever `rBase ≠ rW` and `Fits w (base + 8)`. -/
theorem loadCfgWidth_exec {U V n R p_min q_min p_max q_max r' w base L : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {rBase rW : Fin r'} {x₀ : Cslib.WordRAM.Data r'}
    (hne : rBase ≠ rW) (hfit8 : Fits w (base + 8)) (hb0 : x₀.regs rBase = base)
    (hcfg : CfgRep h w (decodePhysStore h w base L x₀.mem .cfg)) :
    ExecBounded w L (loadCfgWidthCode rBase rW) x₀ (x₀.set rW w) 3 := by
  have h1 : 95 ≤ min 95 (L - (base + 6)) := hcfg.1
  have h8 : x₀.mem (base + 8) = w := by
    have hs : (if 2 < 95 ∧ base + 6 + 2 < L then
        (if base + 6 + 2 < L then x₀.mem (base + 6 + 2) else 0) else 0) = w :=
      hcfg.2 2 (by decide)
    rw [ite_eq_left ⟨by decide, by omega⟩, ite_eq_left (by omega)] at hs
    exact hs
  have hadd : ExecBounded w L (.op (.exactBin .add rW rBase rW))
      (x₀.set rW 8) (x₀.set rW (base + 8)) 1 :=
    ExecBounded.op (o := .exactBin .add rW rBase rW) trivial (by
      rw [Op.eval_exactBin, Cslib.WordRAM.Data.set_regs, Function.update_of_ne hne,
        Function.update_self, hb0]
      exact (Cslib.WordRAM.Data.put_of_fits hfit8).trans
        (congrArg some (Cslib.WordRAM.Data.set_set x₀ rW 8 (base + 8))))
  have hx₂r : (x₀.set rW (base + 8)).regs rW = base + 8 := Function.update_self _ _ _
  have hld := ExecBounded.load (B := .exact) (w := w) (L := L)
    (d := rW) (a := rW) (x := x₀.set rW (base + 8)) (by omega)
  rw [hx₂r, Cslib.WordRAM.Data.set_mem, h8, Cslib.WordRAM.Data.set_set] at hld
  exact (ExecBounded.const (B := .exact) (L := L) (d := rW) (x := x₀)
    ((Nat.le_add_left 8 base).trans_lt hfit8)).seq (hadd.seq hld)

/-- Shared `CoreFlatRegs` prologue setup for `coreSig` callers: runs `loadCfgWidthCode` in `3`
steps (deriving `Fits w (base + 8)` from `hL` and `hx₀`), establishes boundedness and register
preservation of `x₀.set rg.rW w`, proves boundedness and `core`-frontier coverage of the projected
`CorePort` state, and gives the `Function.extend` identity along `CorePort.toPhys`. -/
theorem CoreFlatRegs.loadCfgWidth_core {U V n R p_min q_min p_max q_max r_c r_p r' w base L : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (rg : CoreFlatRegs r_c r_p r')
    {x₀ : Cslib.WordRAM.Data r'} (hrW_ne : rg.rW ≠ rg.rLen) (hx₀ : x₀.Bounded w)
    (hb0 : x₀.regs (rg.rm rg.rBase0) = base) (hLen : x₀.regs rg.rLen = L)
    (hL : base + packOffset (physPrefixLens h w) 6 ≤ L)
    (hcfg : CfgRep h w (decodePhysStore h w base L x₀.mem .cfg)) :
    let x₃ := x₀.set rg.rW w
    let st₀ := decodePhysStore h w base L x₀.mem
    ExecBounded w L (loadCfgWidthCode (rg.rm rg.rBase0) rg.rW) x₀ x₃ 3 ∧
      x₃.Bounded w ∧
      (∀ i : Fin r_p, x₃.regs (rg.rm i) = x₀.regs (rg.rm i)) ∧
      x₃.regs rg.rLen = L ∧
      (⟨x₃.regs ∘ rg.rm ∘ rg.pack.regMap, st₀ ∘ CorePort.toPhys⟩ :
        Cslib.WordRAM.AddressSpace.Data CorePort r_c).Bounded w ∧
      coreWords h w ≤ (st₀ .core).frontier ∧
      Function.extend CorePort.toPhys (st₀ ∘ CorePort.toPhys) st₀ = st₀ := by
  intro x₃ st₀
  have h6 := packOffset_physPrefixLens h w
  have h0p : physPrefixLens h w ⟨0, by decide⟩ = 95 := rfl
  have h1p : physPrefixLens h w ⟨1, by decide⟩ = coreWords h w := rfl
  have hpre3 := loadCfgWidth_exec h (fun he => rg.rW_notMem ⟨_, he⟩)
    ((show base + 8 ≤ L by omega).trans_lt (hLen.symm.le.trans_lt (hx₀.1 rg.rLen))) hb0 hcfg
  have hx₃_bd := hpre3.bounded hx₀
  have hhost_bd := AddressSpace.ofMem_bounded (fr := L) fun a _ => hx₀.2 a
  exact ⟨hpre3, hx₃_bd, fun i => Function.update_of_ne (fun he => rg.rW_notMem ⟨i, he⟩) _ _,
    (Function.update_of_ne hrW_ne.symm _ _).trans hLen,
    ⟨fun _ => hx₃_bd.1 _, fun | .cfg => hhost_bd.slice _ _ | .core => hhost_bd.slice _ _⟩,
    le_min le_rfl (show coreWords h w ≤ L - (base + (6 + 95)) by omega),
    funext fun p => (Classical.em (p ∈ Set.range CorePort.toPhys)).elim
      (fun ⟨q, hq⟩ => hq ▸ CorePort.toPhys_injective.extend_apply _ _ q)
      (Function.extend_apply' _ _ p)⟩

private theorem codeExecPeak_fixed_eq {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {B : Basis} {r w bound : ℕ} {c : AddressSpace.Code σ B r} {x : AddressSpace.Data ι r}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hfix : ∀ t, (σ t).canGrow = false ∧ (σ t).canShrink = false)
    (hc : CodeExecPeak w c x post bound) :
    ∃ y pk, post y pk ∧
      (∀ t, (y.addressSpaces t).frontier = (x.addressSpaces t).frontier) ∧
      (∀ t, pk t = (x.addressSpaces t).frontier) ∧
      CodeExecPeak w c x (fun z p => z = y ∧ p = pk) bound := by
  obtain ⟨y, pk, hpost, heq⟩ := hc.exists_eq_post
  obtain ⟨_, _, ⟨_, _, _, hpk⟩, hle⟩ :=
    heq.program_halts.frontier_le_of_not_canGrow.exists_post
  exact ⟨y, pk, hpost, fun t => heq.frontier_eq (fun _ _ h => h.1) (hfix t).1 (hfix t).2,
    fun t => (congrFun hpk.symm t).trans (hle t (hfix t).1).2, heq⟩

private theorem codeExecDist_tighten_fixed {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {B : Basis} {r w : ℕ} {c : AddressSpace.Code σ B r} {x : AddressSpace.Data ι r}
    {peakBound : ι → ℕ} {T : ℝ≥0∞} {μ : PMF (AddressSpace.Data ι r)}
    (hfix : ∀ t, (σ t).canGrow = false ∧ (σ t).canShrink = false)
    (h : CodeExecDist w c x peakBound T μ) :
    CodeExecDist w c x (fun t => (x.addressSpaces t).frontier) T μ ∧
      ∀ y ∈ μ.support, ∀ t, (y.addressSpaces t).frontier = (x.addressSpaces t).frontier := by
  have hbind {u : AddressSpace.Data ι r} {μ₁ : PMF (AddressSpace.Data ι r)}
      {μ₂ : AddressSpace.Data ι r → PMF (AddressSpace.Data ι r)}
      (h₁ : ∀ y ∈ μ₁.support, ∀ t, (y.addressSpaces t).frontier = (u.addressSpaces t).frontier)
      (h₂ : ∀ y ∈ μ₁.support, ∀ z ∈ (μ₂ y).support,
        ∀ t, (z.addressSpaces t).frontier = (y.addressSpaces t).frontier) :
      ∀ z ∈ (μ₁.bind μ₂).support,
        ∀ t, (z.addressSpaces t).frontier = (u.addressSpaces t).frontier := fun _ hz t => by
    obtain ⟨y, hy, hzy⟩ := (PMF.mem_support_bind_iff ..).mp hz
    exact (h₂ y hy _ hzy t).trans (h₁ y hy t)
  induction h with
  | of_codeExecPeak hd =>
    obtain ⟨_, _, ⟨rfl, _⟩, hyfr, hpk, heq⟩ := codeExecPeak_fixed_eq hfix hd
    exact ⟨.of_codeExecPeak (heq.mono (fun _ _ ⟨hz, hp⟩ =>
        ⟨hz, fun t => ((congrFun hp t).trans (hpk t)).le⟩) le_rfl),
      fun _ hz => (PMF.mem_support_pure_iff _ _).mp hz ▸ hyfr⟩
  | rand _ hfit =>
    refine ⟨.rand (fun _ => le_rfl) hfit, fun _ hz _ => ?_⟩
    obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    rfl
  | mono _ hT ih => exact ⟨ih.1.mono hT, ih.2⟩
  | seq _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.seq fun y hy => (ih₂ y hy).1.mono_peak fun t => (ih₁.2 y hy t).le,
      hbind ih₁.2 fun y hy => (ih₂ y hy).2⟩
  | branch_pos hc _ ih => exact ⟨.branch_pos hc ih.1, ih.2⟩
  | branch_neg hc _ ih => exact ⟨.branch_neg hc ih.1, ih.2⟩
  | loop_iter hc _ _ ih₁ ih₂ =>
    exact ⟨.loop_iter hc ih₁.1 fun y hy => (ih₂ y hy).1.mono_peak fun t => (ih₁.2 y hy t).le,
      hbind ih₁.2 fun y hy => (ih₂ y hy).2⟩
  | loopUntil_iter hc _ _ ih₁ ih₂ =>
    exact ⟨.loopUntil_iter hc ih₁.1 (fun y hy => (ih₂ y hy).1.mono_peak fun t => (ih₁.2 y hy t).le),
      hbind ih₁.2 fun y hy => (ih₂ y hy).2⟩
  | @loop_geometric cond _ _ I Q μ_body _ _ _ u hp _ hB hinv hpx _ hx ih =>
    let g (v : AddressSpace.Data ι r) : Prop := cond.Holds ⟨v.regs, fun _ => 0⟩
    let F (v : AddressSpace.Data ι r) : Prop :=
      ∀ t, (v.addressSpaces t).frontier = (u.addressSpaces t).frontier
    have hinv' : ∀ z, I z ∧ F z → g z → ∀ y ∈ (μ_body z).support,
        LoopStateInv g (fun v => I v ∧ F v) (fun v => Q v ∧ F v) y := fun z ⟨hI, hF⟩ hc y hy =>
      have hFy : F y := fun t => ((ih z hI hc).2 y hy t).trans (hF t)
      Or.imp (fun ⟨a, b⟩ => ⟨a, b, hFy⟩) (fun ⟨a, b⟩ => ⟨a, b, hFy⟩) (hinv z hI hc y hy)
    have hx' : LoopStateInv g (fun v => I v ∧ F v) (fun v => Q v ∧ F v) u :=
      Or.imp (fun ⟨a, b⟩ => ⟨a, b, fun _ => rfl⟩) (fun ⟨a, b⟩ => ⟨a, b, fun _ => rfl⟩) hx
    refine ⟨.loop_geometric (fun v => I v ∧ F v) (fun v => Q v ∧ F v) hp
        (fun z ⟨hI, hF⟩ hc => (ih z hI hc).1.mono_peak fun t => (hF t).le)
        (fun z hz => hB z hz.1) hinv' (fun z hz => hpx z hz.1) (fun _ _ => le_rfl) hx',
      fun y hy => ?_⟩
    obtain ⟨⟨_, _, hFy⟩, _⟩ := mem_support_loopExit hp hinv' (fun z hz => hpx z hz.1) hx' hy
    exact hFy

private theorem physFlat_entry {U V n R p_min q_min p_max q_max r_c r_p r' w base L : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (rg : CoreFlatRegs r_c r_p r') {x₀ : Cslib.WordRAM.Data r'}
    (hx₀ : x₀.Bounded w) (hLen : x₀.regs rg.rLen = L)
    (hhdr : HasPackHeaderAt base (physPrefixLens h w) (AddressSpace.ofMem w L x₀.mem)) :
    let lp := physPrefixLens h w
    let x₁ := packDecodeAt () base lp rg.pack
      ⟨x₀.regs ∘ rg.rm, fun () => AddressSpace.ofMem w L x₀.mem⟩
    let x_p := decodePhysData h w base L rg x₀
    x_p.embedPort PhysPort.toPack x₁.addressSpaces = x₁ ∧
      base + packOffset lp 6 ≤ L ∧
      Fits w (base + packOffset lp 6 + AddressSpace.embedPeak PhysPort.toPack x₁.addressSpaces
        (fun p => (x_p.addressSpaces p).frontier) (.inr ())) := by
  intro lp x₁ x_p
  have h1 : base + packOffset lp 6 ≤ L := hhdr.1
  have hfitL : Fits w L := hLen.symm.le.trans_lt (hx₀.1 rg.rLen)
  refine ⟨AddressSpace.Data.ext rfl <| funext fun j =>
      (Classical.em (j ∈ Set.range PhysPort.toPack)).elim
        (fun ⟨p, hp⟩ => hp ▸ (physToPack_inj.extend_apply _ _ p).trans (by cases p <;> rfl))
        (Function.extend_apply' _ _ j), h1, ?_⟩
  rw [show (Sum.inr () : Fin 6 ⊕ Unit) = PhysPort.toPack .rKeys from rfl,
    embedPeak_apply_self physToPack_inj]
  exact (congrArg (base + packOffset lp 6 + ·)
    (Nat.min_self (L - (base + packOffset lp 6)))).le.trans_lt
    ((Nat.add_sub_cancel' h1).le.trans_lt hfitL)

private theorem physFlat_exit {U V n R p_min q_min p_max q_max r_c r_p r' w base L : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (rg : CoreFlatRegs r_c r_p r') {x₀ : Cslib.WordRAM.Data r'}
    {y₁ : AddressSpace.Data (Fin 6 ⊕ Unit) r_c} {y₂ : AddressSpace.Data Unit r_p}
    (hx₀ : x₀.Bounded w) (h1 : base + packOffset (physPrefixLens h w) 6 ≤ L)
    (hyfr : (y₂.addressSpaces ()).frontier = L)
    (hreg : ∀ c, y₂.regs (rg.pack.regMap c) = y₁.regs c)
    (hout : ∀ r, r ∉ Set.range rg.pack.slot → y₂.regs r = x₀.regs (rg.rm r))
    (hexit : PackExitRelAt () physPrefixSig base (physPrefixLens h w)
      (fun () => AddressSpace.ofMem w L x₀.mem) y₁.addressSpaces y₂.addressSpaces)
    (hzbd : (embedFlat rg.rm L x₀ y₂).Bounded w) :
    decodePhysData h w base L rg (embedFlat rg.rm L x₀ y₂) =
        ⟨y₁.regs, fun p => y₁.addressSpaces p.toPack⟩ ∧
      PhysFlatFrame h w base L rg x₀ (embedFlat rg.rm L x₀ y₂) := by
  let lp := physPrefixLens h w
  have hybd := hexit.bounded () (AddressSpace.ofMem_bounded (fr := L) fun a _ => hx₀.2 a)
  have hy_eq : AddressSpace.ofMem w L (embedFlat rg.rm L x₀ y₂).mem = y₂.addressSpaces () :=
    AddressSpace.ext_of_zero_above (fun a (ha : L ≤ a) => ite_eq_right (Nat.not_lt_of_ge ha))
      hybd.2 (hexit.width_eq ()).symm hyfr.symm
      (fun a (ha : a < L) => (ite_eq_left ha).trans (ite_eq_left ha))
  refine ⟨AddressSpace.Data.ext
      (funext fun c => (embedFlat_regs_apply rg.rm_inj (rg.pack.regMap c)).trans (hreg c))
      (funext fun p => ?_),
    ⟨hzbd, fun _ ha => ite_eq_right (mt Finset.mem_range.mpr ha), fun a ha => ?_,
      Eq.mpr (congrArg (HasPackHeaderAt base lp) hy_eq) hexit.header,
      (congrArg (fun b => b.slice (base + packOffset lp (0 : Fin 6).val) (lp 0)) hy_eq).trans
        (hexit.prefix_preserved 0 rfl),
      fun j hj => (Classical.em (j ∈ Set.range rg.rm)).elim
        (fun ⟨i, hi⟩ => hi ▸ (embedFlat_regs_apply rg.rm_inj i).trans
          (hout i fun ⟨s, hs⟩ => hj ⟨s, (congrArg rg.rm hs).trans hi⟩))
        embedFlat_regs_of_notMem⟩⟩
  · dsimp only [decodePhysData, decodePhysStore]
    rw [hy_eq]
    cases p with
    | cfg | core | rootPref | bridgeSeed | overflowCnt | overflowSlots =>
      exact hexit.prefix_eq _
    | rKeys =>
      exact (congrArg (fun m => (y₂.addressSpaces ()).slice (base + packOffset lp 6)
        (m - (base + packOffset lp 6))) hyfr.symm).trans hexit.tail_eq
  · have haL : a < L := ha.trans_le ((Nat.le_add_right _ _).trans h1)
    exact (ite_eq_left haL).trans ((hexit.below_eq a ha).trans (ite_eq_left haL))

/-- Computably lower a seven-port `physSig` program into the `Sum.elim` signature via
`Code.mapPort`, wrap it with `packWithHeaderAt` (`k = 6`), and lower to flat `Cslib.WordRAM.Code`
via `Code.toFlat`. -/
def compilePhysToFlat {B : Basis} {r_c r_p r' : ℕ}
    (φ : exactAdditive.Simulates B) (rg : CoreFlatRegs r_c r_p r')
    (code : Cslib.WordRAM.AddressSpace.Code physSig B r_c) : Cslib.WordRAM.Code B r' :=
  (packWithHeaderAt (σ := flatHostSig) () physPrefixSig physPrefixSig_le_fixed
    physPrefixSig_le_fixed φ rg.pack rg.rBase0
    (code.mapPort PhysPort.toPack physSig_le_packed)).toFlat le_rfl rg.rm rg.rLen rg.rW

/-- `compilePhysToFlat` preserves `¬ReadsWidth`. -/
theorem compilePhysToFlat_not_readsWidth {B : Basis} {r_c r_p r' : ℕ}
    (φ : exactAdditive.Simulates B) (rg : CoreFlatRegs r_c r_p r')
    {code : Cslib.WordRAM.AddressSpace.Code physSig B r_c} (hc : ¬code.ReadsWidth) :
    ¬(compilePhysToFlat φ rg code).ReadsWidth :=
  mt (Cslib.WordRAM.AddressSpace.Code.readsWidth_toFlat ..).mp
    (packWithHeaderAt_not_readsWidth () physPrefixSig _ _ φ rg.pack rg.rBase0
      (mt (Cslib.WordRAM.AddressSpace.Code.readsWidth_mapPort ..).mp hc))

/-- Deterministic flat soundness of `compilePhysToFlat`: runs in at most `26 + 3 * T` steps inside
`[0, L)`, decodes back to a post-state `y_p` via `decodePhysData`, and satisfies `PhysFlatFrame`
(modifying only `Finset.range L` and preserving `[0, base)`, the `6`-word header, `cfg`, and every
flat register outside `Set.range (rg.rm ∘ rg.pack.slot)`). -/
theorem compilePhysToFlat_execBounded {U V n R p_min q_min p_max q_max : ℕ}
    {B : Basis} {r_c r_p r' w base L T : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (φ : exactAdditive.Simulates B) (rg : CoreFlatRegs r_c r_p r')
    {code : Cslib.WordRAM.AddressSpace.Code physSig B r_c}
    {x₀ : Cslib.WordRAM.Data r'}
    {post : Cslib.WordRAM.AddressSpace.Data PhysPort r_c → (PhysPort → ℕ) → Prop}
    (hx₀ : x₀.Bounded w)
    (hb0 : x₀.regs (rg.rm rg.rBase0) = base)
    (hLen : x₀.regs rg.rLen = L) (hW : x₀.regs rg.rW = w)
    (hhdr : HasPackHeaderAt base (physPrefixLens h w)
      (Cslib.WordRAM.AddressSpace.ofMem w L x₀.mem))
    (hcode : CodeExecPeak w code (decodePhysData h w base L rg x₀) post T) :
    ∃ (y_p : Cslib.WordRAM.AddressSpace.Data PhysPort r_c) (pk : PhysPort → ℕ)
      (z : Cslib.WordRAM.Data r'),
      post y_p pk ∧
      ExecBounded w L (compilePhysToFlat φ rg code) x₀ z (26 + 3 * T) ∧
      decodePhysData h w base L rg z = y_p ∧
      PhysFlatFrame h w base L rg x₀ z := by
  let x₂ : AddressSpace.Data Unit r_p := ⟨x₀.regs ∘ rg.rm, fun () => AddressSpace.ofMem w L x₀.mem⟩
  let x₁ := packDecodeAt () base (physPrefixLens h w) rg.pack x₂
  obtain ⟨hemb, h1, hfit⟩ := physFlat_entry h rg hx₀ hLen hhdr
  obtain ⟨y_p, pk, hpost, -, hpk_eq, heq⟩ :=
    codeExecPeak_fixed_eq (fun p => by cases p <;> exact ⟨rfl, rfl⟩) hcode
  have hmap := heq.mapPort PhysPort.toPack physToPack_inj physSig_le_packed x₁.addressSpaces
  rw [show (decodePhysData h w base L rg x₀).embedPort PhysPort.toPack x₁.addressSpaces = x₁ from
    hemb] at hmap
  have hpk := packWithHeaderAt_execPeak (σ := flatHostSig) (x₂ := x₂) () physPrefixSig
    physPrefixSig_le_fixed physPrefixSig_le_fixed φ rg.pack rg.rBase0_notMem hb0 hhdr hmap
    (fun _ _ ⟨_, _, ⟨_, hpe₀⟩, _, hpe⟩ => by rwa [hpe, hpe₀, funext hpk_eq])
  obtain ⟨y₂, _, ⟨_, _, ⟨_, _, ⟨hy_p, _⟩, hy₁, _⟩, hreg, hout, hexit, _⟩, hpk_eq₂⟩ :=
    hpk.exists_eq_post
  have hyfr : (y₂.addressSpaces ()).frontier = L :=
    hpk_eq₂.frontier_eq (fun _ _ hp => hp.1) rfl rfl
  obtain ⟨_, _, ⟨hy₂, _⟩, hex, _⟩ :=
    AddressSpace.Code.toFlat_execBounded (L := L) (x := x₂) (x₀ := x₀) le_rfl rg.rm_inj
      rg.rLen_notMem rg.rW_notMem rfl (fun _ => rfl) (fun _ ha => (ite_eq_left ha).symm)
      (fun _ _ _ => hLen) (fun _ _ _ => hW) hpk_eq₂
  rw [hy₂] at hex
  obtain ⟨hdec, hfrm⟩ := physFlat_exit h rg hx₀ h1 hyfr hreg hout hexit (hex.bounded hx₀)
  refine ⟨y_p, pk, embedFlat rg.rm L x₀ y₂, hpost, hex, hdec.trans ?_, hfrm⟩
  rw [hy₁, hy_p]
  exact AddressSpace.Data.ext rfl (funext fun p => physToPack_inj.extend_apply _ _ p)

/-- Distributional flat soundness of `compilePhysToFlat`: runs in at most `26 + 3 * T` expected
steps inside `[0, L)` and couples the flat exit distribution `ν` to `μ` along `decodePhysData` via
`RepInv` with `PhysFlatFrame` on every supported outcome. Because every `physSig` port is
non-resizable, `peakBound` is tightened internally to the initial frontiers with no extra bound
premise on `peakBound .rKeys`. -/
theorem compilePhysToFlat_execDist {U V n R p_min q_min p_max q_max : ℕ}
    {B : Basis} {r_c r_p r' w base L : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (φ : exactAdditive.Simulates B) (rg : CoreFlatRegs r_c r_p r')
    {code : Cslib.WordRAM.AddressSpace.Code physSig B r_c}
    {x₀ : Cslib.WordRAM.Data r'} {peakBound : PhysPort → ℕ} {T : ℝ≥0∞}
    {μ : PMF (Cslib.WordRAM.AddressSpace.Data PhysPort r_c)}
    (hx₀ : x₀.Bounded w)
    (hb0 : x₀.regs (rg.rm rg.rBase0) = base)
    (hLen : x₀.regs rg.rLen = L) (hW : x₀.regs rg.rW = w)
    (hhdr : HasPackHeaderAt base (physPrefixLens h w)
      (Cslib.WordRAM.AddressSpace.ofMem w L x₀.mem))
    (hcode : CodeExecDist w code (decodePhysData h w base L rg x₀) peakBound T μ) :
    ∃ ν : PMF (Cslib.WordRAM.Data r'),
      ExecCodeDistBounded w L (compilePhysToFlat φ rg code) x₀ ν (26 + 3 * T) ∧
      RepInv ν μ (decodePhysData h w base L rg) (PhysFlatFrame h w base L rg x₀) := by
  let x₂ : AddressSpace.Data Unit r_p := ⟨x₀.regs ∘ rg.rm, fun () => AddressSpace.ofMem w L x₀.mem⟩
  let x₁ := packDecodeAt () base (physPrefixLens h w) rg.pack x₂
  obtain ⟨hemb, h1, hfit⟩ := physFlat_entry h rg hx₀ hLen hhdr
  have htight := (codeExecDist_tighten_fixed (fun p => by cases p <;> exact ⟨rfl, rfl⟩) hcode).1
  have hmap := htight.mapPort PhysPort.toPack physToPack_inj physSig_le_packed x₁.addressSpaces
  rw [show (decodePhysData h w base L rg x₀).embedPort PhysPort.toPack x₁.addressSpaces = x₁ from
    hemb] at hmap
  obtain ⟨μ₂, hpk, hrep⟩ := packWithHeaderAt_execDist (σ := flatHostSig) (x₂ := x₂) ()
    physPrefixSig physPrefixSig_le_fixed physPrefixSig_le_fixed φ rg.pack rg.rBase0_notMem
    hb0 hhdr hfit hmap
  have hfr₂ := (codeExecDist_tighten_fixed (fun () => ⟨rfl, rfl⟩) hpk).2
  have hflat := AddressSpace.Code.toFlat_execCodeDistBounded (L := L) (x := x₂) (x₀ := x₀)
    le_rfl rg.rm_inj rg.rLen_notMem rg.rW_notMem rfl (fun _ => rfl)
    (fun _ ha => (ite_eq_left ha).symm) (fun _ _ _ => hLen) (fun _ _ _ => hW) hpk
  have hbd := hflat.toExecCodeDist.bounded hx₀
  let proj : AddressSpace.Data (Fin 6 ⊕ Unit) r_c → AddressSpace.Data PhysPort r_c :=
    fun d => ⟨d.regs, fun p => d.addressSpaces p.toPack⟩
  have hrep' := hrep.map (g₁ := embedFlat rg.rm L x₀) (g₂ := proj)
    (rep := decodePhysData h w base L rg) (inv := PhysFlatFrame h w base L rg x₀)
    fun y₂ hy₂ ⟨hout, hexit⟩ => physFlat_exit h rg hx₀ h1 (hfr₂ y₂ hy₂ ()) (fun _ => rfl)
      hout hexit (hbd _ ((PMF.mem_support_map_iff ..).mpr ⟨y₂, hy₂, rfl⟩))
  have hproj : (μ.map (AddressSpace.Data.embedPort PhysPort.toPack x₁.addressSpaces)).map proj =
      μ := by
    rw [PMF.map_comp, show proj ∘ AddressSpace.Data.embedPort PhysPort.toPack x₁.addressSpaces =
      id from funext fun _ => AddressSpace.Data.ext rfl
        (funext fun p => physToPack_inj.extend_apply _ _ p), PMF.map_id]
  exact ⟨μ₂.map (embedFlat rg.rm L x₀),
    hflat.mono (le_of_eq (congrArg (· + 3 * T) (Nat.cast_ofNat : ((26 : ℕ) : ℝ≥0∞) = 26))),
    ⟨hrep'.map_eq.trans hproj, hrep'.support_inv⟩⟩

section LoadCfgSlice

open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.WordRAM.Realization

/-- Non-exposed `Store.Prog coreSig` reading `m` contiguous words `[off, off + m)` from
`CorePort.cfg` (`m` store operations, zero writes). -/
def loadCfgSlice : (m : ℕ) → ℕ → Store.Prog coreSig (Fin m → ℕ)
  | 0, _ => pure Fin.elim0
  | m + 1, off => do
    let v ← Store.read .cfg off
    let rest ← loadCfgSlice m (off + 1)
    pure (Fin.cons v rest)

private theorem cons_cfg_eq (f : ℕ → ℕ) (m off : ℕ) :
    Fin.cons (f off) (fun i : Fin m => f (off + 1 + i.val)) =
      fun i : Fin (m + 1) => f (off + i.val) :=
  funext (Fin.cases (by simp only [Fin.cons_zero, Fin.val_zero, Nat.add_zero]) fun i => by
    simp only [Fin.cons_succ, Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 i.val])

/-- Because `coreSig` marks `.cfg` read-only and `.core` fixed-size read-write, every
`Store.Prog coreSig` keeps pointwise `Store.peak` equal to the initial port frontier. -/
theorem coreSig_peak_eq {α : Type} (p : Store.Prog coreSig α)
    (s : AddressSpaceStore CorePort) (t : CorePort) :
    Store.peak p s t = (s t).frontier :=
  Store.peak_eq_of_not_canGrow p s (by cases t <;> rfl)

/-- Exact result, state, unit-charge cost (`m`), and peak-frontier equations for `loadCfgSlice`. -/
theorem loadCfgSlice_run (m off : ℕ) (s : AddressSpaceStore CorePort) :
    (Store.spec coreSig 0).clientResult s (loadCfgSlice m off) =
      (fun i : Fin m => (s .cfg).mem (off + i.val)) ∧
    (Store.spec coreSig 0).clientState s (loadCfgSlice m off) = s ∧
    Store.cost (loadCfgSlice m off) s = m ∧
    ∀ t, Store.peak (loadCfgSlice m off) s t = (s t).frontier := by
  induction m generalizing off with
  | zero => exact ⟨funext fun i => i.elim0, rfl, rfl, fun _ => rfl⟩
  | succ m ih =>
    obtain ⟨hr, hs, hc, -⟩ := ih (off + 1)
    let k : (Fin m → ℕ) → Store.Prog coreSig (Fin (m + 1) → ℕ) :=
      fun rest => pure (Fin.cons ((s .cfg).mem off) rest)
    refine ⟨?_, ?_, ?_, coreSig_peak_eq _ s⟩
    · change (Store.spec coreSig 0).clientResult s (loadCfgSlice m (off + 1) >>= k) = _
      rw [StateTransitionSpec.clientResult_bind, hr]
      exact cons_cfg_eq (s .cfg).mem m off
    · change (Store.spec coreSig 0).clientState s (loadCfgSlice m (off + 1) >>= k) = s
      rw [StateTransitionSpec.clientState_bind, hs]
      rfl
    · change 1 + Store.cost ((loadCfgSlice m (off + 1)).bind k) s = m + 1
      rw [Store.cost_bind, hc]
      change 1 + (m + 0) = m + 1
      omega

/-- Read-only `Store.StoreTriple` (`cost = m`, empty footprint) for `loadCfgSlice m off`. -/
theorem loadCfgSlice_triple {w : ℕ} (m off : ℕ) (s : AddressSpaceStore CorePort)
    (hfr : off + m ≤ (s .cfg).frontier)
    (hfit : ∀ i < m, Fits w ((s .cfg).mem (off + i))) :
    Store.StoreTriple w s (loadCfgSlice m off) m (StoreFootprint.only ∅)
      fun c s' => c = (fun i : Fin m => (s .cfg).mem (off + i.val)) ∧ s' = s := by
  induction m generalizing off with
  | zero => exact Store.StoreTriple.pure ⟨funext fun i => i.elim0, rfl⟩
  | succ m ih =>
    refine Store.StoreTriple.read_bind (by omega)
      (by simpa only [Nat.add_zero] using hfit 0 (Nat.succ_pos m)) ?_
    exact Store.StoreTriple.bind
      (ih (off + 1) (by omega) fun i hi => by
        simpa only [Nat.add_assoc, Nat.add_comm 1 i] using hfit (i + 1) (by omega))
      (fun rest s' ⟨hrest, hs'⟩ =>
        Store.StoreTriple.pure ⟨hrest ▸ cons_cfg_eq (s .cfg).mem m off, hs'⟩)
      (fun _ => Set.Subset.rfl) Set.Subset.rfl
      (fun _ => Set.Subset.rfl) Set.Subset.rfl (Nat.add_zero m).le

private theorem loadCfgSlice_valid_of_history {w : ℕ} :
    ∀ (m off : ℕ) (s : AddressSpaceStore CorePort),
      (Store.spec coreSig w).ValidHistory s
        ((Store.spec coreSig w).clientHistory s (loadCfgSlice m off)) →
      ∀ i : Fin m, off + i.val < (s .cfg).frontier ∧ Fits w ((s .cfg).mem (off + i.val))
  | 0, _, _, _, i => i.elim0
  | m + 1, off, s, hv, i => by
    obtain ⟨⟨ha, hfv⟩, hv_tail⟩ := hv
    have hrec := loadCfgSlice_valid_of_history m (off + 1) s
      ((Store.validHistory_bind w (loadCfgSlice m (off + 1)) _ s).mp hv_tail).1
    refine Fin.cases ⟨ha, hfv⟩ (fun j => ?_) i
    simpa only [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 j.val] using hrec j

attribute [local irreducible] loadCfgSlice

/-- Uniform `Store.Realizes coreSig .exact` (`work = 0`, `0` extra scratch, `2` ops/word)
certificate for `loadCfgSlice (m + 1) off` under `Fits w (off + m)`. -/
theorem realizes_loadCfgSlice (m off : ℕ) :
    Store.Realizes coreSig .exact (fun _ : Unit => loadCfgSlice (m + 1) off)
      (WordEncoding.encode (α := Unit)) (Function.Embedding.refl (Fin (m + 1) → ℕ))
      (fun w _ _ => Fits w (off + m)) (fun _ _ => 0) := by
  refine ⟨0, 2, fun _ tmp =>
      emitCfgWords (m + 1) (fun i => off + i.val) (tmp ∘ Fin.castAdd (0 + 1)),
    fun _ tmp hi _ => ⟨emitCfgWords_not_readsWidth _ _ _,
      fun w _ x _ _ (hfit : Fits w (off + m)) hv => ?_⟩⟩
  obtain ⟨hr, hs, hc, hp⟩ := loadCfgSlice_run (m + 1) off x.addressSpaces
  obtain ⟨y, hy, hys, hyout, hyfr⟩ := emitCfgWords_exec (w := w) (m + 1) (fun i => off + i.val)
    (tmp ∘ Fin.castAdd (0 + 1)) x (hi.comp (Fin.castAdd_injective _ _))
    (fun i => (show off + i.val ≤ off + m by omega).trans_lt hfit)
    (loadCfgSlice_valid_of_history (m + 1) off x.addressSpaces hv)
  exact ⟨y, CodeExecPeak.mono hy
      (fun _ _ ⟨hz, hpk⟩ => And.intro hz fun t => ((hpk t).trans (hp t).symm).le)
      (Nat.mul_le_mul_left 2 (hc.symm.le.trans (Nat.le_succ _))),
    hys.trans (hs.symm.trans (Store.clientState_width w (loadCfgSlice (m + 1) off) _).symm),
    fun i => (hyout i).trans (congrFun (hr.symm.trans
      (Store.clientResult_width w (loadCfgSlice (m + 1) off) _).symm) i),
    fun j hj => hyfr j fun i => hj (Fin.castAdd (0 + 1) i)⟩

/-- Under `CfgRep h w (s .cfg)` with `U ≤ 2 ^ w` and `V ≤ 2 ^ w`, `cfgWords` fits in `w` bits and
`loadCfgSlice m off` satisfies its read-only `Store.StoreTriple` whenever `off + m ≤ cfgWords`. -/
theorem loadCfgSlice_of_cfgRep {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) (m off : ℕ) (hle : off + m ≤ cfgWords)
    {s : AddressSpaceStore CorePort} (hcfg : CfgRep h w (s .cfg)) :
    Fits w cfgWords ∧
    Store.StoreTriple w s (loadCfgSlice m off) m (StoreFootprint.only ∅)
      (fun c s' => c = (fun i : Fin m => (s .cfg).mem (off + i.val)) ∧ s' = s) :=
  ⟨(physPrefixLens_le_fullSpaceWords h w ⟨0, by decide⟩).trans_lt
      (fits_fullSpaceWords (w := w) h hU hV).2,
   loadCfgSlice_triple (w := w) m off s (hle.trans hcfg.1) fun i hi =>
     (hcfg.2 (off + i) (by omega)).le.trans_lt (canonicalCfgWord_fits h hU hV (off + i))⟩

/-- Every word index in `subtreeStepModSet h w 0` lies strictly below `totalSpaceWords h w`. -/
theorem subtreeStepModSet_lt_totalSpaceWords {U V n R p_min q_min p_max q_max w idx : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hm : idx ∈ subtreeStepModSet h w 0) : idx < totalSpaceWords h w :=
  have hst_eq := (canonical_streamBase_add_eq (w := w) (base := 0) h).trans (Nat.zero_add _)
  hm.elim (fun h1 => h1.2.trans_le ((Nat.le_add_right _ _).trans
    ((Nat.le_add_right _ _).trans_eq hst_eq))) (fun h2 => h2.2.trans_eq hst_eq)

/-- Lift a frontier-preserving `Memory.FramedTriple` on `CorePort.core` whose footprint `M` lies in
`[0, totalSpaceWords h w)` to a `Store.StoreTriple` preserving `CorePort.cfg`, port width, port
frontier, and `[totalSpaceWords h w, (s .core).frontier)`, together with its width-`0` frontier
bound and exact `Store.cost = memoryCost` identity. -/
theorem onPort_core_step {U V n R p_min q_min p_max q_max w c : ℕ} {α : Type}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {s : AddressSpaceStore CorePort} {p : Memory.Prog α} {M : Set ℕ}
    {Q : α → Memory.State → Prop}
    (hw : (s .core).width = w) (hwf : Memory.WellFormed w ⟨(s .core).mem, (s .core).frontier⟩)
    (hM : ∀ idx ∈ M, idx < totalSpaceWords h w)
    (hft : Memory.FramedTriple w ⟨(s .core).mem, (s .core).frontier⟩ p c M Q)
    (hQfr : ∀ r t, Q r t → t.frontier = (s .core).frontier) :
    ((Memory.spec 0).clientState ⟨(s .core).mem, (s .core).frontier⟩ p).frontier ≤
      (s .core).frontier ∧
    Store.cost (Store.onPort (σ := coreSig) .core rfl p) s =
      memoryCost p ⟨(s .core).mem, (s .core).frontier⟩ ∧
    Store.StoreTriple w s (Store.onPort (σ := coreSig) .core rfl p) c
      (StoreFootprint.only {.core}) fun r s' =>
        s' .cfg = s .cfg ∧ (s' .core).width = w ∧ (s' .core).frontier = (s .core).frontier ∧
        (∀ idx, totalSpaceWords h w ≤ idx → idx < (s .core).frontier →
          (s' .core).mem idx = (s .core).mem idx) ∧
        Q r ⟨(s' .core).mem, (s' .core).frontier⟩ := by
  obtain ⟨hv_m, _, _, hq0⟩ := Memory.framedTriple_iff.mp hft
  have hfr_w := (hQfr _ _ hq0).le
  have hof := Store.StoreTriple.of_framedTriple (σ := coreSig) CorePort.core rfl hw
    (fun idx _ => hwf.mem_fits idx) hft (fun r t hq => (hQfr r t hq).le)
  obtain ⟨hv, hc, hms, hoth, hmod, hq⟩ := Store.storeTriple_iff.mp hof
  refine ⟨by rwa [← Cslib.WordRAM.Realization.clientState_width w],
    (Store.cost_onPort (σ := coreSig) CorePort.core rfl w p s hw.ge hv_m hfr_w).trans
      (memoryCost_eq_totalCost 0 p _).symm,
    Store.storeTriple_iff.mpr ⟨hv, hc, hms, hoth .cfg (by decide),
      (hms.width_eq .core).trans hw, hms.frontier_eq .core (Set.notMem_empty _),
      fun idx hlo hhi => hmod.mem_eq_of_not_mem hhi fun hm =>
        Nat.not_lt_of_ge hlo (hM idx hm), hq⟩⟩

end LoadCfgSlice

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout

end
