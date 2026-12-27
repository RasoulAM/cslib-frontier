/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Ports
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.ExecBranch
import CslibFrontier.Computability.WordRAM.AddressSpace.LiftRand
import CslibFrontier.Computability.WordRAM.AddressSpace.MapPort
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.ExecLoop

/-!
# Four-Word Multi-Port Subtree Seed Sampling and Flat Distributional Lowering

Original formalization infrastructure for the subconstant-redundancy dynamic dictionary
([LiLiangYuZhou2024], `arXiv:2310.20536v1`, Algorithm 4 (`Rehash`) in Section 5.5). Replaces the
`24`-word `SubtreeSampleInput` record and external `frontier` register of
`exists_sampleSubtreeSeeds_code` with a `4`-word runtime argument record `SampleSubtreeArgs`
(`lvl0`, `rootNode`, `len`, `useAlt`), loading `coreWords h w` (slot `36`) and the `19` remaining
static `base = 0` configuration and `coreRadixBases` words from read-only `CorePort.cfg` (plus
`0` for `scratchBase`, `41` prologue steps total):

1. **Two-port distributional emitter (`exists_sampleSubtreeSeeds_core`)**: runs `emitCfgWords`
   (`40` steps) and one `.const 0` (`1` step), sets the callee frontier register to `coreWords h w`
   (so `Fits w (x.addressSpaces .core).frontier` is not required), derives
   `c.len ≤ workMaxSubtreeItems P` and `RadixScratchValid` internally from
   `ancestorsGood_invariants_pos`, `nHigh_le_workMax`, and `coreRadixBases_valid`, and lifts
   `exists_sampleSubtreeSeeds_code` onto `CorePort.core` via `Code.ofCode` and
   `CodeExecDist.of_execCodeDistBounded`. Preserves the relaxed level-`1` window
   `[nLow 1 - 2 * delta 1, nHigh 1]`, the `c.lvl0 = 1 → P.nLow 1 ≤ c.len`-guarded
   `subtreeSeedDensity` law, `Data.Bounded`, `¬ReadsWidth`, and all-address memory framing
   (combining `SampleSubtreeSeedsPost.mem_frame` with `ExecCodeDistBounded.mem_eq_of_ge`).
2. **Flat distributional emitter (`exists_sampleSubtreeSeeds_flat`)**: embeds the `coreSig`
   emitter into `physSig` along `CorePort.toPhys`, lowers it via `Layout.compilePhysToFlat` and
   `compilePhysToFlat_execDist`, and prepends the `3`-step `loadCfgWidthCode` prologue (requiring
   `rg.rW ≠ rg.rLen`), yielding `ExecCodeDistBounded` in at most `152 + 3 * (cTot * S)` expected
   steps (for `S = ∑ j ∈ Finset.Icc c.lvl0 P.depth, subtreeCount P c.lvl0 j * subtreeNodeCost P j`),
   `¬ReadsWidth`, `Modifies (Finset.range L)`, and preservation of `[0, base)`,
   the `6`-word header, `cfg`, all five bridge ports, and every flat register outside
   `Set.range (rg.rm ∘ rg.pack.slot)` other than `rg.rW`.

Two closing `private example`s instantiate `CoreFlatRegs.mkContiguous`: an unconditional witness at
`U = V = 2 ^ w` and `base = 2` exercising `fullSpaceWords_le`, `CfgRep`, and
`compilePhysToFlat_execDist` on a `.rand` followed by a `.store` into the `rKeys` tail port, and a
witness proving `¬ReadsWidth` unconditionally and invoking `exists_sampleSubtreeSeeds_flat` at
`lvl0 = 1` conditionally on a packed state satisfying `SampleSubtreeCorePre` (since populating
`ClmulTabRep`, `LevelDescTableRep`, and a staged `EntryTupInv` is left to initialization).

## Main definitions

* `SampleSubtreeArgs`, `encSampleSubtreeArgs`: `4`-word runtime argument record
  `(lvl0, rootNode, len, useAlt)` and its faithful register encoding.
* `SampleSubtreeCorePre`: shared `base = 0` memory-only precondition for
  `exists_sampleSubtreeSeeds_core` and `exists_sampleSubtreeSeeds_flat` (omitting `core` width and
  frontier so the flat theorem derives both from `HasPackHeaderAt`).
* `SampleSubtreeMemPost`: register-free `base = 0` per-outcome memory postcondition with
  all-address `mem_frame` and `tail_eq` at and above `coreWords h c.w`.

## Main results

* `exists_sampleSubtreeSeeds_core`: parameter-free, width-free `coreSig` `CodeExecDist` emitter
  with `41 + cTot * S` expected steps, exact initial-frontier peaks, guarded `subtreeSeedDensity`,
  and `SampleSubtreeMemPost`.
* `exists_sampleSubtreeSeeds_flat`: parameter-free, width-free flat `ExecCodeDistBounded` emitter
  with `152 + 3 * (cTot * S)` expected steps, guarded `subtreeSeedDensity`, `Finset.range L`
  modification bound, `[0, base)`/header/`cfg`/bridge-port framing, and `SampleSubtreeMemPost`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

open Cslib.Probability.PMF (RepInv)
open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.AddressSpace
  (CodeExecDist CodeExecPeak HasPackHeaderAt ofMem_bounded)
open Cslib.WordRAM.AddressSpace.Code
  (readsWidth_mapPort readsWidth_ofCode readsWidth_op readsWidth_rand readsWidth_seq)
open Cslib.WordRAM.AddressSpace.Data
  (embedWordRAM_addressSpaces_ne embedWordRAM_addressSpaces_self embedWordRAM_frontier
    embedWordRAM_width)
open Cslib.WordRAM.RegisterReduce (exactAdditiveSimExact)
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open scoped ENNReal

/-! ## Section 1: Runtime Arguments and Memory-Only Contracts -/

/-- Four-word runtime argument record for multi-port subtree seed sampling, replacing the `24`-word
`SubtreeSampleInput` once the static `base = 0` fields live in read-only `CorePort.cfg`. -/
structure SampleSubtreeArgs where
  /-- Subtree root level `1 ≤ lvl0 ≤ depth`. -/
  lvl0 : ℕ
  /-- Subtree root node index at level `lvl0`. -/
  rootNode : ℕ
  /-- Number of active items stored in `workSubtreeItemsOff` starting at slot `0`. -/
  len : ℕ
  /-- Seed-region selector (`0` for primary seeds, nonzero for alternate seeds). -/
  useAlt : ℕ
  deriving DecidableEq

/-- Faithful `4`-word register encoding of `SampleSubtreeArgs`. -/
word_enc_structure encSampleSubtreeArgs : SampleSubtreeArgs where
  lvl0 : wordWords, rootNode : wordWords, len : wordWords, useAlt : wordWords

instance : WordEncoding SampleSubtreeArgs := ⟨4, encSampleSubtreeArgs⟩

section Contracts

variable {U V n R p_min q_min p_max q_max : ℕ}
variable {h : ValidRegime U V n R p_min q_min p_max q_max}

/-- Shared `base = 0` memory-only precondition for `exists_sampleSubtreeSeeds_core` and
`exists_sampleSubtreeSeeds_flat`. Both `c.len ≤ workMaxSubtreeItems P` and `RadixScratchValid` for
`coreRadixBases h c.w` are derived internally from `lvl1_bounds`, `origKey_inj`, `anc_good`, and
`img_eq`. -/
structure SampleSubtreeCorePre (c : SubtreeLoopCtx h) (mem : ℕ → ℕ) : Prop where
  /-- The subtree context is anchored at `base = 0` inside `CorePort.core`. -/
  base_eq : c.base = 0
  /-- Key universe satisfies the weak word-fit bound `U ≤ 2 ^ c.w`. -/
  u_le : U ≤ 2 ^ c.w
  /-- Value universe satisfies the weak word-fit bound `V ≤ 2 ^ c.w`. -/
  v_le : V ≤ 2 ^ c.w
  /-- The subtree root level is non-root (`1 ≤ c.lvl0`). -/
  lvl0_pos : 1 ≤ c.lvl0
  /-- The subtree root level does not exceed `P.depth`. -/
  lvl0_le : c.lvl0 ≤ (canonicalSchedule h).depth
  /-- When `c.lvl0 = 1`, `c.len` lies in the relaxed level-`1` window
  `[nLow 1 - 2 * delta 1, nHigh 1]`. -/
  lvl1_bounds : c.lvl0 = 1 →
    (canonicalSchedule h).nLow 1 - 2 * (canonicalSchedule h).delta 1 ≤ c.len ∧
      c.len ≤ (canonicalSchedule h).nHigh 1
  /-- Initial subtree-buffer keys are pairwise distinct. -/
  origKey_inj : Function.Injective c.origKey
  /-- The shared Four-Russians `clmul` lookup table holds in `mem` at `base = 0`. -/
  clmul : ClmulTabRep (canonicalTreeLayout h c.w 0).dfs.sc.clmulBase
    (clmulChunkBits (canonicalSchedule h).cap) c.w mem
  /-- The canonical level-descriptor table holds in `mem` at `base = 0`. -/
  desc : LevelDescTableRep (canonicalSchedule h)
    (canonicalLayoutOffsets (canonicalSchedule h))
    (canonicalTreeLayout h c.w 0).mm.streamBase
    (canonicalTreeLayout h c.w 0).dfs.descBaseOff
    (canonicalTreeLayout h c.w 0).dfs.descFieldBits c.w
    (canonicalSchedule h).cap mem
  /-- `c.modSet` covers `subtreeStepModSet` and the root-level `coreRadixBases` working region. -/
  mod_sub : subtreeStepModSet h c.w 0 ∪
    (canonicalRadixSortEnv (canonicalSchedule h) c.w c.lvl0 c.len
      (coreRadixBases h c.w)).workReg ⊆ c.modSet
  /-- Every positive strict ancestor of `(c.lvl0, c.u₀)` holds a good seed in `c.seeds mem`. -/
  anc_good : ∀ (i : ℕ), 1 ≤ i → ∀ (hi : i < c.lvl0),
    (canonicalSchedule h).IsGoodNodeSeed i
      ((c.seeds mem).seed i (hi.le.trans lvl0_le) ((canonicalSchedule h).ancestorAt hi.le c.u₀))
      ((c.seeds mem).primSetAt c.S i (hi.le.trans lvl0_le)
        ((canonicalSchedule h).ancestorAt hi.le c.u₀))
  /-- `c.origKey` enumerates the active keys of `(c.lvl0, c.u₀)` under `c.seeds mem`. -/
  img_eq : Finset.univ.image c.origKey = (c.seeds mem).activeAt c.S c.lvl0 lvl0_le c.u₀
  /-- The subtree item buffer initially stores `c.origKey`'s level-`c.lvl0` primitive tuples. -/
  tup_eq : EntryTupInv c lvl0_le (Equiv.refl _) mem

/-- Register-free `base = 0` per-outcome memory postcondition on `CorePort.core` produced by
`exists_sampleSubtreeSeeds_core` and `exists_sampleSubtreeSeeds_flat`. -/
structure SampleSubtreeMemPost (c : SubtreeLoopCtx h) (mem₀ mem₁ : ℕ → ℕ) : Prop where
  /-- The shared Four-Russians `clmul` lookup table is preserved at `base = 0`. -/
  clmul : ClmulTabRep (canonicalTreeLayout h c.w 0).dfs.sc.clmulBase
    (clmulChunkBits (canonicalSchedule h).cap) c.w mem₁
  /-- The canonical level-descriptor table is preserved at `base = 0`. -/
  desc : LevelDescTableRep (canonicalSchedule h)
    (canonicalLayoutOffsets (canonicalSchedule h))
    (canonicalTreeLayout h c.w 0).mm.streamBase
    (canonicalTreeLayout h c.w 0).dfs.descBaseOff
    (canonicalTreeLayout h c.w 0).dfs.descFieldBits c.w
    (canonicalSchedule h).cap mem₁
  /-- Every word outside `c.modSet` (at any address) is unchanged from `mem₀`. -/
  mem_frame : ∀ a, a ∉ c.modSet → mem₁ a = mem₀ a
  /-- Every word at or above `coreWords h c.w` is unchanged from `mem₀`. -/
  tail_eq : ∀ a, coreWords h c.w ≤ a → mem₁ a = mem₀ a
  /-- Every bitstream bit outside the workspace and subtree seed slices matches `mem₀`. -/
  bit_frame : SubtreeBitFrame h c.w 0 c.lvl0 c.u₀ c.useAlt mem₀ mem₁
  /-- Every seed outside the subtree of `(c.lvl0, c.u₀)` matches `c.seeds mem₀`. -/
  seed_off : ∀ (j : ℕ) (hj : j ≤ (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j)),
    ¬ (canonicalSchedule h).InSubtree c.lvl0 c.u₀ j v →
    (c.seeds mem₁).seed j hj v = (c.seeds mem₀).seed j hj v
  /-- Every node inside the subtree of `(c.lvl0, c.u₀)` holds a good seed for its `primSetAt`. -/
  seed_good : ∀ (j : ℕ) (hj : j ≤ (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j)),
    (canonicalSchedule h).InSubtree c.lvl0 c.u₀ j v →
    (canonicalSchedule h).IsGoodNodeSeed j ((c.seeds mem₁).seed j hj v)
      ((c.seeds mem₁).primSetAt c.S j hj v)
  /-- The subtree item buffer holds compressed `LeafTupAt` tuples sorted by leaf node index. -/
  buf : ∃ σ : Equiv.Perm (Fin c.len),
    Monotone (fun k : Fin c.len =>
      ((c.seeds mem₁).nodeAt (canonicalSchedule h).depth le_rfl (c.origKey (σ k))).val) ∧
    ∀ k : Fin c.len,
      LeafTupAt (c.seeds mem₁)
        (readItemTuple (canonicalItemBuf h c.w 0) mem₁ k.val)
        (c.origKey (σ k)) (c.origTags (σ k))

end Contracts

/-! ## Section 2: Two-Port `coreSig` and Flat Distributional Emitters -/

private def sampleCfgSlots (i : Fin 20) : ℕ :=
  match i.val with
  | 0 => 36 | 1 => 2 | 2 => 3 | 3 => 37 | 4 => 38
  | 5 => 39 | 6 => 40 | 7 => 16 | 8 => 18 | 9 => 19
  | 10 => 41 | 11 => 9 | 12 => 26 | 13 => 27 | 14 => 28
  | 15 => 31 | 16 => 29 | 17 => 33 | 18 => 34 | 19 => 35 | _ => 0

private def sampleSrc24 {r nTmp : ℕ} (src : Fin 4 → Fin r)
    (tmp : Fin (21 + nTmp) → Fin r) : Fin 24 → Fin r := fun i =>
  if h4 : i.val < 4 then src ⟨i.val, h4⟩
  else if h7 : i.val < 7 then tmp ⟨i.val - 3, by omega⟩
  else if i.val = 7 then tmp ⟨20, by omega⟩
  else tmp ⟨i.val - 4, by omega⟩

private def samplePrologue {r nTmp : ℕ} (tmp : Fin (21 + nTmp) → Fin r) :
    AddressSpace.Code coreSig .exact r :=
  .seq (emitCfgWords 20 sampleCfgSlots (fun i => tmp ⟨i.val, by omega⟩))
    (.op (.const (tmp ⟨20, by omega⟩) 0))

private theorem samplePrologue_exec {U V n R p_min q_min p_max q_max r nTmp w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    {src : Fin 4 → Fin r} {tmp : Fin (21 + nTmp) → Fin r}
    (htmp : Function.Injective tmp) (hdisj : ∀ i j, src i ≠ tmp j)
    (a : SampleSubtreeArgs) (x : AddressSpace.Data CorePort r)
    (hx : x.Bounded w) (hcfg : CfgRep h w (x.addressSpaces .cfg))
    (hin : x.regs ∘ src = WordEncoding.encode a) :
    ∃ x₁ : AddressSpace.Data CorePort r,
      CodeExecPeak w (samplePrologue tmp) x
        (fun z pk => z = x₁ ∧ ∀ t, pk t ≤ (x.addressSpaces t).frontier) 41 ∧
      x₁.Bounded w ∧ x₁.addressSpaces = x.addressSpaces ∧
      x₁.regs (tmp ⟨0, by omega⟩) = coreWords h w ∧
      x₁.regs ∘ sampleSrc24 src tmp = WordEncoding.encode
        (⟨a.lvl0, a.rootNode, a.len, a.useAlt,
          toSubtreeLoopCfg (canonicalTreeLayout h w 0), coreRadixBases h w⟩ : SubtreeSampleInput) ∧
      ∀ j, (∀ i : Fin (21 + nTmp), tmp i ≠ j) → x₁.regs j = x.regs j := by
  have hslt : ∀ i : Fin 20, sampleCfgSlots i < cfgWords := by decide
  have hcf : cfgWords < 2 ^ w :=
    (physPrefixLens_le_fullSpaceWords h w ⟨0, by decide⟩).trans_lt (fits_fullSpaceWords h hU hV).2
  obtain ⟨y, hy, hys, hyout, hyfr⟩ := emitCfgWords_exec (w := w) 20 sampleCfgSlots
    (fun i => tmp ⟨i.val, by omega⟩) x (fun _ _ he => Fin.ext (Fin.mk.inj (htmp he)))
    (fun i => (hslt i).trans hcf) (fun i => ⟨(hslt i).trans_le hcfg.1,
      (hcfg.2 _ (hslt i)).le.trans_lt (canonicalCfgWord_fits h hU hV _)⟩)
  let i20 : Fin (21 + nTmp) := ⟨20, by omega⟩
  have hfr (t : CorePort) := congrArg AddressSpace.frontier (congrFun hys t)
  have hstep : CodeExecPeak w (samplePrologue tmp) x
      (fun z pk => z = y.set (tmp i20) 0 ∧ ∀ t, pk t ≤ (x.addressSpaces t).frontier) 41 :=
    (hy.seq_eq_same (fun t => (hfr t).ge) (CodeExecPeak.const (d := tmp i20) (fits_zero w))).mono
      (fun _ _ ⟨hz, hp⟩ => ⟨hz, fun t => ((hp t).trans (hfr t)).le⟩) le_rfl
  obtain ⟨_, _, ⟨rfl, _⟩, hbd⟩ := (hstep.post_bounded hx).exists_post
  have hkeep (j : Fin r) (hj : ∀ i, tmp i ≠ j) : (y.set (tmp i20) 0).regs j = x.regs j :=
    (Function.update_of_ne (hj i20).symm _ _).trans (hyfr j fun i => hj ⟨i.val, by omega⟩)
  have ht (i : Fin 20) : (y.set (tmp i20) 0).regs (tmp ⟨i.val, by omega⟩) =
      canonicalCfgWord h w (sampleCfgSlots i) := (Function.update_of_ne (fun he =>
      Nat.ne_of_lt i.isLt (Fin.mk.inj (htmp he))) _ _).trans ((hyout i).trans (hcfg.2 _ (hslt i)))
  let inp : SubtreeSampleInput := ⟨a.lvl0, a.rootNode, a.len, a.useAlt,
    toSubtreeLoopCfg (canonicalTreeLayout h w 0), coreRadixBases h w⟩
  have ha {i : Fin 4} {v u} (h1 : encSampleSubtreeArgs a i = v) (h2 : u = v) :=
    (((hkeep (src i) fun j => (hdisj i j).symm).trans (congrFun hin i)).trans h1).trans h2.symm
  have hc {k : Fin 24} {j : Fin 17} {v} (h1 : encSubtreeLoopCfg inp.cfg j = v)
      (hk : k = Fin.castAdd 3 (Fin.natAdd 4 j)) : v = encSubtreeSampleInput inp k :=
    hk ▸ ((encSubtreeSampleInput_cfg inp j).trans h1).symm
  have hs {k : Fin 24} {j : Fin 7} {v} (h1 : encSharedEvalScalars inp.cfg.sc j = v)
      (hk : k = Fin.castAdd 13 (Fin.natAdd 4 j)) : v = encSubtreeSampleInput inp k :=
    hc ((encSubtreeLoopCfg_sc inp.cfg j).trans h1) hk
  have hr {k : Fin 24} {j : Fin 3} {v} (h1 : encRadixScratchBases inp.rsBases j = v)
      (hk : k = Fin.natAdd 21 j) : v = encSubtreeSampleInput inp k :=
    hk ▸ ((encSubtreeSampleInput_rsBases inp j).trans h1).symm
  refine ⟨y.set (tmp i20) 0, hstep, hbd, hys, ht 0, ?_, hkeep⟩
  change (y.set (tmp i20) 0).regs ∘ sampleSrc24 src tmp = encSubtreeSampleInput inp
  exact funext fun i : Fin 24 => match i with
    | ⟨0, _⟩ => ha (encSampleSubtreeArgs_coord_0 a) (encSubtreeSampleInput_coord_0 inp)
    | ⟨1, _⟩ => ha (encSampleSubtreeArgs_coord_1 a) (encSubtreeSampleInput_coord_1 inp)
    | ⟨2, _⟩ => ha (encSampleSubtreeArgs_coord_2 a) (encSubtreeSampleInput_coord_2 inp)
    | ⟨3, _⟩ => ha (encSampleSubtreeArgs_coord_3 a) (encSubtreeSampleInput_coord_3 inp)
    | ⟨4, _⟩ => (ht 1).trans (hs (encSharedEvalScalars_coord_0 _) rfl)
    | ⟨5, _⟩ => (ht 2).trans (hs (encSharedEvalScalars_coord_1 _) rfl)
    | ⟨6, _⟩ => ((ht 3).trans (Nat.zero_add _).symm).trans (hs (encSharedEvalScalars_coord_2 _) rfl)
    | ⟨7, _⟩ => (Function.update_self (tmp i20) 0 _).trans (hs (encSharedEvalScalars_coord_3 _) rfl)
    | ⟨8, _⟩ => (ht 4).trans (hs (encSharedEvalScalars_coord_4 _) rfl)
    | ⟨9, _⟩ => (ht 5).trans (hs (encSharedEvalScalars_coord_5 _) rfl)
    | ⟨10, _⟩ => (ht 6).trans (hs (encSharedEvalScalars_coord_6 _) rfl)
    | ⟨11, _⟩ => (ht 7).trans (hc (encSubtreeLoopCfg_coord_7 _) rfl)
    | ⟨12, _⟩ => (ht 8).trans (hc (encSubtreeLoopCfg_coord_8 _) rfl)
    | ⟨13, _⟩ => (ht 9).trans (hc (encSubtreeLoopCfg_coord_9 _) rfl)
    | ⟨14, _⟩ => (ht 10).trans (hc (encSubtreeLoopCfg_coord_10 _) rfl)
    | ⟨15, _⟩ => (ht 11).trans (hc (encSubtreeLoopCfg_coord_11 _) rfl)
    | ⟨16, _⟩ => (ht 12).trans (hc (encSubtreeLoopCfg_coord_12 _) rfl)
    | ⟨17, _⟩ => (ht 13).trans (hc (encSubtreeLoopCfg_coord_13 _) rfl)
    | ⟨18, _⟩ => (ht 14).trans (hc (encSubtreeLoopCfg_coord_14 _) rfl)
    | ⟨19, _⟩ => (ht 15).trans (hc (encSubtreeLoopCfg_coord_15 _) rfl)
    | ⟨20, _⟩ => (ht 16).trans (hc (encSubtreeLoopCfg_coord_16 _) rfl)
    | ⟨21, _⟩ => (ht 17).trans (hr (encRadixScratchBases_coord_0 _) rfl)
    | ⟨22, _⟩ => (ht 18).trans (hr (encRadixScratchBases_coord_1 _) rfl)
    | ⟨23, _⟩ => (ht 19).trans (hr (encRadixScratchBases_coord_2 _) rfl)
    | ⟨m + 24, hi⟩ => absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 24 m))

private theorem sampleCorePre_to_seedsPre {U V n R p_min q_min p_max q_max r : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {c : SubtreeLoopCtx h}
    {fr : Fin r} {src : Fin 24 → Fin r} {x₁ : Cslib.WordRAM.Data r} {mem₀ : ℕ → ℕ}
    (hpre : SampleSubtreeCorePre c mem₀) (hbd : x₁.Bounded c.w) (hm : x₁.mem = mem₀)
    (hfr : x₁.regs fr = coreWords h c.w)
    (hin : x₁.regs ∘ src = WordEncoding.encode
      (⟨c.lvl0, c.u₀.val, c.len, c.useAlt,
        toSubtreeLoopCfg (canonicalTreeLayout h c.w 0), coreRadixBases h c.w⟩ :
          SubtreeSampleInput)) :
    SampleSubtreeSeedsPre c (coreRadixBases h c.w) fr src x₁ := by
  let P := canonicalSchedule h
  obtain ⟨hb0, hU, hV, hl0_pos, hl0_le, hlvl1, hinj, hcl, hdesc, hmod, hanc, himg, htup⟩ := hpre
  have hlen_max : c.len ≤ workMaxSubtreeItems P := by
    refine (?_ : c.len ≤ P.nHigh c.lvl0).trans (nHigh_le_workMax P hl0_pos hl0_le)
    by_cases h1 : c.lvl0 = 1
    · exact (hlvl1 h1).2.trans_eq (congrArg P.nHigh h1.symm)
    · obtain ⟨-, hbds, -⟩ := (c.seeds mem₀).ancestorsGood_invariants_pos c.S c.lvl0 hl0_le c.u₀ hanc
      exact ((Finset.card_fin c.len).symm.trans ((Finset.card_image_of_injective _ hinj).symm.trans
        (congrArg Finset.card himg))).le.trans (hbds (by omega)).2
  have hsp : 0 + totalSpaceWords h c.w ≤ coreWords h c.w := by
    dsimp only [coreWords]
    omega
  exact ⟨⟨hU, hV, ((congrArg (· + _) hb0).le.trans hsp).trans_eq hfr.symm, by rwa [hb0]⟩,
    hl0_pos, hl0_le, hlvl1, hinj, hbd, by rwa [hb0, hm], by rwa [hb0, hm],
    Eq.mpr (congrArg (fun b => RadixScratchValid h c.w b c.lvl0 c.len (x₁.regs fr)
      (coreRadixBases h c.w)) hb0) (coreRadixBases_valid h hl0_pos hl0_le hlen_max hfr.ge),
    by rwa [hb0], by rwa [hm], by rwa [hm], by rwa [hm]⟩

/-- Parameter-free, width-free (`¬ReadsWidth`) two-port `coreSig` emitter for top-down subtree seed
sampling across `c.lvl0 .. P.depth` (`1 ≤ c.lvl0 ≤ P.depth`). Loads `coreWords h c.w` and the
static `base = 0` layout and `coreRadixBases` words from `CorePort.cfg` in `41` steps, runs with
exact initial-frontier peaks (without requiring `Fits c.w (x.addressSpaces .core).frontier`),
preserves the relaxed level-`1` window `[nLow 1 - 2 * delta 1, nHigh 1]`, realizes
`subtreeSeedDensity` whenever `c.lvl0 = 1 → P.nLow 1 ≤ c.len`, and establishes
`SampleSubtreeMemPost` on every supported outcome. Source registers in `src` may alias. -/
theorem exists_sampleSubtreeSeeds_core :
    ∃ (nScr cTot : ℕ)
      (emit : ∀ {r : ℕ}, (Fin 4 → Fin r) → (Fin nScr → Fin r) →
        Cslib.WordRAM.AddressSpace.Code coreSig .exact r),
      ∀ {r : ℕ} (src : Fin 4 → Fin r) (tmp : Fin nScr → Fin r),
        Function.Injective tmp → (∀ i j, src i ≠ tmp j) →
        ¬(emit src tmp).ReadsWidth ∧
        ∀ {U V n R p_min q_min p_max q_max : ℕ}
          {h : ValidRegime U V n R p_min q_min p_max q_max}
          (c : SubtreeLoopCtx h) (x : Cslib.WordRAM.AddressSpace.Data CorePort r),
          let P := canonicalSchedule h
          x.Bounded c.w →
          CfgRep h c.w (x.addressSpaces .cfg) →
          (x.addressSpaces .core).width = c.w →
          coreWords h c.w ≤ (x.addressSpaces .core).frontier →
          x.regs ∘ src = WordEncoding.encode
            (⟨c.lvl0, c.u₀.val, c.len, c.useAlt⟩ : SampleSubtreeArgs) →
          SampleSubtreeCorePre c (x.addressSpaces .core).mem →
          ∃ μ : PMF (Cslib.WordRAM.AddressSpace.Data CorePort r),
            CodeExecDist c.w (emit src tmp) x (fun t => (x.addressSpaces t).frontier)
              ((41 + cTot * ∑ j ∈ Finset.Icc c.lvl0 P.depth,
                subtreeCount P c.lvl0 j * subtreeNodeCost P j : ℕ) : ℝ≥0∞) μ ∧
            ((c.lvl0 = 1 → P.nLow 1 ≤ c.len) → ∀ g : P.SeedAssignment,
              (μ.map fun z => c.seeds (z.addressSpaces .core).mem) g =
                subtreeSeedDensity P (canonicalSchedule_concentrationReady h)
                  c.S c.lvl0 c.u₀ (c.seeds (x.addressSpaces .core).mem) g) ∧
            ∀ z ∈ μ.support,
              z.Bounded c.w ∧
              z.addressSpaces .cfg = x.addressSpaces .cfg ∧
              (z.addressSpaces .core).width = c.w ∧
              (z.addressSpaces .core).frontier = (x.addressSpaces .core).frontier ∧
              (∀ i, (∀ j, tmp j ≠ i) → z.regs i = x.regs i) ∧
              SampleSubtreeMemPost c (x.addressSpaces .core).mem (z.addressSpaces .core).mem := by
  obtain ⟨nTmp, cTot, emit₀, hEmit⟩ := exists_sampleSubtreeSeeds_code
  refine ⟨21 + nTmp, cTot, fun src tmp =>
    .seq (samplePrologue tmp) (AddressSpace.Code.ofCode .core rfl
      (emit₀ (tmp ⟨0, by omega⟩) (sampleSrc24 src tmp) (fun j => tmp ⟨21 + j.val, by omega⟩))),
    fun {r} src tmp htmp hdisj => ?_⟩
  have htne {a b : Fin (21 + nTmp)} (hne : a.val ≠ b.val) : tmp a ≠ tmp b :=
    fun he => hne (congrArg Fin.val (htmp he))
  have hsne (i : Fin 24) (k : Fin (21 + nTmp)) (hk : k.val = 0 ∨ 21 ≤ k.val) :
      sampleSrc24 src tmp i ≠ tmp k := by
    dsimp only [sampleSrc24]
    split_ifs <;> first | exact hdisj _ _ | exact htne (by
      dsimp only
      omega)
  obtain ⟨hnw, hrun⟩ := hEmit (tmp ⟨0, by omega⟩) (sampleSrc24 src tmp)
    (fun j => tmp ⟨21 + j.val, by omega⟩)
    ⟨fun _ _ he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val (htmp he))),
      fun i j => hsne i ⟨21 + j.val, by omega⟩ (Or.inr (Nat.le_add_right _ _)),
      fun j => htne (show 21 + j.val ≠ 0 by omega), fun i => hsne i ⟨0, by omega⟩ (Or.inl rfl)⟩
  refine ⟨mt (readsWidth_seq ..).mp (not_or.mpr ⟨mt (readsWidth_seq ..).mp (not_or.mpr
      ⟨emitCfgWords_not_readsWidth _ _ _, mt (readsWidth_op _).mp id⟩),
      mt (readsWidth_ofCode ..).mp hnw⟩),
    fun {_ _ _ _ _ _ _ _ h} c x hx hcfg hwidth hfr_ge hin hpre => ?_⟩
  obtain ⟨x₁, hstep, hx₁_bd, hx₁s, hfr_eq, hsrc_eq, hkeep⟩ := samplePrologue_exec h hpre.u_le
    hpre.v_le htmp hdisj ⟨c.lvl0, c.u₀.val, c.len, c.useAlt⟩ x hx hcfg hin
  have hx₁m : (x₁.toWordRAMData .core).mem = (x.addressSpaces .core).mem :=
    congrArg (fun s => (s .core).mem) hx₁s
  have hx₁w := (congrArg (fun s => (s .core).width) hx₁s).trans hwidth
  have hx₁f := hx₁_bd.toWordRAMData hx₁w.le
  obtain ⟨μ₀, hex, hlaw, hsup⟩ := hrun c (coreRadixBases h c.w) (x₁.toWordRAMData .core)
    (sampleCorePre_to_seedsPre hpre hx₁f hx₁m hfr_eq hsrc_eq)
  have hex' := hex.mono_bound (L₂ := coreWords h c.w) hfr_eq.le
  have hcore := ((CodeExecDist.of_codeExecPeak hstep).seq_pure
    (CodeExecDist.of_execCodeDistBounded (σ := coreSig) (t := .core) (ht := rfl) (x := x₁)
      (fun t => (congrArg (fun s => (s t).frontier) hx₁s).le) (fun _ => hx₁w.ge)
      (hfr_ge.trans_eq (congrArg (fun s => (s .core).frontier) hx₁s.symm))
      (fun _ => hx₁_bd.1) (fun a _ => hx₁f.2 a) hex')).mono (Nat.cast_add 41 _).symm.le
  refine ⟨μ₀.map (x₁.embedWordRAM .core), hcore, fun hG g => ?_, fun z hz => ?_⟩
  · have hf : (fun z : AddressSpace.Data CorePort r => c.seeds (z.addressSpaces CorePort.core).mem)
        ∘ x₁.embedWordRAM CorePort.core = fun y => c.seeds y.mem := funext fun y =>
      congrArg (fun b : AddressSpace => c.seeds b.mem)
        (embedWordRAM_addressSpaces_self CorePort.core x₁ y)
    rw [PMF.map_comp, hf]
    exact (hlaw hG g).trans (congrArg (fun m => subtreeSeedDensity (canonicalSchedule h)
      (canonicalSchedule_concentrationReady h) c.S c.lvl0 c.u₀ (c.seeds m) g) hx₁m)
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    obtain ⟨-, -, hregs, hcl', hdesc', hmf, hbf, hso, hsg, hbuf⟩ := hsup y hy
    have htail := hex'.mem_eq_of_ge y hy
    refine ⟨hcore.post_bounded hx _ hz,
      (embedWordRAM_addressSpaces_ne (by decide) x₁ y).trans (congrFun hx₁s .cfg),
      (embedWordRAM_width .core x₁ y .core).trans hx₁w,
      (embedWordRAM_frontier .core x₁ y .core).trans (congrArg (fun s => (s .core).frontier) hx₁s),
      fun i hi => (hregs i (hi ⟨0, by omega⟩).symm fun j => hi ⟨21 + j.val, by omega⟩).trans
        (hkeep i hi), ?_⟩
    rw [congrArg AddressSpace.mem (embedWordRAM_addressSpaces_self .core x₁ y)]
    exact ⟨by rwa [hpre.base_eq] at hcl', by rwa [hpre.base_eq] at hdesc',
      fun a ha => ((Nat.lt_or_ge a (coreWords h c.w)).elim
        (fun hlt => hmf a (hlt.trans_eq hfr_eq.symm) ha) (htail a)).trans (congrFun hx₁m a),
      fun a ha => (htail a ha).trans (congrFun hx₁m a),
      by rwa [hpre.base_eq, hx₁m] at hbf, by rwa [hx₁m] at hso, hsg,
      by rwa [hpre.base_eq] at hbuf⟩

/-- Parameter-free, width-free (`¬ReadsWidth`) flat `Cslib.WordRAM.Code .exact` emitter for
top-down subtree seed sampling over the seven-port packed layout at any runtime base `base`.
Prepends `loadCfgWidthCode` (`3` steps, requiring `rg.rW ≠ rg.rLen`), runs in at most
`152 + 3 * (cTot * ∑ j ∈ Finset.Icc c.lvl0 P.depth, subtreeCount P c.lvl0 j * subtreeNodeCost P j)`
expected steps inside `[0, L)`, realizes `subtreeSeedDensity` whenever
`c.lvl0 = 1 → P.nLow 1 ≤ c.len`, modifies only `Finset.range L`, and preserves `[0, base)`, the
`6`-word header, `cfg`, all five bridge ports, and every flat register outside
`Set.range (rg.rm ∘ rg.pack.slot)` other than `rg.rW`. -/
theorem exists_sampleSubtreeSeeds_flat :
    ∃ (nScr cTot : ℕ)
      (emit : ∀ {r_p r' : ℕ}, CoreFlatRegs (4 + nScr) r_p r' → Cslib.WordRAM.Code .exact r'),
      ∀ {r_p r' : ℕ} (rg : CoreFlatRegs (4 + nScr) r_p r'),
        ¬(emit rg).ReadsWidth ∧
        (rg.rW ≠ rg.rLen →
        ∀ {U V n R p_min q_min p_max q_max base L : ℕ}
          {h : ValidRegime U V n R p_min q_min p_max q_max}
          (c : SubtreeLoopCtx h) (x₀ : Cslib.WordRAM.Data r'),
          let P := canonicalSchedule h
          let st₀ := decodePhysStore h c.w base L x₀.mem
          x₀.Bounded c.w →
          x₀.regs (rg.rm rg.rBase0) = base →
          x₀.regs rg.rLen = L →
          (∀ i : Fin 4, x₀.regs (rg.rm (rg.pack.regMap (Fin.castAdd nScr i))) =
            WordEncoding.encode (⟨c.lvl0, c.u₀.val, c.len, c.useAlt⟩ : SampleSubtreeArgs) i) →
          HasPackHeaderAt base (physPrefixLens h c.w)
            (Cslib.WordRAM.AddressSpace.ofMem c.w L x₀.mem) →
          CfgRep h c.w (st₀ .cfg) →
          SampleSubtreeCorePre c (st₀ .core).mem →
          ∃ ν : PMF (Cslib.WordRAM.Data r'),
            ExecCodeDistBounded c.w L (emit rg) x₀ ν
              ((152 + 3 * (cTot * ∑ j ∈ Finset.Icc c.lvl0 P.depth,
                subtreeCount P c.lvl0 j * subtreeNodeCost P j) : ℕ) : ℝ≥0∞) ∧
            ((c.lvl0 = 1 → P.nLow 1 ≤ c.len) → ∀ g : P.SeedAssignment,
              (ν.map fun z => c.seeds (decodePhysStore h c.w base L z.mem .core).mem) g =
                subtreeSeedDensity P (canonicalSchedule_concentrationReady h)
                  c.S c.lvl0 c.u₀ (c.seeds (st₀ .core).mem) g) ∧
            ∀ z ∈ ν.support,
              let st' := decodePhysStore h c.w base L z.mem
              z.Bounded c.w ∧
              Cslib.WordRAM.Modifies (Finset.range L) x₀.mem z.mem ∧
              (∀ addr < base, z.mem addr = x₀.mem addr) ∧
              HasPackHeaderAt base (physPrefixLens h c.w)
                (Cslib.WordRAM.AddressSpace.ofMem c.w L z.mem) ∧
              (∀ p : PhysPort, p ≠ .core → st' p = st₀ p) ∧
              SampleSubtreeMemPost c (st₀ .core).mem (st' .core).mem ∧
              (∀ j : Fin r', j ∉ Set.range (rg.rm ∘ rg.pack.slot) → j ≠ rg.rW →
                z.regs j = x₀.regs j)) := by
  obtain ⟨nScr, cTot, emitCore, hspec⟩ := exists_sampleSubtreeSeeds_core
  let src : Fin 4 → Fin (4 + nScr) := Fin.castAdd nScr
  let tmp : Fin nScr → Fin (4 + nScr) := Fin.natAdd 4
  obtain ⟨hnw, hrun⟩ := hspec src tmp
    (fun _ _ he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val he)))
    (fun i j he => absurd (congrArg Fin.val he) (show i.val ≠ 4 + j.val by omega))
  refine ⟨nScr, cTot, fun rg =>
    .seq (loadCfgWidthCode (rg.rm rg.rBase0) rg.rW)
      (compilePhysToFlat exactAdditiveSimExact rg
        ((emitCore src tmp).mapPort CorePort.toPhys coreSig_le_physSig)),
    fun rg => ⟨fun hr => hr.elim (loadCfgWidth_not_readsWidth _ _)
      (compilePhysToFlat_not_readsWidth _ _ (mt (readsWidth_mapPort ..).mp hnw)),
      fun hrW_ne {_ _ _ _ _ _ _ _ base L h} c x₀ hx₀ hb0 hLen hin hhdr hcfg hpre => ?_⟩⟩
  let st₀ := decodePhysStore h c.w base L x₀.mem
  obtain ⟨hpre3, hx₃_bd, hx₃_rm, hx₃_Len, hxc_bd, hfr_ge, hext⟩ :=
    CoreFlatRegs.loadCfgWidth_core h rg hrW_ne hx₀ hb0 hLen hhdr.1 hcfg
  let x_c : AddressSpace.Data CorePort (4 + nScr) :=
    ⟨(x₀.set rg.rW c.w).regs ∘ rg.rm ∘ rg.pack.regMap, st₀ ∘ CorePort.toPhys⟩
  obtain ⟨μ_c, hcore, hlaw, hsup⟩ := hrun c x_c hxc_bd hcfg rfl hfr_ge
    (funext fun i => (hx₃_rm _).trans (hin i)) hpre
  have hmap := hcore.mapPort CorePort.toPhys CorePort.toPhys_injective coreSig_le_physSig st₀
  rw [show x_c.embedPort CorePort.toPhys st₀ = decodePhysData h c.w base L rg (x₀.set rg.rW c.w)
    from AddressSpace.Data.ext rfl hext] at hmap
  obtain ⟨ν, hflat, hrep⟩ := compilePhysToFlat_execDist h exactAdditiveSimExact rg hx₃_bd
    ((hx₃_rm _).trans hb0) hx₃_Len (Function.update_self _ _ _) hhdr hmap
  refine ⟨ν, ((ExecCodeDistBounded.of_execBounded hpre3).seq_pure hflat).mono ?_,
    fun hG g => ?_, fun z hz => ?_⟩
  · rw [← (Nat.cast_ofNat : ((26 : ℕ) : ℝ≥0∞) = 26), ← (Nat.cast_ofNat : ((3 : ℕ) : ℝ≥0∞) = 3),
      ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add]
    exact Nat.cast_le.mpr (by omega)
  · let sd (d : AddressSpace.Data PhysPort (4 + nScr)) := c.seeds (d.addressSpaces .core).mem
    have hf : sd ∘ AddressSpace.Data.embedPort CorePort.toPhys st₀ =
        fun y => c.seeds (y.addressSpaces CorePort.core).mem := funext fun y =>
      congrArg (fun b : AddressSpace => c.seeds b.mem)
        (CorePort.toPhys_injective.extend_apply y.addressSpaces st₀ CorePort.core)
    have hme : ν.map (sd ∘ decodePhysData h c.w base L rg) =
        μ_c.map (fun y => c.seeds (y.addressSpaces CorePort.core).mem) := by
      rw [← PMF.map_comp, hrep.map_eq, PMF.map_comp, hf]
    exact (congrArg (fun p : PMF _ => p g) hme).trans (hlaw hG g)
  · have hfrm := hrep.support_inv z hz
    obtain ⟨y_c, hy_c, hdec⟩ := (PMF.mem_support_map_iff ..).mp
      (Eq.mp (congrArg (fun p => decodePhysData h c.w base L rg z ∈ p.support) hrep.map_eq)
        ((PMF.mem_support_map_iff ..).mpr ⟨z, hz, rfl⟩))
    obtain ⟨-, -, -, -, -, hpost⟩ := hsup y_c hy_c
    have hst : decodePhysStore h c.w base L z.mem =
        Function.extend CorePort.toPhys y_c.addressSpaces st₀ :=
      congrArg AddressSpace.Data.addressSpaces hdec.symm
    have hce : decodePhysStore h c.w base L z.mem .core = y_c.addressSpaces .core :=
      (congrFun hst .core).trans (CorePort.toPhys_injective.extend_apply _ _ .core)
    exact ⟨hfrm.bounded, hfrm.modifies, hfrm.below_eq, hfrm.header,
      fun p hp => if hc : p = .cfg then hc ▸ hfrm.cfg_eq else (congrFun hst p).trans
        (Function.extend_apply' _ _ _ fun ⟨q, hq⟩ =>
          match q with | .cfg => hc hq.symm | .core => hp hq.symm),
      Eq.mpr (congrArg (fun b => SampleSubtreeMemPost c (st₀ .core).mem b.mem) hce) hpost,
      fun j hj hjw => (hfrm.regs_out j hj).trans (Function.update_of_ne hjw _ _)⟩

/-! ## Section 3: Non-Vacuity Witnesses -/

/-- Unconditional witness at `U = V = 2 ^ w` (`w = 2 * thresholdLogN 1 1`) and `base = 2`
exercising `fullSpaceWords_le`, `CfgRep`, `¬ReadsWidth`, and `compilePhysToFlat_execDist` on a
`.rand` followed by a `.store` into the `PhysPort.rKeys` tail port. -/
private example :
    let k := thresholdLogN 1 1
    let w := 2 * k
    let rg := CoreFlatRegs.mkContiguous 2
    ∃ (h : ValidRegime (2 ^ w) (2 ^ w) (2 ^ k) (2 ^ k) 1 1 1 1)
      (flat : Cslib.WordRAM.Code .exact 19) (x₀ : Cslib.WordRAM.Data 19)
      (μ : PMF (AddressSpace.Data PhysPort 2)) (ν : PMF (Cslib.WordRAM.Data 19)),
      let L := 2 + fullSpaceWords h w
      fullSpaceWords h w ≤
        (infoBits (2 ^ w) (2 ^ w) (2 ^ k) + (layoutSpaceConst + 28) * 2 ^ k + w - 1) / w + 133 ∧
      CfgRep h w (decodePhysStore h w 2 L x₀.mem .cfg) ∧
      ¬flat.ReadsWidth ∧
      ExecCodeDistBounded w L flat x₀ ν 32 ∧
      RepInv ν μ (decodePhysData h w 2 L rg) (PhysFlatFrame h w 2 L rg x₀) ∧
      ∀ z ∈ ν.support, z.Bounded w ∧ Cslib.WordRAM.Modifies (Finset.range L) x₀.mem z.mem ∧
        z.mem 0 = 1 ∧ z.mem 1 = 1 ∧ z.mem L = 1 := by
  intro k w rg
  have hk4 : 4 ≤ k := ValidRegime.four_le_thresholdLogN 1 1
  have hpow : (2 ^ k) ^ (1 + 1) = (2 ^ w) ^ 1 := by rw [pow_one, ← Nat.pow_mul, mul_comm k 2]
  have h : ValidRegime (2 ^ w) (2 ^ w) (2 ^ k) (2 ^ k) 1 1 1 1 :=
    ⟨le_rfl, le_rfl, le_rfl, Nat.two_pow_pos w, le_rfl, hpow.le, hpow.ge, Nat.two_pow_pos k,
      le_rfl, (Nat.le_mul_of_pos_right _ (by omega : 0 < k)).trans_eq
        (congrArg ((2 ^ k) ^ 10 * ·) (Nat.log_pow Nat.one_lt_two k).symm)⟩
  let L := 2 + fullSpaceWords h w
  obtain ⟨h5, hfs_fit⟩ := fits_fullSpaceWords (w := w) h le_rfl le_rfl
  have hL : Fits w L := by
    have ⟨h5a, h8a⟩ := And.intro (Nat.mul_assoc 5 (2 ^ k) w) (Nat.mul_assoc 8 (2 ^ k) w)
    have h8 := validRegime_eight_mul_n_mul_w_lt_two_pow (w := w) h le_rfl
    exact show 2 + fullSpaceWords h w < 2 ^ w by omega
  have h2 : Fits w 2 := (Nat.le_add_right 2 _).trans_lt hL
  have h1 : Fits w 1 := (by decide : 1 ≤ 2).trans_lt h2
  let st (p : PhysPort) := AddressSpace.ofMem w (physPortWords h w p)
    (if p = .cfg then canonicalCfgWord h w else fun _ => 0)
  obtain ⟨mem, hmlt, hmpre, hmge, hhdr, hdec⟩ := exists_pack_decodePhysStore (base := 2) h
    (fun _ => 1) (fun _ => 1) st (fun _ => h1)
    (fun i => (physPrefixLens_le_fullSpaceWords h w i).trans_lt hfs_fit) (fun _ => rfl)
    (fun _ => rfl) (fun p => ofMem_bounded fun a _ => by
      cases p <;> first | exact fits_zero w | exact canonicalCfgWord_fits h le_rfl le_rfl a)
  let x₀ : Cslib.WordRAM.Data 19 := ⟨fun j => if j.val = 1 then 1 else if j.val = 16 then 2
    else if j.val = 17 then L else if j.val = 18 then w else 0, mem⟩
  have hx₀ : x₀.Bounded w := ⟨fun j => by
      dsimp only [x₀]
      split_ifs <;> first | exact h1 | exact h2 | exact hL | exact fits_self w | exact fits_zero w,
    fun a => (Nat.lt_or_ge a L).elim (hmlt a) fun ha => (hmge a ha).le.trans_lt h1⟩
  let x_p := decodePhysData h w 2 L rg x₀
  let code : AddressSpace.Code physSig .exact 2 := .seq (.rand 0 1) (.op (.store .rKeys rfl 1 0))
  have hrk : 1 < (x_p.addressSpaces .rKeys).frontier := (by decide : 1 < 2).trans_le
    ((Nat.le_add_left 2 _).trans_eq (congrArg AddressSpace.frontier (congrFun hdec .rKeys)).symm)
  have hrand : CodeExecDist (σ := physSig) (B := .exact) w (.rand 0 1) x_p
      (fun p => (x_p.addressSpaces p).frontier) 1
      ((ProbComp.unifFin 1).eval.map fun j => x_p.set 0 j.val) := .rand (fun _ => le_rfl) h1
  have hcd := hrand.seq_const (c₂ := .op (.store .rKeys rfl 1 0)) (B₂ := 1)
    (μ₂ := fun y => PMF.pure (y.write .rKeys (y.regs 1) (y.regs 0)))
    (T₂ := fun _ => ((1 : ℕ) : ℝ≥0∞)) (fun y hy => by
      obtain ⟨j, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
      exact .of_codeExecPeak ((CodeExecPeak.store (σ := physSig) (B := .exact)
        (x := x_p.set 0 j.val) (t := .rKeys) (ht := rfl) (a := 1) (s := 0)
        ((Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) j.val x_p.regs).le.trans_lt hrk)
        ((Function.update_self (0 : Fin 2) j.val x_p.regs).le.trans_lt
          ((Nat.le_of_lt_succ j.isLt).trans_lt h1))).mono
        (fun _ _ ⟨hz, hp⟩ => ⟨hz, fun t => (hp t).le⟩) le_rfl)) (fun _ _ => Nat.cast_one.le)
  obtain ⟨ν, hflat, hrep⟩ := compilePhysToFlat_execDist (base := 2) (L := L) h
    exactAdditiveSimExact rg hx₀ rfl rfl rfl hhdr hcd
  refine ⟨h, compilePhysToFlat exactAdditiveSimExact rg code, x₀, _, ν, fullSpaceWords_le h,
    Eq.mpr (congrArg (CfgRep h w) (congrFun hdec .cfg)) ⟨le_rfl, fun _ hi => ite_eq_left hi⟩,
    compilePhysToFlat_not_readsWidth _ _ (mt (readsWidth_seq ..).mp
      (not_or.mpr ⟨readsWidth_rand 0 1, mt (readsWidth_op _).mp id⟩)),
    hflat.mono (le_of_eq (by rw [one_add_one_eq_two,
      ← (Nat.cast_ofNat : ((26 : ℕ) : ℝ≥0∞) = 26), ← (Nat.cast_ofNat : ((3 : ℕ) : ℝ≥0∞) = 3),
      ← (Nat.cast_ofNat : ((2 : ℕ) : ℝ≥0∞) = 2), ← (Nat.cast_ofNat : ((32 : ℕ) : ℝ≥0∞) = 32),
      ← Nat.cast_mul, ← Nat.cast_add])), hrep, fun z hz => ?_⟩
  have hf := hrep.support_inv z hz
  exact ⟨hf.bounded, hf.modifies, (hf.below_eq 0 (by decide)).trans (hmpre 0),
    (hf.below_eq 1 (by decide)).trans (hmpre 1),
    (hf.modifies L Finset.notMem_range_self).trans (hmge L le_rfl)⟩

/-- Instantiates `exists_sampleSubtreeSeeds_flat` on `CoreFlatRegs.mkContiguous`, proving
`¬ReadsWidth` unconditionally and invoking the flat emitter at `c.lvl0 = 1` and `base = 2`
conditionally on a packed state satisfying `SampleSubtreeCorePre` (whose `ClmulTabRep`,
`LevelDescTableRep`, and staged `EntryTupInv` are not populated here). -/
private example :
    ∃ (nScr cTot : ℕ)
      (flat : Cslib.WordRAM.Code .exact ((4 + nScr) + 2 * 6 + 2 + 1 + 2)),
      let rg := CoreFlatRegs.mkContiguous (4 + nScr)
      ¬flat.ReadsWidth ∧
      ∀ {U V n R p_min q_min p_max q_max : ℕ}
        {h : ValidRegime U V n R p_min q_min p_max q_max}
        (c : SubtreeLoopCtx h)
        (x₀ : Cslib.WordRAM.Data ((4 + nScr) + 2 * 6 + 2 + 1 + 2)),
        let P := canonicalSchedule h
        let L := 2 + fullSpaceWords h c.w
        let st₀ := decodePhysStore h c.w 2 L x₀.mem
        c.lvl0 = 1 → x₀.Bounded c.w →
        x₀.regs (rg.rm rg.rBase0) = 2 → x₀.regs rg.rLen = L →
        (∀ i : Fin 4, x₀.regs (rg.rm (rg.pack.regMap (Fin.castAdd nScr i))) =
          WordEncoding.encode (⟨c.lvl0, c.u₀.val, c.len, c.useAlt⟩ : SampleSubtreeArgs) i) →
        HasPackHeaderAt 2 (physPrefixLens h c.w) (AddressSpace.ofMem c.w L x₀.mem) →
        CfgRep h c.w (st₀ .cfg) → SampleSubtreeCorePre c (st₀ .core).mem →
        ∃ ν : PMF (Cslib.WordRAM.Data ((4 + nScr) + 2 * 6 + 2 + 1 + 2)),
          ExecCodeDistBounded c.w L flat x₀ ν
            ((152 + 3 * (cTot * ∑ j ∈ Finset.Icc c.lvl0 P.depth,
              subtreeCount P c.lvl0 j * subtreeNodeCost P j) : ℕ) : ℝ≥0∞) ∧
          (P.nLow 1 ≤ c.len → ∀ g : P.SeedAssignment,
            (ν.map fun z => c.seeds (decodePhysStore h c.w 2 L z.mem .core).mem) g =
              subtreeSeedDensity P (canonicalSchedule_concentrationReady h)
                c.S c.lvl0 c.u₀ (c.seeds (st₀ .core).mem) g) ∧
          ∀ z ∈ ν.support,
            z.Bounded c.w ∧
            (∀ p : PhysPort, p ≠ .core → decodePhysStore h c.w 2 L z.mem p = st₀ p) ∧
            SampleSubtreeMemPost c (st₀ .core).mem (decodePhysStore h c.w 2 L z.mem .core).mem := by
  obtain ⟨nScr, cTot, emit, hflat⟩ := exists_sampleSubtreeSeeds_flat
  let r_p := (4 + nScr) + 2 * 6 + 2 + 1
  obtain ⟨hnw, hrun⟩ := hflat (CoreFlatRegs.mkContiguous (4 + nScr))
  refine ⟨nScr, cTot, emit (CoreFlatRegs.mkContiguous (4 + nScr)), hnw,
    fun c x₀ _ hx₀ hb0 hLen hin hhdr hcfg hpre => ?_⟩
  obtain ⟨ν, hex, hlaw, hsup⟩ := hrun
    (fun he => Nat.succ_ne_self r_p (show r_p + 1 = r_p from congrArg Fin.val he))
    c x₀ hx₀ hb0 hLen hin hhdr hcfg hpre
  exact ⟨ν, hex, fun hlo => hlaw (fun _ => hlo), fun z hz =>
    let ⟨hbd, _, _, _, hkeep, hpost, _⟩ := hsup z hz
    ⟨hbd, hkeep, hpost⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

end
