/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Ports
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.RebuildSplice
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.RebuildStages
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.RebuildSubtree
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Pass2Ports
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.RebuildAncSplice
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.RebuildPreCtx
import CslibFrontier.Tactic.RealizeStore

/-!
# Seven-Word Multi-Port Subtree Rebuild (`SubtreeRebuild.Rebuild`)

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Algorithm 4 (`Rehash`) in Section 5.5 and Section 5.6). Implements the two-port deterministic
subtree rebuild `subtreeRebuild : RebuildArgs → Store.Prog coreSig Unit`, loading slots `1..92` of
read-only `CorePort.cfg` via `Layout.loadCfgSlice` (`92` store reads; `mkStage1Input` and
`mkStage3Input` consume `51` distinct `canonicalCfgWord` slots, including `c 0` for `c 0 + 1 = V`
and `c 36` for `0 + scratchWords = clmulBase`, plus literal `0` for `scratchBase`; when
`opMode ≠ 0`, `SubtreeRebuild.pass2Relocate` additionally reads slots `21`, `29`, `30`, and `32`,
for `55` of the `95` `canonicalCfgWord` slots in total), then composing `rebuildStage1Prog` (Pass 1
+ optional root-pool pre-allocation), `SubtreeRebuild.pass2Relocate` (skipped at `opMode = 0`), and
`rebuildStage3Prog` (Pass-3 init, in-subtree writeback, and level-1 root finalization or
strict-ancestor writeback) at `base = 0`.

## Main definitions

* `SubtreeRebuild.RebuildArgs`, `SubtreeRebuild.encRebuildArgs`: `7`-word runtime argument record
  `(lvl0, rootU1, subRoot, len, extLen, freshValLow, opMode)` and faithful register encoding.
* `SubtreeRebuild.subtreeRebuild`, `SubtreeRebuild.RebuildStorePre`: non-exposed two-port
  `Store.Prog coreSig Unit` and its non-exposed safety domain.
* `SubtreeRebuild.RebuildLvl1Ctx`, `SubtreeRebuild.RebuildLvl1Post`: `RootSubtreeRep`-scoped
  `ℓ₀ = 1` contract (`opMode ∈ {0, 1, 2, 3}`, arbitrary `cnts` on `[0, 2 * P.numNodes 1)`, relaxed
  load window via `SubtreeLoadReady`, explicit `root_id_inj`, pre-push `oldCode` at `cnts u₁.val`).
* `SubtreeRebuild.RebuildLvl1FullCtx`, `SubtreeRebuild.RebuildGe2Ctx`,
  `SubtreeRebuild.RebuildFullPost`: full-tree `TreeStoreRep`, `WellFormedPadded`, and
  `stepWaitSubtreeRehash` contracts for `ℓ₀ = 1` and `2 ≤ ℓ₀ ≤ depth` (`opMode ∈ {1, 2, 3}`).

## Main results

* `SubtreeRebuild.realizes_subtreeRebuild`: uniform parameter-free `Store.Realizes coreSig .exact`
  certificate (`work = 0`) for `subtreeRebuild`.
* `SubtreeRebuild.subtreeRebuild_lvl1_storeTriple`: `RootSubtreeRep`-scoped `ℓ₀ = 1`
  `Store.StoreTriple` with worst-case, `100 * rootPoolPot` amortized, and guarded `rootForestPot`
  amortized bounds (retaining `+ 2500 * readRootInsCount` on the left-hand side).
* `SubtreeRebuild.subtreeRebuild_lvl1_full_storeTriple`,
  `SubtreeRebuild.subtreeRebuild_ge2_storeTriple`: full-tree `Store.StoreTriple`s for `ℓ₀ = 1` and
  `2 ≤ ℓ₀ ≤ depth` (`opMode ∈ {1, 2, 3}`).

## Implementation notes

* All three `StoreTriple`s require only weak `U ≤ 2 ^ w` and strict `V < 2 ^ w` (because `cfg[0]`
  is omitted from the `1..92` slice, while `LeafSpillParams.valBound = c 0 + 1 = V` must fit in a
  word), preserve `CorePort.cfg` and every word in `[totalSpaceWords h w, (s .core).frontier)`, and
  omit `Memory.WellFormed` on the pre-rebuild state `m_pre`.
* `Layout.coreSig_peak_eq` specializes `Store.peak_eq_of_not_canGrow` to `coreSig`, showing
  pointwise `Store.peak` equals (and never exceeds) the initial port frontier (used for
  `subtreeRebuild` in Section 4).
* Section 4 includes a closed `private example` (without unfolding `thresholdLogN`) checking
  `realizes_subtreeRebuild`, plus (at `U = 2 ^ w - 1`, `Fits w U ∧ 2 ^ w ≤ U + n`,
  `V ∈ {1, 2 ^ w - 1}`) `CfgRep`, `loadCfgSlice_of_cfgRep` for `92` words at offset `1`,
  `mkStage1Input`/`mkStage3Input` equality, `coreSig_peak_eq`, `rebuildFp_port_empty` on all
  `11` preserved regions, and the `opMode = 0` amortized cost, and (at
  `U = 2 ^ (2 * L'), w = 2 * L', V = 2`) `3 ≤ depth` and `Fits (2 * L')` for every
  `canonicalCfgWord` slot below `cfgWords`; plus a conditional `private example` (not a closed
  non-vacuity witness) invoking all three `StoreTriple`s (extracting `RebuildFullPost.splice` at
  `ℓ₀ = 1`, `ℓ₀ = 2`, and `ℓ₀ = 3`) and `RootSubtreeRep.of_sibling_write`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.WordRAM.AddressSpace Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Bitstream DfsCoordSpec DfsLevelDesc InnerStorageWait Layout LeafMinimap LeafSort LeafSpillover
open Ops RootPool RootStorage SubtreeHarvest SubtreePrePass SubtreeSample SubtreeSpace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm
open scoped BigOperators

/-! ## Section 1: `RebuildArgs`, `subtreeRebuild`, Realization, and `Store.peak` -/

/-- Seven-word runtime argument record for `subtreeRebuild`. -/
structure RebuildArgs where
  /-- Root level `ℓ₀` (`1 ≤ ℓ₀ ≤ depth`) of the rebuilt subtree. -/
  lvl0 : ℕ
  /-- Owning level-1 root index `u₁ < P.numNodes 1`. -/
  rootU1 : ℕ
  /-- Subtree root node index `u₀ < P.numNodes ℓ₀`. -/
  subRoot : ℕ
  /-- Number of packed item records in the subtree buffer. -/
  len : ℕ
  /-- Number of external strict-ancestor slot entries (used at `2 ≤ ℓ₀`). -/
  extLen : ℕ
  /-- Fresh-insert low-value payload `< 2 ^ valLowBitsOf h` (unused at `opMode = 0`). -/
  freshValLow : ℕ
  /-- Operation mode: `0` (init, `ℓ₀ = 1` only), `1` (insert), `2` (delete), `3` (rebuild). -/
  opMode : ℕ
  deriving DecidableEq

/-- Faithful `7`-word register encoding of `RebuildArgs`. -/
word_enc_structure encRebuildArgs : RebuildArgs where
  lvl0 : wordWords, rootU1 : wordWords, subRoot : wordWords, len : wordWords,
  extLen : wordWords, freshValLow : wordWords, opMode : wordWords

instance : WordEncoding RebuildArgs := ⟨7, encRebuildArgs⟩

private def loadRebuildCfg (_ : Unit) : Store.Prog coreSig (Fin 92 → ℕ) :=
  loadCfgSlice 92 1

private theorem loadRebuildCfg_res (s : AddressSpaceStore CorePort) :
    (Store.spec coreSig 0).clientResult s (loadRebuildCfg ()) =
      fun i : Fin 92 => (s .cfg).mem (1 + i.val) :=
  (loadCfgSlice_run 92 1 s).1

private theorem loadRebuildCfg_state (s : AddressSpaceStore CorePort) :
    (Store.spec coreSig 0).clientState s (loadRebuildCfg ()) = s :=
  let ⟨_, hs, _, _⟩ := loadCfgSlice_run 92 1 s
  hs

private theorem realizes_loadRebuildCfg :
    Store.Realizes coreSig .exact loadRebuildCfg WordEncoding.encode
      (Function.Embedding.refl (Fin 92 → ℕ)) (fun w _ _ => Fits w 92) (fun _ _ => 0) :=
  realizes_loadCfgSlice 91 1

private abbrev mkCfgFe (c : Fin 92 → ℕ) : RootForestEnv :=
  ⟨c 1, c 2, c 3, c 4, c 5, c 6, c 7, c 8, c 9, c 10, c 11, c 12, c 13, c 14⟩

private abbrev mkCfgLs (c : Fin 92 → ℕ) : LeafStageEnv :=
  ⟨⟨c 1, c 2, c 41, c 23, c 42, c 43, c 44, c 45, c 46⟩,
    c 15, c 47, c 70, c 56, c 57, c 73, c 54, c 16, c 74, c 71, c 72, c 78, c 22⟩

private abbrev mkCfgSw (c : Fin 92 → ℕ) : StepWaitCtx :=
  ⟨⟨⟨c 1, c 2, c 36, 0, c 37, c 38, c 39⟩, c 17, c 18⟩, c 15⟩

private abbrev mkStage1Input (c : Fin 92 → ℕ) (a : RebuildArgs) : RebuildStage1Args :=
  ⟨⟨mkCfgLs c, mkCfgSw c, c 91, c 25, c 26, c 27, c 30, c 8, a.lvl0, a.subRoot, a.len⟩,
    mkCfgFe c, a.rootU1, a.opMode⟩

private abbrev mkStage3Input (c : Fin 92 → ℕ) (a : RebuildArgs) (c1 : ℕ) : RebuildStage3Args :=
  ⟨⟨mkCfgFe c,
      ⟨mkCfgLs c, ⟨c 1, c 0 + 1, c 52, c 53, c 24⟩, ⟨c 2, c 1, c 17, c 18, c 21, c 10⟩⟩,
      c 30, a.lvl0, a.rootU1, a.len, a.opMode⟩,
    mkCfgSw c, a.subRoot, c 19, a.extLen, c1⟩

private def maybePass2 (a : RebuildArgs) : Store.Prog coreSig Unit :=
  if a.opMode = 0 then pure ()
  else pass2Relocate ⟨a.lvl0, a.rootU1, a.subRoot, a.len, a.freshValLow⟩

private def MaybePass2Pre (w : ℕ) (a : RebuildArgs) (s : AddressSpaceStore CorePort) : Prop :=
  Fits w 0 ∧
  (a.opMode ≠ 0 →
    Pass2RelocateStorePre w ⟨a.lvl0, a.rootU1, a.subRoot, a.len, a.freshValLow⟩ s)

private theorem realizes_maybePass2 :
    Store.Realizes coreSig .exact maybePass2 WordEncoding.encode WordEncoding.encode
      MaybePass2Pre (fun _ _ => 0) := by
  realize [realizes_pass2Relocate]
  exact h.2 (by omega)

/-- Non-exposed two-port deterministic subtree rebuild: loads `cfg[1..92]`, runs
`rebuildStage1Prog` on `.core`, runs `pass2Relocate` when `a.opMode ≠ 0`, and runs
`rebuildStage3Prog` on `.core`. -/
def subtreeRebuild (a : RebuildArgs) : Store.Prog coreSig Unit := do
  let c ← loadRebuildCfg ()
  let c1 ← Store.onPort .core rfl (rebuildStage1Prog (mkStage1Input c a))
  maybePass2 a
  Store.onPort .core rfl (rebuildStage3Prog (mkStage3Input c a c1))

private def RebuildStorePreBody (w : ℕ) (a : RebuildArgs)
    (s : AddressSpaceStore CorePort) : Prop :=
  let c : Fin 92 → ℕ := fun i => (s .cfg).mem (1 + i.val)
  let inp1 := mkStage1Input c a
  let p1 : Store.Prog coreSig ℕ := Store.onPort .core rfl (rebuildStage1Prog inp1)
  let c1 := (Store.spec coreSig 0).clientResult s p1
  let s₁ := (Store.spec coreSig 0).clientState s p1
  let s₂ := (Store.spec coreSig 0).clientState s₁ (maybePass2 a)
  let inp3 := mkStage3Input c a c1
  Fits w 0 ∧ Fits w 1 ∧ Fits w 92 ∧ Fits w (c 0 + 1) ∧
    (s .core).width = w ∧ Fits w (s .core).frontier ∧
    RebuildStage1Pre w inp1 ⟨(s .core).mem, (s .core).frontier⟩ ∧
    ((Memory.spec 0).clientState ⟨(s .core).mem, (s .core).frontier⟩
      (rebuildStage1Prog inp1)).frontier ≤ (s .core).frontier ∧
    MaybePass2Pre w a s₁ ∧
    (s₂ .core).width = w ∧ Fits w (s₂ .core).frontier ∧
    RebuildStage3Pre w inp3 ⟨(s₂ .core).mem, (s₂ .core).frontier⟩ ∧
    ((Memory.spec 0).clientState ⟨(s₂ .core).mem, (s₂ .core).frontier⟩
      (rebuildStage3Prog inp3)).frontier ≤ (s₂ .core).frontier

/-- Non-exposed safety domain for `subtreeRebuild`, discharged by the three
`subtreeRebuild_*_storeTriple` theorems. -/
def RebuildStorePre (w : ℕ) (a : RebuildArgs) (s : AddressSpaceStore CorePort) : Prop :=
  RebuildStorePreBody w a s

/-- Uniform parameter-free `Store.Realizes coreSig .exact` certificate (`work = 0`) for
`subtreeRebuild`. -/
theorem realizes_subtreeRebuild :
    Store.Realizes coreSig .exact subtreeRebuild WordEncoding.encode WordEncoding.encode
      RebuildStorePre (fun _ _ => 0) := by
  realize [realizes_loadRebuildCfg, realizesBounded_rebuildStage1, realizes_maybePass2,
    realizesBounded_rebuildStage3]
  all_goals
    obtain ⟨-, -, -, _, _, _, _, _, _, _, _, _, _⟩ := h
    simp only [loadRebuildCfg_res, loadRebuildCfg_state]
    assumption

/-! ## Section 2: Configuration-Slice Decoding and Shared Store Composer -/

section Compose

variable {U V n R p_min q_min p_max q_max : ℕ}

private theorem mkStageInputs_eq (h : ValidRegime U V n R p_min q_min p_max q_max)
    {w : ℕ} {b : Cslib.WordRAM.AddressSpace} (hcfg : CfgRep h w b) (a : RebuildArgs) (c1 : ℕ) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w 0
    let c : Fin 92 → ℕ := fun i => b.mem (1 + i.val)
    mkStage1Input c a =
      ⟨Pass1AssignInput.ofLayout tl (chooseTabOffOf P) a.lvl0 a.subRoot a.len,
        tl.fe, a.rootU1, a.opMode⟩ ∧
    mkStage3Input c a c1 =
      RebuildStage3Args.ofLayout tl a.lvl0 a.rootU1 a.subRoot a.len a.extLen a.opMode c1 := by
  intro P tl c
  have hceq : c = fun i : Fin 92 => canonicalCfgWord h w (1 + i.val) :=
    funext fun i => hcfg.2 (1 + i.val) (show 1 + i.val < 95 by omega)
  have hcleq : tl.wl.scratchWords = tl.dfs.sc.clmulBase := (Nat.zero_add _).symm
  have hVeq : V - 1 + 1 = tl.sp.valBound :=
    (Nat.sub_add_cancel h.val_pos).trans (canonicalSchedule_valBound h).symm
  have hsw : (⟨⟨⟨tl.fe.w, tl.fe.streamBase, tl.wl.scratchWords, 0, tl.dfs.sc.bTri,
      tl.dfs.sc.dtChars, tl.dfs.sc.dtRep⟩, tl.dfs.descBaseOff, tl.dfs.descFieldBits⟩,
      tl.dfs.depth⟩ : StepWaitCtx) = stepWaitCtxOf tl := by
    rewrite [hcleq]
    rfl
  have hsp : (⟨tl.fe.w, V - 1 + 1, tl.sp.muLo, tl.sp.muHi, tl.sp.memBits⟩ : LeafSpillParams) =
      tl.sp := by
    rewrite [hVeq]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hceq]
    exact congrArg (fun sw => (⟨⟨tl.leafStageEnv, sw, chooseTabOffOf P, tl.wl.workRadixArrOff,
      tl.wl.workRadixTmpOff, tl.wl.workRadixCntOff, tl.wl.workSubtreeItemsOff, tl.fe.ptrBits,
      a.lvl0, a.subRoot, a.len⟩, tl.fe, a.rootU1, a.opMode⟩ : RebuildStage1Args)) hsw
  · rw [hceq]
    have h3 := congr (congrArg (fun sp sw => (⟨⟨tl.fe, ⟨tl.leafStageEnv, sp, innerParamsOf tl⟩,
      tl.wl.workSubtreeItemsOff, a.lvl0, a.rootU1, a.len, a.opMode⟩,
      sw, a.subRoot, tl.wl.workRootOverflowSlotsOff, a.extLen, c1⟩ : RebuildStage3Args)) hsp) hsw
    exact h3

private theorem rb_store_cost_le {a : RebuildArgs} {s s₁ s₂ : AddressSpaceStore CorePort}
    {inp1 : RebuildStage1Args} {inp3 : RebuildStage3Args} {c1 b2 : ℕ}
    (hinp1 : mkStage1Input (fun i : Fin 92 => (s .cfg).mem (1 + i.val)) a = inp1)
    (hr10 : (Store.spec coreSig 0).clientResult s
      (Store.onPort .core rfl (rebuildStage1Prog inp1)) = c1)
    (hs10 : (Store.spec coreSig 0).clientState s
      (Store.onPort .core rfl (rebuildStage1Prog inp1)) = s₁)
    (hs20 : (Store.spec coreSig 0).clientState s₁ (maybePass2 a) = s₂)
    (hinp3 : mkStage3Input (fun i : Fin 92 => (s .cfg).mem (1 + i.val)) a c1 = inp3)
    (hce1 : Store.cost (Store.onPort (σ := coreSig) .core rfl (rebuildStage1Prog inp1)) s =
      memoryCost (rebuildStage1Prog inp1) ⟨(s .core).mem, (s .core).frontier⟩)
    (hcb2 : Store.cost (maybePass2 a) s₁ ≤ b2)
    (hce3 : Store.cost (Store.onPort (σ := coreSig) .core rfl (rebuildStage3Prog inp3)) s₂ =
      memoryCost (rebuildStage3Prog inp3) ⟨(s₂ .core).mem, (s₂ .core).frontier⟩) :
    Store.cost (subtreeRebuild a) s ≤
      92 + memoryCost (rebuildStage1Prog inp1) ⟨(s .core).mem, (s .core).frontier⟩ + b2 +
        memoryCost (rebuildStage3Prog inp3) ⟨(s₂ .core).mem, (s₂ .core).frontier⟩ := by
  obtain ⟨hr_l, hs_l, hc_l, _⟩ := loadCfgSlice_run 92 1 s
  change Store.cost ((loadCfgSlice 92 1).bind _) s ≤ _
  rw [Store.cost_bind, hc_l, hr_l, hs_l]
  change 92 + Store.cost ((Store.onPort (σ := coreSig) .core rfl
    (rebuildStage1Prog (mkStage1Input (fun i : Fin 92 => (s .cfg).mem (1 + i.val)) a))).bind _)
    s ≤ _
  rw [hinp1, Store.cost_bind, hce1, hr10, hs10]
  change 92 + (_ + Store.cost ((maybePass2 a).bind _) s₁) ≤ _
  rw [Store.cost_bind, hs20, hinp3, hce3]
  omega

private theorem rb_store_compose {w b1 b2 b3 bTot : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) (hV : V < 2 ^ w)
    {a : RebuildArgs} {s : AddressSpaceStore CorePort}
    {Q1 : ℕ → Memory.State → Prop} {Q2 : ℕ → Memory.State → Memory.State → Prop}
    {Q3 : ℕ → Memory.State → Memory.State → Memory.State → Prop}
    (hcfg : CfgRep h w (s .cfg)) (hw : (s .core).width = w)
    (hwf : Memory.WellFormed w ⟨(s .core).mem, (s .core).frontier⟩)
    (hs1 :
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      let inp1 : RebuildStage1Args :=
        ⟨Pass1AssignInput.ofLayout tl (chooseTabOffOf P) a.lvl0 a.subRoot a.len,
          tl.fe, a.rootU1, a.opMode⟩
      RebuildStage1Pre w inp1 ⟨(s .core).mem, (s .core).frontier⟩ ∧
      Memory.FramedTriple w ⟨(s .core).mem, (s .core).frontier⟩ (rebuildStage1Prog inp1) b1
        (subtreeStepModSet h w 0) Q1)
    (hQ1fr : ∀ c1 t, Q1 c1 t → t.frontier = (s .core).frontier)
    (hs2 : ∀ c1 (s₁ : AddressSpaceStore CorePort),
      s₁ .cfg = s .cfg → (s₁ .core).width = w → (s₁ .core).frontier = (s .core).frontier →
      Q1 c1 ⟨(s₁ .core).mem, (s₁ .core).frontier⟩ →
      MaybePass2Pre w a s₁ ∧
      Store.StoreTriple w s₁ (maybePass2 a) b2 (StoreFootprint.only {.core}) fun _ s₂ =>
        s₂ .cfg = s₁ .cfg ∧
        (∀ idx, totalSpaceWords h w ≤ idx → idx < (s₁ .core).frontier →
          (s₂ .core).mem idx = (s₁ .core).mem idx) ∧
        Memory.WellFormed w ⟨(s₂ .core).mem, (s₂ .core).frontier⟩ ∧
        Q2 c1 ⟨(s₁ .core).mem, (s₁ .core).frontier⟩ ⟨(s₂ .core).mem, (s₂ .core).frontier⟩)
    (hs3 : ∀ c1 m₁ m₂, Q1 c1 m₁ → Q2 c1 m₁ m₂ →
      let inp3 := RebuildStage3Args.ofLayout (canonicalTreeLayout h w 0)
        a.lvl0 a.rootU1 a.subRoot a.len a.extLen a.opMode c1
      RebuildStage3Pre w inp3 m₂ ∧
      Memory.FramedTriple w m₂ (rebuildStage3Prog inp3) b3 (subtreeStepModSet h w 0)
        (fun _ t => Q3 c1 m₁ m₂ t) ∧
      ∀ t, Q3 c1 m₁ m₂ t → t.frontier = m₂.frontier)
    (hcost : 92 + b1 + b2 + b3 ≤ bTot) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w 0
    let inp1 : RebuildStage1Args :=
      ⟨Pass1AssignInput.ofLayout tl (chooseTabOffOf P) a.lvl0 a.subRoot a.len,
        tl.fe, a.rootU1, a.opMode⟩
    RebuildStorePre w a s ∧
    Store.StoreTriple w s (subtreeRebuild a) bTot (StoreFootprint.only {.core}) fun _ s' =>
      s' .cfg = s .cfg ∧ (s' .core).width = w ∧ (s' .core).frontier = (s .core).frontier ∧
      (∀ idx, totalSpaceWords h w ≤ idx → idx < (s .core).frontier →
        (s' .core).mem idx = (s .core).mem idx) ∧
      ∃ c1 m₁ m₂, Q1 c1 m₁ ∧ Q2 c1 m₁ m₂ ∧ Q3 c1 m₁ m₂ ⟨(s' .core).mem, (s' .core).frontier⟩ ∧
        Store.cost (subtreeRebuild a) s ≤
          92 + memoryCost (rebuildStage1Prog inp1) ⟨(s .core).mem, (s .core).frontier⟩ + b2 +
            memoryCost (rebuildStage3Prog (RebuildStage3Args.ofLayout tl
              a.lvl0 a.rootU1 a.subRoot a.len a.extLen a.opMode c1)) m₂ := by
  intro P tl inp1
  obtain ⟨hf95, hld⟩ := loadCfgSlice_of_cfgRep h hU hV.le 92 1 (by decide) hcfg
  have hM (idx : ℕ) := subtreeStepModSet_lt_totalSpaceWords (w := w) (idx := idx) h
  obtain ⟨hp1, hft1⟩ := hs1
  have hinp1 : mkStage1Input (fun i : Fin 92 => (s .cfg).mem (1 + i.val)) a = inp1 :=
    (mkStageInputs_eq h hcfg a 0).1
  obtain ⟨hfr1, hce1, hst1⟩ := onPort_core_step h hw hwf hM hft1 hQ1fr
  let c1 := (Store.spec coreSig 0).clientResult s (Store.onPort .core rfl (rebuildStage1Prog inp1))
  let s₁ := (Store.spec coreSig 0).clientState s (Store.onPort .core rfl (rebuildStage1Prog inp1))
  obtain ⟨hv1, hcb1, hm1, hcfg1, hw1, hfe1, htl1, hq1⟩ := Store.storeTriple_iff.mp hst1
  rw [Store.clientResult_width, Store.clientState_width] at hq1
  rw [Store.clientState_width] at hm1 hcfg1 hw1 hfe1 htl1
  obtain ⟨hp2, hst2⟩ := hs2 c1 s₁ hcfg1 hw1 hfe1 hq1
  let s₂ := (Store.spec coreSig 0).clientState s₁ (maybePass2 a)
  obtain ⟨hv2, hcb2, hm2, hcfg2, htl2, hwf2, hq2⟩ := Store.storeTriple_iff.mp hst2
  rw [Store.clientState_width] at hm2 hcfg2 htl2 hwf2 hq2
  have hw2 : (s₂ .core).width = w := (hm2.width_eq .core).trans hw1
  have hfe2 := (hm2.frontier_eq .core (Set.notMem_empty _)).trans hfe1
  let inp3 := RebuildStage3Args.ofLayout tl a.lvl0 a.rootU1 a.subRoot a.len a.extLen a.opMode c1
  obtain ⟨hp3, hft3, hQ3fr⟩ := hs3 c1 _ _ hq1 hq2
  obtain ⟨hfr3, hce3, hst3⟩ := onPort_core_step h hw2 hwf2 hM hft3 (fun _ => hQ3fr)
  have hinp3 : mkStage3Input (fun i : Fin 92 => (s .cfg).mem (1 + i.val)) a c1 = inp3 :=
    (mkStageInputs_eq h hcfg a c1).2
  obtain ⟨hv3, hcb3, hm3, hcfg3, hw3, hfe3, htl3, hq3⟩ := Store.storeTriple_iff.mp hst3
  let p1 : Store.Prog coreSig ℕ := Store.onPort .core rfl (rebuildStage1Prog inp1)
  have hr10 : (Store.spec coreSig 0).clientResult s p1 = c1 := rfl
  have hsc := rb_store_cost_le hinp1 hr10 rfl rfl hinp3 hce1 hcb2 hce3
  refine ⟨?_, ?_⟩
  · dsimp only [RebuildStorePre, RebuildStorePreBody]
    rw [hinp1, hr10, hinp3]
    have hc0 := (congrArg (· + 1) (hcfg.2 1 (by decide))).trans (Nat.sub_add_cancel h.val_pos)
    exact ⟨fits_zero w, (by decide : 1 ≤ cfgWords).trans_lt hf95,
      (by decide : 92 ≤ cfgWords).trans_lt hf95, hc0.le.trans_lt hV, hw, hwf.frontier_fits, hp1,
      hfr1, hp2, hw2, hwf2.frontier_fits, hp3, hfr3⟩
  · obtain ⟨hv0, _, _, hr0, hs0⟩ := Store.storeTriple_iff.mp hld
    have hr1w : (Store.spec coreSig w).clientResult s p1 = c1 := Store.clientResult_width w p1 s
    have hs1w : (Store.spec coreSig w).clientState s p1 = s₁ := Store.clientState_width w p1 s
    have hs2w : _ = s₂ := Store.clientState_width w (maybePass2 a) s₁
    have hst_eq : (Store.spec coreSig w).clientState s (subtreeRebuild a) =
        (Store.spec coreSig w).clientState s₂
          (Store.onPort .core rfl (rebuildStage3Prog inp3)) := by
      dsimp only [subtreeRebuild, loadRebuildCfg]
      rw [StateTransitionSpec.clientState_bind, hr0, hs0, hinp1,
        StateTransitionSpec.clientState_bind, hr1w, hs1w,
        StateTransitionSpec.clientState_bind, hs2w, hinp3]
    have htot := (hsc.trans (Nat.add_le_add (Nat.add_le_add_right
      (Nat.add_le_add_left (hce1.symm.le.trans hcb1) 92) b2) (hce3.symm.le.trans hcb3))).trans hcost
    rw [Store.storeTriple_iff, hst_eq]
    refine ⟨?_, htot, (hm1.trans hm2).trans hm3, hcfg3.trans (hcfg2.trans hcfg1), hw3,
      hfe3.trans hfe2, fun idx hlo hhi => (htl3 idx hlo (lt_of_lt_of_eq hhi hfe2.symm)).trans
        ((htl2 idx hlo (lt_of_lt_of_eq hhi hfe1.symm)).trans (htl1 idx hlo hhi)),
      c1, _, _, hq1, hq2, hq3, hsc⟩
    dsimp only [subtreeRebuild, loadRebuildCfg]
    refine (Store.validHistory_bind w (loadCfgSlice 92 1) _ s).mpr ⟨hv0, ?_⟩
    rw [hr0, hs0]
    refine (Store.validHistory_bind w _ _ s).mpr ⟨by rwa [hinp1], ?_⟩
    rw [hinp1, hr1w, hs1w]
    exact (Store.validHistory_bind w (maybePass2 a) _ s₁).mpr ⟨hv2, by rwa [hs2w, hinp3]⟩

private theorem rb_pass2_step {w ℓ₀ u₁ extLen c1 : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    (h1 : 1 ≤ ℓ₀) {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {g : (canonicalSchedule h).SeedAssignment} {S : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {a : RebuildArgs} {xk : Fin a.len → Fin (canonicalSchedule h).paddedUniv}
    {oldCode : Fin a.len → ℕ}
    {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
    {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {m₀ : Memory.State} {s₁ : AddressSpaceStore CorePort}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) (hfr : totalSpaceWords h w ≤ m₀.frontier)
    (hcfg : CfgRep h w (s₁ .cfg)) (hw : (s₁ .core).width = w)
    (hlvl : a.lvl0 = ℓ₀) (hru : a.rootU1 = u₁) (hsr : a.subRoot = u₀.val)
    (hu₁ : u₁ < (canonicalSchedule h).numNodes 1) (hop : a.opMode ≠ 0)
    (hload : SubtreeLoadReady (canonicalSchedule h) g S ℓ₀ hℓ₀ u₀)
    (hxk_inj : Function.Injective xk) (hxk_img : Finset.univ.image xk = g.activeAt S ℓ₀ hℓ₀ u₀)
    (hfresh : a.freshValLow < 2 ^ valLowBitsOf h) (hold_inj : Function.Injective oldCode)
    (hc1_le : ℓ₀ = 1 → c1 ≤ cnts u₁ + rebuildStage1Add (canonicalSchedule h) ℓ₀ a.len a.opMode)
    (hext_ge : 2 ≤ ℓ₀ → a.len - (canonicalSchedule h).nLow ℓ₀ ≤ extLen)
    (hp1s : RebuildStage1Post h w ℓ₀ u₁ a.len extLen a.opMode a.freshValLow hℓ₀ u₀ scheme g S xk
      oldCode (fun x => ⟨(valOf x).val, (valOf x).isLt.trans_eq (canonicalSchedule_valBound h)⟩)
      cnts vals m₀ c1 ⟨(s₁ .core).mem, (s₁ .core).frontier⟩) :
    MaybePass2Pre w a s₁ ∧
    Store.StoreTriple w s₁ (maybePass2 a)
      (79 + 80 * 2 ^ ((canonicalSchedule h).idBits ℓ₀ / 4) + 886 * a.len)
      (StoreFootprint.only {.core}) fun _ s₂ =>
        s₂ .cfg = s₁ .cfg ∧
        (∀ idx, totalSpaceWords h w ≤ idx → idx < (s₁ .core).frontier →
          (s₂ .core).mem idx = (s₁ .core).mem idx) ∧
        Memory.WellFormed w ⟨(s₂ .core).mem, (s₂ .core).frontier⟩ ∧
        Pass2RelocatePost h w 0 ℓ₀ u₁ u₀.val a.len a.freshValLow
          (fun k => (readItemTuple (canonicalItemBuf h w 0) (s₁ .core).mem k.val).f4)
          (fun k => (readItemTuple (canonicalItemBuf h w 0) (s₁ .core).mem k.val).f1)
          ⟨(s₁ .core).mem, (s₁ .core).frontier⟩ ⟨(s₂ .core).mem, (s₂ .core).frontier⟩ := by
  let P := canonicalSchedule h
  obtain ⟨s_p1, hsp, hit1, _, _⟩ := hp1s.p1
  obtain ⟨τ, _, hp1⟩ := hsp.sorted_post
  obtain ⟨vals₁, hrep₁, _, _⟩ := hp1s.pool
  have hlen_nh := hload.len_le_nHigh hxk_inj hxk_img h1
  have hp := canonical_slotCode_parts_lt_shiftBits h h1 hℓ₀
  have hf4 (k : Fin a.len) :
      (readItemTuple (canonicalItemBuf h w 0) (s₁ .core).mem k.val).f4 = oldCode (τ k) :=
    (congrArg ItemTuple.f4 (hit1 k.val k.isLt)).trans (hp1.tags_eq k).1
  have hrdy : Pass2CoreReady h w ⟨ℓ₀, u₁, u₀.val, a.len, a.freshValLow⟩
      (fun k => (readItemTuple (canonicalItemBuf h w 0) (s₁ .core).mem k.val).f4)
      (fun k => (readItemTuple (canonicalItemBuf h w 0) (s₁ .core).mem k.val).f1)
      ⟨(s₁ .core).mem, (s₁ .core).frontier⟩ :=
    ⟨hU, hV, hp1s.wf, hfr.trans_eq hp1s.frontier_eq.symm, hp1s.ready.descRep, h1, hℓ₀, hu₁,
      u₀.isLt, hlen_nh.trans (nHigh_le_workMax P h1 hℓ₀),
      (hlen_nh.trans (Nat.le_add_right _ 2)).trans hp.nHigh_add_two_lt.le, hfresh,
      fun _ => rfl, fun _ => rfl,
      fun i j hij => (hold_inj.comp τ.injective) ((hf4 i).symm.trans (hij.trans (hf4 j))),
      fun i j hij => hp1.code_inj (by
        dsimp only at hij ⊢
        rwa [← hit1 i.val i.isLt, ← hit1 j.val j.isLt]),
      ⟨cnts u₁ + rebuildStage1Add P ℓ₀ a.len a.opMode, extLen, _, vals₁, hrep₁,
        (Function.update_self u₁ _ cnts).ge, hp1s.ext_valid,
        fun k => by
          have ho := (hp1s.old_ok hop (τ k)).1
          rwa [← hf4 k] at ho,
        fun k => by
          rw [hit1 k.val k.isLt]
          exact hp1.active_code hc1_le hext_ge k⟩⟩
  obtain ⟨hpre, hst⟩ := pass2Relocate_storeTriple h hcfg hw hrdy
  obtain ⟨hv, hc, hm, hcf, htl, hpost⟩ := Store.storeTriple_iff.mp hst
  refine ⟨⟨fits_zero w, fun _ => by rwa [hlvl, hru, hsr]⟩, ?_⟩
  dsimp only [maybePass2]
  rw [ite_eq_right hop, hlvl, hru, hsr]
  exact Store.storeTriple_iff.mpr ⟨hv, hc, hm, hcf, htl, hpost.wf, hpost⟩

private theorem rb_s3in_of_p2 {w ℓ₀ u₁ extLen c1 : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    (h1 : 1 ≤ ℓ₀) {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {g : (canonicalSchedule h).SeedAssignment} {S : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {a : RebuildArgs} {xk : Fin a.len → Fin (canonicalSchedule h).paddedUniv}
    {oldCode : Fin a.len → ℕ}
    {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
    {cnts : ℕ → ℕ} {vals rawVals : ℕ → ℕ → ℕ} {m₀ m₁ m₂ : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V < 2 ^ w) (hfr : totalSpaceWords h w ≤ m₀.frontier)
    (hu₁ : u₁ < (canonicalSchedule h).numNodes 1) (hop : a.opMode ≠ 0)
    (hload : SubtreeLoadReady (canonicalSchedule h) g S ℓ₀ hℓ₀ u₀)
    (hroot_inj : ∀ _ : ℓ₀ = 1,
      Set.InjOn (g.idAt 1 le_rfl (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth))
        (g.activeAt S ℓ₀ hℓ₀ u₀))
    (hxk_inj : Function.Injective xk) (hxk_img : Finset.univ.image xk = g.activeAt S ℓ₀ hℓ₀ u₀)
    (hp1s : RebuildStage1Post h w ℓ₀ u₁ a.len extLen a.opMode a.freshValLow hℓ₀ u₀ scheme g S xk
      oldCode (fun x => ⟨(valOf x).val, (valOf x).isLt.trans_eq (canonicalSchedule_valBound h)⟩)
      cnts vals m₀ c1 m₁)
    (hp2 : Pass2RelocatePost h w 0 ℓ₀ u₁ u₀.val a.len a.freshValLow
      (fun k => (readItemTuple (canonicalItemBuf h w 0) m₁.mem k.val).f4)
      (fun k => (readItemTuple (canonicalItemBuf h w 0) m₁.mem k.val).f1) m₁ m₂)
    (hmod_u : ModifiesStore (pass2Footprint Set.univ)
      (coreView h w 0 m₁.mem) (coreView h w 0 m₂.mem))
    (hraw : RootPoolRep (2 ^ (canonicalTreeLayout h w 0).fe.valBits)
      (rootPoolEnv (canonicalTreeLayout h w 0).fe)
      (Function.update cnts u₁ (cnts u₁ + rebuildStage1Add (canonicalSchedule h) ℓ₀ a.len a.opMode))
      rawVals m₂.mem)
    (hraw_low : ∀ s, rawVals u₁ s % 2 ^ valLowBitsOf h =
      readBitsAt (canonicalTreeLayout h w 0).fe.streamBase
        (decodePoolSlotOff (rootPoolEnv (canonicalTreeLayout h w 0).fe) u₁ s m₁.mem)
        (valLowBitsOf h) w m₂.mem) :
    ∃ (s_p1 : Memory.State) (τ : Equiv.Perm (Fin a.len)),
      List.ofFn (xk ∘ τ) = canonLeafSortedList (canonicalSchedule h) g S ℓ₀ hℓ₀ u₀ ∧
      Pass1Post h w 0 scheme g ℓ₀ hℓ₀ u₀ (xk ∘ τ) (oldCode ∘ τ)
        (fun k => (valOf (xk (τ k))).val >>> valLowBitsOf h) m₀ c1 s_p1 ∧
      (∀ i : Fin a.len,
        readBitsAt (canonicalTreeLayout h w 0).mm.streamBase
          (decodeSlotOff (mkCanonicalSlotDecodeCfg h w 0 ℓ₀ u₁ u₀.val) m₁.mem
            (readItemTuple (canonicalItemBuf h w 0) s_p1.mem i.val).f1)
          (valLowBitsOf h) w m₂.mem = (valOf (xk (τ i))).val % 2 ^ valLowBitsOf h) ∧
      RebuildStage3In h w ℓ₀ u₁ a.len a.opMode c1 h1 hℓ₀ u₀ scheme g S xk (xk ∘ τ)
        oldCode (oldCode ∘ τ) valOf
        (Function.update cnts u₁
          (cnts u₁ + rebuildStage1Add (canonicalSchedule h) ℓ₀ a.len a.opMode))
        rawVals m₀ s_p1 m₂ := by
  obtain ⟨s_p1, hsp, hit1, hls1, hw1⟩ := hp1s.p1
  obtain ⟨τ, hofFn, hp1⟩ := hsp.sorted_post
  have hlen_wm := (hload.len_le_nHigh hxk_inj hxk_img h1).trans
    (nHigh_le_workMax (canonicalSchedule h) h1 hℓ₀)
  have hit2 : ∀ i < a.len, readItemTuple (canonicalItemBuf h w 0) m₂.mem i =
      readItemTuple (canonicalItemBuf h w 0) s_p1.mem i := fun i hi =>
    (rebuild_item_of_mod h hp1s.wf hp2.wf hmod_u (Set.notMem_empty ·)
      (hi.trans_le hlen_wm)).trans (hit1 i hi)
  have himg' := ((Finset.image_image (s := Finset.univ) (f := (τ : _ → _)) (g := xk)).symm.trans
    (congrArg (Finset.image xk) (Finset.image_univ_equiv τ))).trans hxk_img
  have hrel : ∀ i : Fin a.len,
      readBitsAt (canonicalTreeLayout h w 0).mm.streamBase
        (decodeSlotOff (mkCanonicalSlotDecodeCfg h w 0 ℓ₀ u₁ u₀.val) m₁.mem
          (readItemTuple (canonicalItemBuf h w 0) s_p1.mem i.val).f1)
        (valLowBitsOf h) w m₂.mem = (valOf (xk (τ i))).val % 2 ^ valLowBitsOf h := fun i => by
    have hr := hp2.relocated i
    simp only [hit1 i.val i.isLt, (hp1.tags_eq i).1] at hr
    exact hr.trans (hp1s.old_ok hop (τ i)).2
  exact ⟨s_p1, τ, hofFn, hp1, hrel,
    ⟨hU, hV, hfr.trans_eq (hp2.frontier_eq.trans hp1s.frontier_eq).symm, hp2.wf, hu₁,
      rebuild_ready_of_mod h hU hp1s.wf hp2.wf hmod_u (Set.notMem_empty _)
        (Set.notMem_empty ·) (Set.notMem_empty ·) (Set.notMem_empty ·) hp1s.ready,
      rebuild_mm_of_mod h hmod_u (Set.notMem_empty ·) hp1s.mm_rep, hraw,
      hload, hroot_inj, hxk_inj.comp τ.injective, himg', hsp, hp1, hit2,
      fun v => (rebuild_leafSub_of_mod h hp1s.wf hp2.wf hmod_u v fun _ _ hF => by
        dsimp only [nodeSpanWith] at hF
        split_ifs at hF <;> exact Set.notMem_empty _ hF).trans (hls1 v),
      fun j h2 hjd v wl hw => pass3Anc_wait_of_mod h2 hjd v hmod_u (Set.notMem_empty _)
        (fun _ _ => Set.notMem_empty _) (hw1 j h2 hjd v wl hw),
      fun h0 => (hop h0).elim,
      rebuild_item_low_of_pass2
        (valOf := fun k => ⟨(valOf (xk (τ k))).val,
          (valOf (xk (τ k))).isLt.trans_eq (canonicalSchedule_valBound h)⟩)
        h1 himg' hp1 hp1s.ready.descRep hit2 hraw_low hrel⟩⟩

end Compose

/-! ## Section 3: Public Contracts and Three `StoreTriple` Specifications -/

section Specs

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- `RootSubtreeRep`-scoped `ℓ₀ = 1` entry context for `subtreeRebuild_lvl1_storeTriple`
(`opMode ∈ {0, 1, 2, 3}`, arbitrary `cnts` on `[0, 2 * P.numNodes 1)`, relaxed load window via
`SubtreeLoadReady`, explicit `root_id_inj`, and pre-push `oldCode` at `cnts u₁.val`). -/
structure RebuildLvl1Ctx (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (g : (canonicalSchedule h).SeedAssignment)
    (S : Finset (Fin (canonicalSchedule h).paddedUniv))
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (a : RebuildArgs) (xk : Fin a.len → Fin (canonicalSchedule h).paddedUniv)
    (oldCode : Fin a.len → ℕ)
    (valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ) (s : AddressSpaceStore CorePort) : Prop where
  /-- Weak universe word-width bound `U ≤ 2 ^ w`. -/
  u_le : U ≤ 2 ^ w
  /-- Strict value-bound word-width bound `V < 2 ^ w` (so `c 0 + 1 = V` fits in a word). -/
  v_lt : V < 2 ^ w
  /-- Read-only `.cfg` port stores the canonical configuration words. -/
  cfg : CfgRep h w (s .cfg)
  /-- The `.core` port has word width `w`. -/
  width_eq : (s .core).width = w
  /-- The `.core` frontier covers `totalSpaceWords h w`. -/
  frontier_le : totalSpaceWords h w ≤ (s .core).frontier
  /-- Entry `.core` memory state is `w`-bit well-formed. -/
  wf : Memory.WellFormed w ⟨(s .core).mem, (s .core).frontier⟩
  /-- Runtime root level is `1`. -/
  lvl_eq : a.lvl0 = 1
  /-- Runtime owning root index equals `u₁.val`. -/
  root_eq : a.rootU1 = u₁.val
  /-- Runtime subtree root index equals `u₁.val`. -/
  subRoot_eq : a.subRoot = u₁.val
  /-- Operation mode lies in `{0, 1, 2, 3}`. -/
  op_le : a.opMode ≤ 3
  /-- Carryless-multiply table, level descriptors, and primary seeds for `g` are ready. -/
  ready : SeedsAndDescReady h w 0 g (s .core).mem
  /-- Leaf minimap lookup tables represent `scheme`. -/
  mm_rep : MinimapTablesRep (canonicalTreeLayout h w 0).mm
    (leafX (canonicalSchedule h)) scheme (s .core).mem
  /-- Binomial-coefficient lookup table is initialized at `chooseTabOffOf`. -/
  choose_rep : ChooseTabRep (canonicalTreeLayout h w 0).mm (canonicalTreeLayout h w 0).mmRep
    (chooseTabOffOf (canonicalSchedule h)) (s .core).mem
  /-- Relaxed subtree load and level-`≥ 2` ID-injectivity bounds hold for `(1, u₁)`. -/
  load : SubtreeLoadReady (canonicalSchedule h) g S 1
    (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁
  /-- Level-1 IDs are injective on the active keys of `(1, u₁)`. -/
  root_id_inj : Set.InjOn
    (g.idAt 1 le_rfl (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth))
    (g.activeAt S 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁)
  /-- Key enumeration `xk` is injective. -/
  xk_inj : Function.Injective xk
  /-- Image of `xk` equals the active set of `(1, u₁)` under `g`. -/
  xk_img : Finset.univ.image xk =
    g.activeAt S 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁
  /-- Keys in `xk` are sorted in nondecreasing order of leaf node index. -/
  xk_mono : Monotone fun k => (g.nodeAt (canonicalSchedule h).depth le_rfl (xk k)).val
  /-- Subtree item buffer holds packed leaf coordinates, `oldCode`, and high value bits. -/
  buf : RebuildLeafBuf h w g xk oldCode (fun x => (valOf x).val) (s .core).mem
  /-- Shared root-pool representation over arbitrary `2 * P.numNodes 1`-bucket counts `cnts`. -/
  pool_rep : SharedRootPoolRep h w cnts vals
    (coreView h w 0 (s .core).mem .rootPoolDir)
    ((rootPoolValSpan h).get (coreView h w 0 (s .core).mem))
  /-- Entry pool count `cnts u₁.val` matches `c1` according to `a.opMode`. -/
  cnt_entry :
    let P := canonicalSchedule h
    let c1 := a.len - P.branchFactor 1 * P.nLow 2
    (a.opMode = 0 → cnts u₁.val = 0) ∧ (a.opMode = 1 → cnts u₁.val + 1 = c1) ∧
    (a.opMode = 2 → cnts u₁.val = c1 + 1) ∧ (a.opMode = 3 → cnts u₁.val = c1)
  /-- At `opMode ∈ {0, 1}`, root `u₁`'s count header matches `cnts` and pool capacity suffices. -/
  push_ok : (a.opMode = 0 ∨ a.opMode = 1) →
    let fe := (canonicalTreeLayout h w 0).fe
    readRootCount fe (s .core).mem u₁.val = cnts u₁.val ∧
    (∑ u ∈ Finset.range (2 * fe.numRoots), cnts u) +
      rebuildStage1Add (canonicalSchedule h) 1 a.len a.opMode ≤ fe.poolCap
  /-- At `opMode = 0`, every item's low `valLowBitsOf h` value bits are zero. -/
  zero_low : a.opMode = 0 → ∀ k : Fin a.len, (valOf (xk k)).val % 2 ^ valLowBitsOf h = 0
  /-- At `opMode ≠ 0`, `freshValLow` fits and `oldCode` is injective, active, and holds low bits. -/
  old_ok : a.opMode ≠ 0 →
    let P := canonicalSchedule h
    let dec := mkCanonicalSlotDecodeCfg h w 0 1 u₁.val u₁.val
    a.freshValLow < 2 ^ valLowBitsOf h ∧ Function.Injective oldCode ∧
    ∀ k : Fin a.len,
      (oldCode k = 0 ∨ CanonicalActiveCode P (P.idBits 1 / 4) 1 (cnts u₁.val) 0 (oldCode k)) ∧
      (if oldCode k = 0 then a.freshValLow
        else readBitsAt (canonicalTreeLayout h w 0).mm.streamBase
          (decodeSlotOff dec (s .core).mem (oldCode k)) (valLowBitsOf h) w (s .core).mem) =
        (valOf (xk k)).val % 2 ^ valLowBitsOf h

/-- Postcondition of `subtreeRebuild_lvl1_storeTriple`. -/
structure RebuildLvl1Post (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (g : (canonicalSchedule h).SeedAssignment)
    (S : Finset (Fin (canonicalSchedule h).paddedUniv))
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) (a : RebuildArgs)
    (valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ) (s s' : AddressSpaceStore CorePort) : Prop where
  /-- Read-only `.cfg` port is unchanged. -/
  cfg_eq : s' .cfg = s .cfg
  /-- The `.core` port retains word width `w`. -/
  width_eq : (s' .core).width = w
  /-- The `.core` port frontier is unchanged. -/
  frontier_eq : (s' .core).frontier = (s .core).frontier
  /-- Exit `.core` memory state is `w`-bit well-formed. -/
  wf : Memory.WellFormed w ⟨(s' .core).mem, (s' .core).frontier⟩
  /-- Every `.core` word in `[totalSpaceWords h w, (s .core).frontier)` is unchanged. -/
  tail_eq : ∀ idx, totalSpaceWords h w ≤ idx → idx < (s .core).frontier →
    (s' .core).mem idx = (s .core).mem idx
  /-- `coreView` modification stays inside `rebuildFp`. -/
  modifies : ModifiesStore (rebuildFp h 1 u₁ u₁.val a.opMode)
    (coreView h w 0 (s .core).mem) (coreView h w 0 (s' .core).mem)
  /-- The new root count `c1` satisfies `c1 + B₁ * nLow 2 = a.len` (no truncation). -/
  c1_add :
    let P := canonicalSchedule h
    (a.len - P.branchFactor 1 * P.nLow 2) + P.branchFactor 1 * P.nLow 2 = a.len
  /-- Root `u₁`'s active count header equals `c1`. -/
  count_eq : readRootCount (canonicalTreeLayout h w 0).fe (s' .core).mem u₁.val =
    a.len - (canonicalSchedule h).branchFactor 1 * (canonicalSchedule h).nLow 2
  /-- Root `u₁`'s insertion-count header is reset to `c1`. -/
  insCount_eq : readRootInsCount (canonicalTreeLayout h w 0).fe (s' .core).mem u₁.val =
    a.len - (canonicalSchedule h).branchFactor 1 * (canonicalSchedule h).nLow 2
  /-- Every sibling root's `readRootCount` header is unchanged. -/
  count_oth : ∀ u < (canonicalTreeLayout h w 0).fe.numRoots, u ≠ u₁.val →
    readRootCount (canonicalTreeLayout h w 0).fe (s' .core).mem u =
      readRootCount (canonicalTreeLayout h w 0).fe (s .core).mem u
  /-- Every sibling root's `readRootInsCount` header is unchanged. -/
  insCount_oth : ∀ u < (canonicalTreeLayout h w 0).fe.numRoots, u ≠ u₁.val →
    readRootInsCount (canonicalTreeLayout h w 0).fe (s' .core).mem u =
      readRootInsCount (canonicalTreeLayout h w 0).fe (s .core).mem u
  /-- Rebuilt shared root pool, sibling rows, `RootSubtreeRep`, and subtree semantics at `u₁`. -/
  state : RebuildLvl1State h w
    (a.len - (canonicalSchedule h).branchFactor 1 * (canonicalSchedule h).nLow 2)
    u₁ scheme g S valOf cnts vals (s' .core).mem
  /-- Amortized `Store.cost` bound against `100 * rootPoolPot`. -/
  pool_amort :
    let P := canonicalSchedule h
    let pe := rootPoolEnv (canonicalTreeLayout h w 0).fe
    let c1 := a.len - P.branchFactor 1 * P.nLow 2
    Store.cost (subtreeRebuild a) s +
        100 * rootPoolPot pe (Function.update cnts u₁.val c1) (s' .core).mem ≤
      100 * rootPoolPot pe cnts (s .core).mem + rebuildLvl1PoolAmortCost P a.len a.opMode
  /-- Guarded amortized `Store.cost` bound against `rootForestPot`. -/
  forest_amort :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w 0).fe
    (∀ u < 2 * fe.numRoots, cnts u = rootCountsOf fe (s .core).mem u) →
    Store.cost (subtreeRebuild a) s + rootForestPot fe (s' .core).mem +
        2500 * readRootInsCount fe (s .core).mem u₁.val ≤
      rootForestPot fe (s .core).mem + rebuildLvl1ForestAmortCost P a.len a.opMode

private theorem rb_lvl1_costs (P : TreeSchedule) (len op : ℕ) (hop : op ≤ 3) :
    let c1 := len - P.branchFactor 1 * P.nLow 2
    let b2 := if op = 0 then 0 else 79 + 80 * 2 ^ (P.idBits 1 / 4) + 886 * len
    let a1 := if 1 = 1 ∧ (op = 0 ∨ op = 1) then 2 + 204 * rebuildStage1Add P 1 len op else 0
    92 + rebuildStage1Cost P 1 len op + b2 +
      (pass3InitSubCost P 1 + (48 + 76 * len) +
        (2362 * c1 + 16 + if op = 2 then 36 * P.rootSlabSize + 8 else 0)) ≤
      rebuildLvl1Cost P len op ∧
    92 + rebuildPass1Cost P 1 len + a1 + b2 + pass3InitSubCost P 1 + (48 + 76 * len) +
      2362 * c1 + (if op = 2 then 216 else 16) ≤ rebuildLvl1PoolAmortCost P len op ∧
    92 + rebuildPass1Cost P 1 len + a1 + b2 + pass3InitSubCost P 1 + (48 + 76 * len) +
      4862 * c1 + (if op = 2 then 216 else 16) ≤ rebuildLvl1ForestAmortCost P len op := by
  let P1 := rebuildPass1Cost P 1 len
  let I := pass3InitSubCost P 1
  let K := P.rootSlabSize
  let Q := 2 ^ (P.idBits 1 / 4)
  let c1 := len - P.branchFactor 1 * P.nLow 2
  have ham (a1 d e : ℕ) (he : 219 + a1 + d = e) :
      92 + P1 + a1 + (79 + 80 * Q + 886 * len) + I + (48 + 76 * len) + 2362 * c1 + d ≤
        (P1 + I) + e + 80 * Q + 962 * len + 2362 * c1 ∧
      92 + P1 + a1 + (79 + 80 * Q + 886 * len) + I + (48 + 76 * len) + 4862 * c1 + d ≤
        ((P1 + I) + e + 80 * Q + 962 * len + 2362 * c1) + 2500 * c1 := by omega
  rcases op with _ | _ | _ | _ | _
  · have hm1 := Nat.add_mul (46 * K) 50 c1
    have hm2 := Nat.add_mul (46 * K) 2412 c1
    change 92 + (P1 + (2 + (46 * K + 50) * c1)) + 0 + (I + (48 + 76 * len) + (2362 * c1 + 16 + 0)) ≤
        (P1 + I) + 158 + 76 * len + (46 * K + 2412) * c1 ∧
      92 + P1 + (2 + 204 * c1) + 0 + I + (48 + 76 * len) + 2362 * c1 + 16 ≤
        (P1 + I) + 158 + 76 * len + 2566 * c1 ∧
      92 + P1 + (2 + 204 * c1) + 0 + I + (48 + 76 * len) + 4862 * c1 + 16 ≤
        ((P1 + I) + 158 + 76 * len + 2566 * c1) + 2500 * c1
    omega
  · refine ⟨?_, ham (2 + 204 * 1) 16 441 rfl⟩
    change 92 + (P1 + (2 + (46 * K + 50) * 1)) + (79 + 80 * Q + 886 * len) +
        (I + (48 + 76 * len) + (2362 * c1 + 16 + 0)) ≤
      (P1 + I) + 287 + 46 * K + 80 * Q + 962 * len + 2362 * c1
    omega
  · refine ⟨?_, ham 0 216 435 rfl⟩
    change 92 + (P1 + 0) + (79 + 80 * Q + 886 * len) +
        (I + (48 + 76 * len) + (2362 * c1 + 16 + (36 * K + 8))) ≤
      (P1 + I) + 243 + 36 * K + 80 * Q + 962 * len + 2362 * c1
    omega
  · refine ⟨?_, ham 0 16 235 rfl⟩
    change 92 + (P1 + 0) + (79 + 80 * Q + 886 * len) +
        (I + (48 + 76 * len) + (2362 * c1 + 16 + 0)) ≤
      (P1 + I) + 235 + 80 * Q + 962 * len + 2362 * c1
    omega
  · omega

private def RbLvl1Mid (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (g : (canonicalSchedule h).SeedAssignment) (S : Finset (Fin (canonicalSchedule h).paddedUniv))
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) (a : RebuildArgs)
    (xk : Fin a.len → Fin (canonicalSchedule h).paddedUniv) (oldCode : Fin a.len → ℕ)
    (valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ) (m₀ : Memory.State) (c1 : ℕ)
    (m₁ m₂ : Memory.State) : Prop :=
  let P := canonicalSchedule h
  let fe := (canonicalTreeLayout h w 0).fe
  let cnts₁ := Function.update cnts u₁.val (cnts u₁.val + rebuildStage1Add P 1 a.len a.opMode)
  ModifiesStore (rebuildFp h 1 u₁ u₁.val a.opMode)
    (coreView h w 0 m₁.mem) (coreView h w 0 m₂.mem) ∧
  (∀ u < fe.numRoots, readRootCount fe m₂.mem u = readRootCount fe m₁.mem u ∧
    readRootInsCount fe m₂.mem u = readRootInsCount fe m₁.mem u) ∧
  rootPoolPot (rootPoolEnv fe) cnts₁ m₂.mem = rootPoolPot (rootPoolEnv fe) cnts₁ m₁.mem ∧
  rootForestPot fe m₂.mem = rootForestPot fe m₁.mem ∧
  ∃ (rawVals : ℕ → ℕ → ℕ) (s_p1 : Memory.State) (τ : Equiv.Perm (Fin a.len)),
    (∀ u < 2 * fe.numRoots, u ≠ u₁.val → ∀ i < cnts₁ u, rawVals u i = vals u i) ∧
    RebuildStage3In h w 1 u₁.val a.len a.opMode c1 le_rfl
      (Nat.one_le_of_lt P.two_le_depth) u₁ scheme g S xk (xk ∘ τ) oldCode (oldCode ∘ τ)
      valOf cnts₁ rawVals m₀ s_p1 m₂

section Lvl1

variable {w : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
  {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
    ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
  {g : (canonicalSchedule h).SeedAssignment} {S : Finset (Fin (canonicalSchedule h).paddedUniv)}
  {u₁ : Fin ((canonicalSchedule h).numNodes 1)} {a : RebuildArgs}
  {xk : Fin a.len → Fin (canonicalSchedule h).paddedUniv} {oldCode : Fin a.len → ℕ}
  {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
  {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {s : AddressSpaceStore CorePort}

private theorem rb_lvl1_s1_ctx
    (ctx : RebuildLvl1Ctx h w scheme g S u₁ a xk oldCode valOf cnts vals s) :
    let P := canonicalSchedule h
    let c1 := a.len - P.branchFactor 1 * P.nLow 2
    RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w 0).fe) cnts vals (s .core).mem ∧
    cnts u₁.val + rebuildStage1Add P 1 a.len a.opMode = c1 + (if a.opMode = 2 then 1 else 0) ∧
    RebuildStage1Ctx h w 1 u₁.val a.len 0 a.opMode a.freshValLow le_rfl
      (Nat.one_le_of_lt P.two_le_depth) u₁ scheme g S xk oldCode
      (fun x => ⟨(valOf x).val, (valOf x).isLt.trans_eq (canonicalSchedule_valBound h)⟩)
      cnts vals ⟨(s .core).mem, (s .core).frontier⟩ := by
  intro P c1
  have hpool0 := (sharedRootPoolRep_core_iff h ctx.u_le ctx.v_lt.le (le_refl _)
    cnts vals (s .core).mem).mpr ctx.pool_rep
  have hcnt1 : cnts u₁.val + rebuildStage1Add P 1 a.len a.opMode =
      c1 + if a.opMode = 2 then 1 else 0 := by
    obtain ⟨e0, e1, e2, e3⟩ := ctx.cnt_entry
    dsimp only [rebuildStage1Add]
    rw [ite_eq_left rfl]
    by_cases h0 : a.opMode = 0
    · rw [ite_eq_left h0, ite_eq_right (by omega), e0 h0, Nat.zero_add, Nat.add_zero]
    · by_cases h1 : a.opMode = 1
      · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right (by omega), e1 h1, Nat.add_zero]
      · by_cases h2 : a.opMode = 2
        · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, Nat.add_zero, e2 h2]
        · have h3 : a.opMode = 3 := by
            have := ctx.op_le
            omega
          rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, Nat.add_zero, Nat.add_zero, e3 h3]
  have hc1_tc : c1 ≤ P.tableCap 1 := by
    have hnh := ctx.load.len_le_nHigh ctx.xk_inj ctx.xk_img le_rfl
    dsimp only [c1, TreeSchedule.tableCap]
    rw [ite_eq_left rfl]
    exact Nat.sub_le_sub_right hnh _
  exact ⟨hpool0, hcnt1,
    ⟨ctx.u_le, ctx.v_lt.le, ctx.frontier_le, ctx.wf, u₁.isLt, ctx.ready, ctx.mm_rep,
      ctx.choose_rep, ctx.load, ctx.xk_inj, ctx.xk_img, ctx.xk_mono, ctx.buf, hpool0,
      ⟨Nat.zero_le _, fun _ h' => absurd h' (Nat.not_lt_zero _),
        fun _ h' => absurd h' (Nat.not_lt_zero _)⟩,
      fun _ h01 =>
        let ⟨hrc, hpc⟩ := ctx.push_ok h01
        ⟨hrc, by
          have hne2 : a.opMode ≠ 2 := h01.elim (fun h' => by omega) (fun h' => by omega)
          rw [hcnt1, ite_eq_right hne2, Nat.add_zero]
          exact hc1_tc, hpc⟩,
      fun hop =>
        let ⟨_, _, ho⟩ := ctx.old_ok hop
        ho⟩⟩

private theorem rb_lvl1_s2_step {r : ℕ} {s₁ : AddressSpaceStore CorePort}
    (ctx : RebuildLvl1Ctx h w scheme g S u₁ a xk oldCode valOf cnts vals s)
    (hle : r ≤ cnts u₁.val + rebuildStage1Add (canonicalSchedule h) 1 a.len a.opMode)
    (hcf : s₁ .cfg = s .cfg) (hw1 : (s₁ .core).width = w)
    (hp1s : RebuildStage1Post h w 1 u₁.val a.len 0 a.opMode a.freshValLow
      (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁ scheme g S xk oldCode
      (fun x => ⟨(valOf x).val, (valOf x).isLt.trans_eq (canonicalSchedule_valBound h)⟩)
      cnts vals ⟨(s .core).mem, (s .core).frontier⟩ r ⟨(s₁ .core).mem, (s₁ .core).frontier⟩) :
    MaybePass2Pre w a s₁ ∧
    Store.StoreTriple w s₁ (maybePass2 a)
      (if a.opMode = 0 then 0 else 79 + 80 * 2 ^ ((canonicalSchedule h).idBits 1 / 4) + 886 * a.len)
      (StoreFootprint.only {.core}) fun _ s₂ =>
        s₂ .cfg = s₁ .cfg ∧
        (∀ idx, totalSpaceWords h w ≤ idx → idx < (s₁ .core).frontier →
          (s₂ .core).mem idx = (s₁ .core).mem idx) ∧
        Memory.WellFormed w ⟨(s₂ .core).mem, (s₂ .core).frontier⟩ ∧
        RbLvl1Mid h w scheme g S u₁ a xk oldCode valOf cnts vals
          ⟨(s .core).mem, (s .core).frontier⟩ r
          ⟨(s₁ .core).mem, (s₁ .core).frontier⟩ ⟨(s₂ .core).mem, (s₂ .core).frontier⟩ := by
  let m₀ : Memory.State := ⟨(s .core).mem, (s .core).frontier⟩
  have h1d : 1 ≤ (canonicalSchedule h).depth := Nat.one_le_of_lt (canonicalSchedule h).two_le_depth
  obtain ⟨s_p1, hsp, hit1, hls1, hwt1⟩ := hp1s.p1
  obtain ⟨τ, _, hp1⟩ := hsp.sorted_post
  obtain ⟨vals₁, hrep₁, hsib₁, _⟩ := hp1s.pool
  by_cases h0 : a.opMode = 0
  · refine ⟨⟨fits_zero w, fun hn => (hn h0).elim⟩, ?_⟩
    dsimp only [maybePass2]
    rw [ite_eq_left h0, ite_eq_left h0]
    have hV_vb : V ≤ 2 ^ (canonicalTreeLayout h w 0).fe.valBits :=
      (canonicalSchedule_valBound h).symm.le.trans (Nat.le_pow_clog Nat.one_lt_two _)
    have hraw := hrep₁.rebound fun u hu i hi => match hrep₁.root_bounds u hu with
      | ⟨_, _, _, hv⟩ => (hv i hi).trans_le hV_vb
    exact Store.StoreTriple.pure ⟨rfl, fun _ _ _ => rfl, hp1s.wf,
      ModifiesStore.refl _ _,
      fun _ _ => ⟨rfl, rfl⟩, rfl, rfl, vals₁, s_p1, τ, fun u _ hnu i _ => hsib₁ u hnu i,
      ⟨ctx.u_le, ctx.v_lt, ctx.frontier_le.trans_eq hp1s.frontier_eq.symm, hp1s.wf, u₁.isLt,
        hp1s.ready, hp1s.mm_rep, hraw, ctx.load, fun _ => ctx.root_id_inj,
        ctx.xk_inj.comp τ.injective,
        ((Finset.image_image (s := Finset.univ) (f := (τ : _ → _)) (g := xk)).symm.trans
          (congrArg (Finset.image xk) (Finset.image_univ_equiv τ))).trans ctx.xk_img,
        hsp, hp1, hit1, hls1, hwt1, fun _ i => ctx.zero_low h0 (τ i), fun _ hn => (hn h0).elim⟩⟩
  · obtain ⟨hfr_l, hold_inj, _⟩ := ctx.old_ok h0
    obtain ⟨hp2, hst2⟩ := rb_pass2_step (m₀ := m₀) le_rfl ctx.u_le ctx.v_lt.le ctx.frontier_le
      (hcf.symm ▸ ctx.cfg) hw1 ctx.lvl_eq ctx.root_eq ctx.subRoot_eq u₁.isLt h0 ctx.load
      ctx.xk_inj ctx.xk_img hfr_l hold_inj (fun _ => hle) (fun h2 => absurd h2 (by decide)) hp1s
    obtain ⟨hv, hc, hm, hcf2, htl2, hwf2, hp2p⟩ := Store.storeTriple_iff.mp hst2
    have hpp2 := rebuild_post_pass2
      (newCode := fun k => (readItemTuple (canonicalItemBuf h w 0) (s₁ .core).mem k.val).f1)
      h ctx.u_le ctx.v_lt.le le_rfl h1d u₁ u₁.isLt h0
      (ctx.frontier_le.trans_eq hp1s.frontier_eq.symm) hp1s.ready.descRep hp1s.ext_valid hrep₁
      (Function.update_self u₁.val _ cnts).ge
      (fun k => by
        rw [hit1 k.val k.isLt]
        exact hp1.active_code (fun _ => hle) (fun h2 => absurd h2 (by decide)) k) hp2p
    obtain ⟨rawVals, hraw, hraw_sib, _, hraw_low⟩ := hpp2.pool
    obtain ⟨s_p1', τ', _, _, _, hinp⟩ := rb_s3in_of_p2 (m₀ := m₀) le_rfl ctx.u_le ctx.v_lt
      ctx.frontier_le u₁.isLt h0 ctx.load (fun _ => ctx.root_id_inj) ctx.xk_inj ctx.xk_img
      hp1s hp2p hpp2.mod_p2 hraw hraw_low
    refine ⟨hp2, ?_⟩
    rw [ite_eq_right h0]
    exact Store.storeTriple_iff.mpr ⟨hv, hc, hm, hcf2, htl2, hwf2, hpp2.mod_reb,
      fun u hu => rebuild_rootHdr_of_mod h ctx.u_le hpp2.mod_p2 hu (fun _ _ => Set.notMem_empty _),
      hpp2.poolPot_eq _, hpp2.forestPot_eq, rawVals, s_p1', τ',
      fun u hu hnu i hi => (hraw_sib u hu hnu i hi).trans (hsib₁ u hnu i), hinp⟩

private theorem rb_lvl1_post {m₁ m₂ : Memory.State} {s' : AddressSpaceStore CorePort}
    {rawVals : ℕ → ℕ → ℕ} (hop : a.opMode ≤ 3)
    (hcf : s' .cfg = s .cfg) (hw' : (s' .core).width = w)
    (hfr' : (s' .core).frontier = (s .core).frontier)
    (htl : ∀ idx, totalSpaceWords h w ≤ idx → idx < (s .core).frontier →
      (s' .core).mem idx = (s .core).mem idx)
    (hc_add : (a.len - (canonicalSchedule h).branchFactor 1 * (canonicalSchedule h).nLow 2) +
      (canonicalSchedule h).branchFactor 1 * (canonicalSchedule h).nLow 2 = a.len)
    (hp1s : RebuildStage1Post h w 1 u₁.val a.len 0 a.opMode a.freshValLow
      (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁ scheme g S xk oldCode
      (fun x => ⟨(valOf x).val, (valOf x).isLt.trans_eq (canonicalSchedule_valBound h)⟩)
      cnts vals ⟨(s .core).mem, (s .core).frontier⟩
      (a.len - (canonicalSchedule h).branchFactor 1 * (canonicalSchedule h).nLow 2) m₁)
    (hmid : RbLvl1Mid h w scheme g S u₁ a xk oldCode valOf cnts vals
      ⟨(s .core).mem, (s .core).frontier⟩
      (a.len - (canonicalSchedule h).branchFactor 1 * (canonicalSchedule h).nLow 2) m₁ m₂)
    (hrsib : ∀ u < 2 * (canonicalTreeLayout h w 0).fe.numRoots, u ≠ u₁.val →
      ∀ i < Function.update cnts u₁.val
        (cnts u₁.val + rebuildStage1Add (canonicalSchedule h) 1 a.len a.opMode) u,
        rawVals u i = vals u i)
    (hs3 : RebuildStage3Lvl1Post h w a.len a.extLen a.opMode
      (a.len - (canonicalSchedule h).branchFactor 1 * (canonicalSchedule h).nLow 2) u₁ scheme g S
      valOf (Function.update cnts u₁.val
        (cnts u₁.val + rebuildStage1Add (canonicalSchedule h) 1 a.len a.opMode))
      rawVals m₂ ⟨(s' .core).mem, (s' .core).frontier⟩)
    (hsc :
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      Store.cost (subtreeRebuild a) s ≤
        92 + memoryCost (rebuildStage1Prog
          ⟨Pass1AssignInput.ofLayout tl (chooseTabOffOf P) 1 u₁.val a.len,
            tl.fe, u₁.val, a.opMode⟩) ⟨(s .core).mem, (s .core).frontier⟩ +
          (if a.opMode = 0 then 0 else 79 + 80 * 2 ^ (P.idBits 1 / 4) + 886 * a.len) +
          memoryCost (rebuildStage3Prog (RebuildStage3Args.ofLayout tl
            1 u₁.val u₁.val a.len a.extLen a.opMode
            (a.len - P.branchFactor 1 * P.nLow 2))) m₂) :
    RebuildLvl1Post h w scheme g S u₁ a valOf cnts vals s s' := by
  obtain ⟨_, hpa_c, hfa_c⟩ := rb_lvl1_costs (canonicalSchedule h) a.len a.opMode hop
  obtain ⟨hm2, hhdr2, hpp2, hfp2, _⟩ := hmid
  obtain ⟨vals', st_u, sl', hpool', hsib', hrest⟩ := hs3.state
  rw [Function.update_idem] at hpool'
  refine ⟨hcf, hw', hfr', hs3.wf, htl, (hp1s.mod_reb.trans hm2).trans hs3.mod_reb, hc_add,
    hs3.count_eq, hs3.insCount_eq,
    fun u hu hnu => (hs3.count_oth u hu hnu).trans
      ((hhdr2 u hu).1.trans (hp1s.count_oth u hu hnu)),
    fun u hu hnu => (hs3.insCount_oth u hu hnu).trans
      ((hhdr2 u hu).2.trans (hp1s.insCount_eq u hu)),
    ⟨vals', st_u, sl', hpool', fun u hu hnu i hi =>
      (hsib' u hu hnu i (lt_of_lt_of_eq hi (Function.update_of_ne hnu _ _).symm)).trans
        (hrsib u hu hnu i (lt_of_lt_of_eq hi (Function.update_of_ne hnu _ _).symm)), hrest⟩,
    ?_, fun hcm => ?_⟩
  · have ha1 := hp1s.pool_amort
    have ha3 := hs3.pool_amort
    dsimp only at ha1 ha3 hsc ⊢
    rw [Function.update_idem] at ha3
    omega
  · have ha1 := hp1s.forest_amort hcm
    have ha3 := hs3.forest_amort fun u hu => (hp1s.counts_match hcm u hu).trans
      (rootCountsOf_apply_congr fun hlt => (hhdr2 u hlt).1).symm
    have hins := (hhdr2 u₁.val u₁.isLt).2.trans (hp1s.insCount_eq u₁.val u₁.isLt)
    dsimp only at ha1 ha3 hsc hins ⊢
    omega

/-- `RootSubtreeRep`-scoped `ℓ₀ = 1` `Store.StoreTriple` for `subtreeRebuild`
(`opMode ∈ {0, 1, 2, 3}`, arbitrary `cnts` on `[0, 2 * P.numNodes 1)`, relaxed load window). -/
theorem subtreeRebuild_lvl1_storeTriple
    (ctx : RebuildLvl1Ctx h w scheme g S u₁ a xk oldCode valOf cnts vals s) :
    RebuildStorePre w a s ∧
    Store.StoreTriple w s (subtreeRebuild a)
      (rebuildLvl1Cost (canonicalSchedule h) a.len a.opMode)
      (StoreFootprint.only {.core})
      (fun _ s' => RebuildLvl1Post h w scheme g S u₁ a valOf cnts vals s s') := by
  let P := canonicalSchedule h
  let c1 := a.len - P.branchFactor 1 * P.nLow 2
  let k := rebuildStage1Add P 1 a.len a.opMode
  let cnts₁ := Function.update cnts u₁.val (cnts u₁.val + k)
  let m₀ : Memory.State := ⟨(s .core).mem, (s .core).frontier⟩
  let valV : Fin P.paddedUniv → Fin V :=
    fun x => ⟨(valOf x).val, (valOf x).isLt.trans_eq (canonicalSchedule_valBound h)⟩
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  obtain ⟨hpool0, hcnt1, hs1ctx⟩ := rb_lvl1_s1_ctx ctx
  obtain ⟨hpre1, hft1⟩ := rebuildStage1_spec hs1ctx
  have hres_eq : ∀ r m₁, RebuildStage1Post h w 1 u₁.val a.len 0 a.opMode a.freshValLow h1d u₁
      scheme g S xk oldCode valV cnts vals m₀ r m₁ →
      r = c1 ∧ r + P.branchFactor 1 * P.nLow 2 = a.len := fun _ _ hp =>
    let ⟨_, hsp, _⟩ := hp.p1
    let ⟨_, _, hp1⟩ := hsp.sorted_post
    ⟨Nat.eq_sub_of_add_eq (hp1.rootCnt_card rfl), hp1.rootCnt_card rfl⟩
  obtain ⟨hwc, _, _⟩ := rb_lvl1_costs P a.len a.opMode ctx.op_le
  obtain ⟨hpre, hst⟩ := rb_store_compose
    (Q1 := RebuildStage1Post h w 1 u₁.val a.len 0 a.opMode a.freshValLow h1d u₁
      scheme g S xk oldCode valV cnts vals m₀)
    (Q2 := RbLvl1Mid h w scheme g S u₁ a xk oldCode valOf cnts vals m₀)
    (Q3 := fun r _ m₂ t => ∃ rawVals,
      (∀ u < 2 * (canonicalTreeLayout h w 0).fe.numRoots, u ≠ u₁.val →
        ∀ i < cnts₁ u, rawVals u i = vals u i) ∧
      RebuildStage3Lvl1Post h w a.len a.extLen a.opMode r u₁ scheme g S valOf cnts₁ rawVals m₂ t)
    h ctx.u_le ctx.v_lt ctx.cfg ctx.width_eq ctx.wf
    (by
      dsimp only
      rw [ctx.lvl_eq, ctx.root_eq, ctx.subRoot_eq]
      exact ⟨hpre1, hft1⟩)
    (fun _ _ hp => hp.frontier_eq)
    (fun r _ hcf hw1 _ hp1s => rb_lvl1_s2_step ctx
      (((hres_eq r _ hp1s).1.le.trans (Nat.le_add_right _ _)).trans_eq hcnt1.symm) hcf hw1 hp1s)
    (fun r _ _ hp1s hmid => by
      have hre := (hres_eq r _ hp1s).1
      subst r
      obtain ⟨_, _, _, _, rawVals, _, _, hrsib, hinp⟩ := hmid
      obtain ⟨hp3, hft3⟩ := rebuildStage3_lvl1_spec (extLen := a.extLen) hinp
        ((Function.update_self u₁.val _ cnts).trans hcnt1) fun u hu hnu i hi =>
          match hpool0.root_bounds u hu with
          | ⟨_, _, _, hv⟩ => lt_of_eq_of_lt (hrsib u hu hnu i hi)
              (hv i (lt_of_lt_of_eq hi (Function.update_of_ne hnu _ _)))
      dsimp only
      rw [ctx.lvl_eq, ctx.root_eq, ctx.subRoot_eq]
      exact ⟨hp3, hft3.mono le_rfl fun _ _ hp => ⟨rawVals, hrsib, hp⟩,
        fun _ ⟨_, _, hp⟩ => hp.frontier_eq⟩) hwc
  obtain ⟨hv, hc, hm, hcf, hw', hfr', htl, r, m₁, _, hp1s, hmid, ⟨_, hrsib, hs3⟩, hsc⟩ :=
    Store.storeTriple_iff.mp hst
  obtain ⟨hre, hc_add⟩ := hres_eq r m₁ hp1s
  subst r
  rw [ctx.lvl_eq, ctx.root_eq, ctx.subRoot_eq] at hsc
  exact ⟨hpre, Store.storeTriple_iff.mpr ⟨hv, hc, hm,
    rb_lvl1_post ctx.op_le hcf hw' hfr' htl hc_add hp1s hmid hrsib hs3 hsc⟩⟩

end Lvl1

/-- Full-tree `ℓ₀ = 1` entry context for `subtreeRebuild_lvl1_full_storeTriple`
(`opMode ∈ {1, 2, 3}`, no `Memory.WellFormed` on `m_pre`). -/
structure RebuildLvl1FullCtx (h : ValidRegime U V n R p_min q_min p_max q_max) (w padCard : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st : (canonicalSchedule h).TreeState) (g_new : (canonicalSchedule h).SeedAssignment)
    (d d' : (canonicalSchedule h).PaddedDict)
    (storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) (key : Fin (canonicalSchedule h).paddedUniv)
    (a : RebuildArgs) (xk : Fin a.len → Fin (canonicalSchedule h).paddedUniv)
    (oldCode : Fin a.len → ℕ) (m_pre : ℕ → ℕ) (s : AddressSpaceStore CorePort) : Prop where
  /-- Weak universe word-width bound `U ≤ 2 ^ w`. -/
  u_le : U ≤ 2 ^ w
  /-- Strict value-bound word-width bound `V < 2 ^ w` (so `c 0 + 1 = V` fits in a word). -/
  v_lt : V < 2 ^ w
  /-- Read-only `.cfg` port stores the canonical configuration words. -/
  cfg : CfgRep h w (s .cfg)
  /-- The `.core` port has word width `w`. -/
  width_eq : (s .core).width = w
  /-- The `.core` frontier covers `totalSpaceWords h w`. -/
  frontier_le : totalSpaceWords h w ≤ (s .core).frontier
  /-- Entry `.core` memory state is `w`-bit well-formed. -/
  wf : Memory.WellFormed w ⟨(s .core).mem, (s .core).frontier⟩
  /-- Runtime root level is `1`. -/
  lvl_eq : a.lvl0 = 1
  /-- Runtime owning root index equals `u₁.val`. -/
  root_eq : a.rootU1 = u₁.val
  /-- Runtime subtree root index equals `u₁.val`. -/
  subRoot_eq : a.subRoot = u₁.val
  /-- Flat-memory tree representation of `st` in `m_pre` at `base = 0`. -/
  tree_rep : TreeMemRep h w 0 scheme st padCard m_pre
  /-- Padded well-formedness of `st` for `(d, storeLvl)`. -/
  wf_padded : st.WellFormedPadded scheme d storeLvl
  /-- Single-key update mode relating `d`, `d'`, `key`, and `a.opMode ∈ {1, 2, 3}`. -/
  mode : RebuildFullMode (canonicalSchedule h) d d' key a.opMode
  /-- The updated `key` routes to `u₁` at level `1` under `st.seeds`. -/
  key_node : st.seeds.nodeAt 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) key = u₁
  /-- The newly sampled seed assignment `g_new` is good on `P.paddedDom d'`. -/
  good_new : g_new.AllGoodSeeds ((canonicalSchedule h).paddedDom d')
  /-- Pre-pass and sampling modify `coreView` from `m_pre` only inside `preRebuildFp`. -/
  pre_mod : ModifiesStore (preRebuildFp h 1 u₁ u₁.val)
    (coreView h w 0 m_pre) (coreView h w 0 (s .core).mem)
  /-- Carryless-multiply table, level descriptors, and primary seeds for `g_new` are ready. -/
  ready : SeedsAndDescReady h w 0 g_new (s .core).mem
  /-- Key enumeration `xk` is injective. -/
  xk_inj : Function.Injective xk
  /-- Image of `xk` equals the active set of `(1, u₁)` in `P.paddedDom d'` under `g_new`. -/
  xk_img : Finset.univ.image xk =
    g_new.activeAt ((canonicalSchedule h).paddedDom d') 1
      (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁
  /-- Keys in `xk` are sorted in nondecreasing order of leaf node index. -/
  xk_mono : Monotone fun k => (g_new.nodeAt (canonicalSchedule h).depth le_rfl (xk k)).val
  /-- Subtree item buffer holds packed leaf coordinates, `oldCode`, and high value bits of `d'`. -/
  buf : RebuildLeafBuf h w g_new xk oldCode
    (fun x => ((d' x).getD ⟨0, (canonicalSchedule h).val_pos⟩).val) (s .core).mem
  /-- Fresh-insert low-value payload fits in `valLowBitsOf h` bits. -/
  fresh_lt : a.freshValLow < 2 ^ valLowBitsOf h
  /-- Source slot codes `oldCode` are injective. -/
  old_inj : Function.Injective oldCode
  /-- Each `oldCode k` is `0` or pre-push active and encodes the low value bits of `d' (xk k)`. -/
  old_ok : ∀ k : Fin a.len,
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w 0).fe
    let dec := mkCanonicalSlotDecodeCfg h w 0 1 u₁.val u₁.val
    (oldCode k = 0 ∨ CanonicalActiveCode P (P.idBits 1 / 4) 1
      (readRootCount fe m_pre u₁.val) 0 (oldCode k)) ∧
    (if oldCode k = 0 then a.freshValLow
      else readBitsAt fe.streamBase
        (decodeSlotOff dec (s .core).mem (oldCode k)) (valLowBitsOf h) w (s .core).mem) =
      ((d' (xk k)).getD ⟨0, P.val_pos⟩).val % 2 ^ valLowBitsOf h

/-- Full-tree `2 ≤ ℓ₀ ≤ depth` entry context for `subtreeRebuild_ge2_storeTriple`
(`opMode ∈ {1, 2, 3}`, no `Memory.WellFormed` on `m_pre`). -/
structure RebuildGe2Ctx (h : ValidRegime U V n R p_min q_min p_max q_max) (w padCard ℓ₀ : ℕ)
    (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st st_pre : (canonicalSchedule h).TreeState) (g_new : (canonicalSchedule h).SeedAssignment)
    (d d' : (canonicalSchedule h).PaddedDict)
    (storeLvl sl_pre : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) (key : Fin (canonicalSchedule h).paddedUniv)
    (vals_pre : ℕ → ℕ → ℕ) (ys : List (Fin (canonicalSchedule h).paddedUniv))
    (a : RebuildArgs) (xk : Fin a.len → Fin (canonicalSchedule h).paddedUniv)
    (oldCode : Fin a.len → ℕ) (m_pre : ℕ → ℕ) (s : AddressSpaceStore CorePort) : Prop where
  /-- Weak universe word-width bound `U ≤ 2 ^ w`. -/
  u_le : U ≤ 2 ^ w
  /-- Strict value-bound word-width bound `V < 2 ^ w` (so `c 0 + 1 = V` fits in a word). -/
  v_lt : V < 2 ^ w
  /-- Read-only `.cfg` port stores the canonical configuration words. -/
  cfg : CfgRep h w (s .cfg)
  /-- The `.core` port has word width `w`. -/
  width_eq : (s .core).width = w
  /-- The `.core` frontier covers `totalSpaceWords h w`. -/
  frontier_le : totalSpaceWords h w ≤ (s .core).frontier
  /-- Entry `.core` memory state is `w`-bit well-formed. -/
  wf : Memory.WellFormed w ⟨(s .core).mem, (s .core).frontier⟩
  /-- Runtime root level equals `ℓ₀`. -/
  lvl_eq : a.lvl0 = ℓ₀
  /-- Runtime owning root index equals `(P.ancestorAt h1₀ u₀).val`. -/
  root_eq : a.rootU1 = ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val
  /-- Runtime subtree root index equals `u₀.val`. -/
  subRoot_eq : a.subRoot = u₀.val
  /-- Bundled `m_pre`, delete-prefix, waiting-list, and drained external-table invariants. -/
  pre : RebuildGe2PreBundle h w padCard ℓ₀ a.extLen a.opMode h2₀ hℓ₀ scheme st st_pre g_new d d'
    storeLvl sl_pre u₀ key vals_pre ys m_pre (s .core).mem
  /-- Every strict-ancestor waiting list (`2 ≤ m < ℓ₀`) satisfies `AncWaitAt` in
  `(s .core).mem`. -/
  anc_ok :
    let P := canonicalSchedule h
    let S_pre := rebuildPreDom P d key a.opMode
    ∀ (m : ℕ) (h2m : 2 ≤ m) (hm_lt : m < ℓ₀),
      AncWaitAt h w 0 ℓ₀ hℓ₀ st_pre.seeds S_pre sl_pre u₀ m h2m hm_lt
        ((st_pre.seeds.activeAt S_pre ℓ₀ hℓ₀ u₀).filter fun k => sl_pre k < ℓ₀)
        m_pre (s .core).mem
  /-- Live root-pool representation at `prePassCounts` with logical values `vals_pre`. -/
  pool_rep : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w 0).fe)
    (prePassCounts (canonicalTreeLayout h w 0).fe a.opMode
      ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val m_pre)
    vals_pre (s .core).mem
  /-- Carryless-multiply table, level descriptors, and primary seeds for `g_new` are ready. -/
  ready : SeedsAndDescReady h w 0 g_new (s .core).mem
  /-- Key enumeration `xk` is injective. -/
  xk_inj : Function.Injective xk
  /-- Image of `xk` equals the active set of `(ℓ₀, u₀)` in `P.paddedDom d'` under `g_new`. -/
  xk_img : Finset.univ.image xk =
    g_new.activeAt ((canonicalSchedule h).paddedDom d') ℓ₀ hℓ₀ u₀
  /-- Keys in `xk` are sorted in nondecreasing order of leaf node index. -/
  xk_mono : Monotone fun k => (g_new.nodeAt (canonicalSchedule h).depth le_rfl (xk k)).val
  /-- Subtree item buffer holds packed leaf coordinates, `oldCode`, and high value bits of `d'`. -/
  buf : RebuildLeafBuf h w g_new xk oldCode
    (fun x => ((d' x).getD ⟨0, (canonicalSchedule h).val_pos⟩).val) (s .core).mem
  /-- Fresh-insert low-value payload fits in `valLowBitsOf h` bits. -/
  fresh_lt : a.freshValLow < 2 ^ valLowBitsOf h
  /-- Source slot codes `oldCode` are injective. -/
  old_inj : Function.Injective oldCode
  /-- Each `oldCode k` is `0` or active at `prePassCounts` and holds low bits of `d' (xk k)`. -/
  old_ok : ∀ k : Fin a.len,
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w 0).fe
    let u₁ := (P.ancestorAt (Nat.one_le_of_lt h2₀) u₀).val
    let dec := mkCanonicalSlotDecodeCfg h w 0 ℓ₀ u₁ u₀.val
    (oldCode k = 0 ∨ CanonicalActiveCode P (P.idBits ℓ₀ / 4) ℓ₀
      (prePassCounts fe a.opMode u₁ m_pre u₁) a.extLen (oldCode k)) ∧
    (if oldCode k = 0 then a.freshValLow
      else readBitsAt fe.streamBase
        (decodeSlotOff dec (s .core).mem (oldCode k)) (valLowBitsOf h) w (s .core).mem) =
      ((d' (xk k)).getD ⟨0, P.val_pos⟩).val % 2 ^ valLowBitsOf h

/-- Full-tree postcondition shared by `subtreeRebuild_lvl1_full_storeTriple` and
`subtreeRebuild_ge2_storeTriple`. -/
structure RebuildFullPost (h : ValidRegime U V n R p_min q_min p_max q_max) (w padCard ℓ₀ : ℕ)
    (h1₀ : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st : (canonicalSchedule h).TreeState) (g_new : (canonicalSchedule h).SeedAssignment)
    (d d' : (canonicalSchedule h).PaddedDict)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) (key : Fin (canonicalSchedule h).paddedUniv)
    (a : RebuildArgs) (s s' : AddressSpaceStore CorePort) : Prop where
  /-- Read-only `.cfg` port is unchanged. -/
  cfg_eq : s' .cfg = s .cfg
  /-- The `.core` port retains word width `w`. -/
  width_eq : (s' .core).width = w
  /-- The `.core` port frontier is unchanged. -/
  frontier_eq : (s' .core).frontier = (s .core).frontier
  /-- Exit `.core` memory state is `w`-bit well-formed. -/
  wf : Memory.WellFormed w ⟨(s' .core).mem, (s' .core).frontier⟩
  /-- Every `.core` word in `[totalSpaceWords h w, (s .core).frontier)` is unchanged. -/
  tail_eq : ∀ idx, totalSpaceWords h w ≤ idx → idx < (s .core).frontier →
    (s' .core).mem idx = (s .core).mem idx
  /-- `coreView` modification stays inside `rebuildFp`. -/
  modifies : ModifiesStore
    (rebuildFp h ℓ₀ u₀ ((canonicalSchedule h).ancestorAt h1₀ u₀).val a.opMode)
    (coreView h w 0 (s .core).mem) (coreView h w 0 (s' .core).mem)
  /-- Full-tree `TreeStoreRep`, `WellFormedPadded`, and `stepWaitSubtreeRehash` splice outcome. -/
  splice : RebuildSpliceOut h w padCard ℓ₀ a.opMode h1₀ hℓ₀ scheme st g_new d d' key (s' .core).mem
  /-- Amortized `Store.cost` bound against `rootForestPot` (or `prePassForestPot` at `2 ≤ ℓ₀`). -/
  forest_amort :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w 0).fe
    let u₁ := (P.ancestorAt h1₀ u₀).val
    if ℓ₀ = 1 then
      Store.cost (subtreeRebuild a) s + rootForestPot fe (s' .core).mem +
          2500 * readRootInsCount fe (s .core).mem u₁ ≤
        rootForestPot fe (s .core).mem + rebuildLvl1ForestAmortCost P a.len a.opMode
    else
      Store.cost (subtreeRebuild a) s + rootForestPot fe (s' .core).mem ≤
        prePassForestPot fe (prePassCounts fe a.opMode u₁ (s .core).mem) (s .core).mem +
          rebuildGe2ForestAmortCost P ℓ₀ a.len a.extLen

/-- Full-tree `ℓ₀ = 1` `Store.StoreTriple` for `subtreeRebuild` (`opMode ∈ {1, 2, 3}`). -/
theorem subtreeRebuild_lvl1_full_storeTriple {w padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {g_new : (canonicalSchedule h).SeedAssignment}
    {d d' : (canonicalSchedule h).PaddedDict} {storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)} {key : Fin (canonicalSchedule h).paddedUniv}
    {a : RebuildArgs} {xk : Fin a.len → Fin (canonicalSchedule h).paddedUniv}
    {oldCode : Fin a.len → ℕ} {m_pre : ℕ → ℕ} {s : AddressSpaceStore CorePort}
    (ctx : RebuildLvl1FullCtx h w padCard scheme st g_new d d' storeLvl u₁ key a xk oldCode
      m_pre s) :
    let h1d := Nat.one_le_of_lt (canonicalSchedule h).two_le_depth
    RebuildStorePre w a s ∧
    Store.StoreTriple w s (subtreeRebuild a)
      (rebuildLvl1Cost (canonicalSchedule h) a.len a.opMode)
      (StoreFootprint.only {.core})
      (fun _ s' =>
        RebuildFullPost h w padCard 1 le_rfl h1d scheme st g_new d d' u₁ key a s s') := by
  intro h1d
  let P := canonicalSchedule h
  let fe := (canonicalTreeLayout h w 0).fe
  obtain ⟨htab, _⟩ := rebuild_preFp_empty_tabs_rootMeta h u₁ u₁.val
  have hsd := rebuild_seeds_off_of_pre ctx.u_le u₁ (fun _ => rfl) ctx.tree_rep ctx.ready
    ctx.pre_mod (Set.notMem_empty _) Set.Subset.rfl
  have hlen : a.len = (g_new.activeAt (P.paddedDom d') 1 h1d u₁).card := by
    rw [← ctx.xk_img, Finset.card_image_of_injective _ ctx.xk_inj, Finset.card_fin]
  obtain ⟨hne0, hle3, hcm, ⟨vals, hpool0, hvag⟩, hcnt_e, hpush⟩ :=
    rebuild_lvl1_pre_facts ctx.u_le ctx.tree_rep ctx.wf_padded ctx.mode ctx.key_node
      ctx.good_new hsd ctx.pre_mod hlen
  have hcu : rootCountsOf fe m_pre u₁.val = readRootCount fe m_pre u₁.val := ite_eq_left u₁.isLt
  have hctx1 : RebuildLvl1Ctx h w scheme g_new (P.paddedDom d') u₁ a xk oldCode
      (fun x => (d' x).getD ⟨0, P.val_pos⟩) (rootCountsOf fe m_pre) vals s :=
    ⟨ctx.u_le, ctx.v_lt, ctx.cfg, ctx.width_eq, ctx.frontier_le, ctx.wf, ctx.lvl_eq, ctx.root_eq,
      ctx.subRoot_eq, hle3, ctx.ready,
      rebuild_mm_of_mod h ctx.pre_mod htab ctx.tree_rep.mmTabRep,
      rebuild_choose_of_mod h ctx.u_le ctx.pre_mod htab ctx.tree_rep.chooseRep,
      SubtreeLoadReady.of_allGoodSeeds h1d u₁ ctx.good_new,
      g_new.injOn_idAt_activeAt ctx.good_new le_rfl h1d u₁,
      ctx.xk_inj, ctx.xk_img, ctx.xk_mono, ctx.buf, hpool0, hcnt_e, hpush,
      fun h0 => (hne0 h0).elim,
      fun _ => ⟨ctx.fresh_lt, ctx.old_inj, fun k => by
        rw [hcu]
        exact ctx.old_ok k⟩⟩
  obtain ⟨hpre, hst⟩ := subtreeRebuild_lvl1_storeTriple hctx1
  obtain ⟨hv, hc, hm, hp⟩ := Store.storeTriple_iff.mp hst
  obtain ⟨vals', st_u, sl_u, hpool', hsib', hstu_sd, hru', hbd, hsem, hfull, hwait⟩ := hp.state
  have hcl' := rebuild_clmul_of_mod h ctx.u_le hp.modifies (Set.notMem_empty _)
    (fun i hi => by
      rw [rebuildFp_port_empty h u₁ (Or.inl rfl)] at hi
      exact hi) ctx.ready.clmulRep
  obtain ⟨_, _, hd_eq, _⟩ := rebuild_mode_dom ctx.mode
  have hsp := rebuild_lvl1_full_splice ctx.u_le ctx.tree_rep ctx.wf_padded hd_eq
    ctx.key_node ctx.good_new hsd ctx.pre_mod hp.modifies hcl' hpool'
    (fun u hu hnu i hi => (hsib' u (lt_rootPoolEnv_numRoots (fe := fe) hu) hnu i
      (lt_of_lt_of_eq hi (ite_eq_left (show u < fe.numRoots from hu)).symm)).trans
      (hvag u hu i hi))
    hstu_sd hru' hbd hsem hfull hwait
  refine ⟨hpre, Store.storeTriple_iff.mpr ⟨hv, hc, hm,
    ⟨hp.cfg_eq, hp.width_eq, hp.frontier_eq, hp.wf, hp.tail_eq, ?_, hsp, ?_⟩⟩⟩
  · rw [P.ancestorAt_refl]
    exact hp.modifies
  · dsimp only
    rw [ite_eq_left rfl, P.ancestorAt_refl]
    exact hp.forest_amort hcm

private theorem rb_ge2_costs (P : TreeSchedule) {ℓ₀ : ℕ} (hne1 : ℓ₀ ≠ 1) (len extLen op : ℕ) :
    let b2 := 79 + 80 * 2 ^ (P.idBits ℓ₀ / 4) + 886 * len
    92 + rebuildStage1Cost P ℓ₀ len op + b2 +
      (pass3InitSubCost P ℓ₀ + (48 + 76 * len) + pass3AncCost P ℓ₀ len extLen) ≤
      rebuildGe2Cost P ℓ₀ len extLen ∧
    92 + rebuildStage1Cost P ℓ₀ len op + b2 +
      pass3InitSubCost P ℓ₀ + (48 + 76 * len) + pass3AncAmortCost P ℓ₀ len extLen ≤
      rebuildGe2ForestAmortCost P ℓ₀ len extLen := by
  dsimp only [rebuildStage1Cost, rebuildGe2Cost, rebuildGe2ForestAmortCost, rebuildBaseCost,
    pass3AncCost, pass3AncAmortCost]
  rw [ite_eq_right (show ¬ (ℓ₀ = 1 ∧ (op = 0 ∨ op = 1)) from fun hc => hne1 hc.1)]
  omega

private def RbGe2Q3 (h : ValidRegime U V n R p_min q_min p_max q_max) (w padCard ℓ₀ : ℕ)
    (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st : (canonicalSchedule h).TreeState) (g_new : (canonicalSchedule h).SeedAssignment)
    (d d' : (canonicalSchedule h).PaddedDict)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) (key : Fin (canonicalSchedule h).paddedUniv)
    (a : RebuildArgs) (m₀ : Memory.State) (r : ℕ) (m₂ t : Memory.State) : Prop :=
  let P := canonicalSchedule h
  let fe := (canonicalTreeLayout h w 0).fe
  let h1₀ := Nat.one_le_of_lt h2₀
  let u₁ := P.ancestorAt h1₀ u₀
  t.frontier = m₂.frontier ∧ Memory.WellFormed w t ∧
  ModifiesStore (rebuildFp h ℓ₀ u₀ u₁.val a.opMode)
    (coreView h w 0 m₀.mem) (coreView h w 0 t.mem) ∧
  RebuildSpliceOut h w padCard ℓ₀ a.opMode h1₀ hℓ₀ scheme st g_new d d' key t.mem ∧
  memoryCost (rebuildStage3Prog (RebuildStage3Args.ofLayout (canonicalTreeLayout h w 0)
    ℓ₀ u₁.val u₀.val a.len a.extLen a.opMode r)) m₂ + rootForestPot fe t.mem ≤
    prePassForestPot fe (prePassCounts fe a.opMode u₁.val m₀.mem) m₀.mem +
      pass3InitSubCost P ℓ₀ + (48 + 76 * a.len) + pass3AncAmortCost P ℓ₀ a.len a.extLen

section Ge2

variable {w padCard ℓ₀ : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
  {h2₀ : 2 ≤ ℓ₀} {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
  {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
    ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
  {st st_pre : (canonicalSchedule h).TreeState} {g_new : (canonicalSchedule h).SeedAssignment}
  {d d' : (canonicalSchedule h).PaddedDict}
  {storeLvl sl_pre : Fin (canonicalSchedule h).paddedUniv → ℕ}
  {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {key : Fin (canonicalSchedule h).paddedUniv}
  {vals_pre : ℕ → ℕ → ℕ} {ys : List (Fin (canonicalSchedule h).paddedUniv)}
  {a : RebuildArgs} {xk : Fin a.len → Fin (canonicalSchedule h).paddedUniv}
  {oldCode : Fin a.len → ℕ} {m_pre : ℕ → ℕ} {s : AddressSpaceStore CorePort}

private theorem rb_ge2_s3_post {r : ℕ} {vals₁ rawVals : ℕ → ℕ → ℕ}
    {s_p1 m₁ m₂ t : Memory.State} {τ : Equiv.Perm (Fin a.len)}
    (ctx : RebuildGe2Ctx h w padCard ℓ₀ h2₀ hℓ₀ scheme st st_pre g_new d d' storeLvl sl_pre u₀
      key vals_pre ys a xk oldCode m_pre s)
    (hsd : ∀ j (hj : j ≤ (canonicalSchedule h).depth) (v : Fin ((canonicalSchedule h).numNodes j)),
      ¬ (canonicalSchedule h).InSubtree ℓ₀ u₀ j v → g_new.seed j hj v = st.seeds.seed j hj v)
    (hofFn : List.ofFn (xk ∘ τ) = canonLeafSortedList (canonicalSchedule h) g_new
      ((canonicalSchedule h).paddedDom d') ℓ₀ hℓ₀ u₀)
    (hp1 : Pass1Post h w 0 scheme g_new ℓ₀ hℓ₀ u₀ (xk ∘ τ) (oldCode ∘ τ)
      (fun k => ((d' (xk (τ k))).getD ⟨0, (canonicalSchedule h).val_pos⟩).val >>> valLowBitsOf h)
      ⟨(s .core).mem, (s .core).frontier⟩ r s_p1)
    (hm1_reb : ModifiesStore (rebuildFp h ℓ₀ u₀
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val a.opMode)
      (coreView h w 0 (s .core).mem) (coreView h w 0 m₁.mem))
    (hm1 : ModifiesStore (pass1Footprint h ℓ₀ u₀)
      (coreView h w 0 (s .core).mem) (coreView h w 0 m₁.mem))
    (hext1 : ∀ j < a.extLen, readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0) m₁.mem j =
      readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0) (s .core).mem j)
    (hext2 : ∀ j < a.extLen, readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0) m₂.mem j =
      readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0) (s .core).mem j)
    (hsib₁ : ∀ u, u ≠ ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val →
      ∀ i, vals₁ u i = vals_pre u i)
    (hvu₁ : ∀ i < prePassCounts (canonicalTreeLayout h w 0).fe a.opMode
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val m_pre
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val,
      vals₁ ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val i =
        vals_pre ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val i)
    (hpp2 : RebuildPass2Post h w ℓ₀
      ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val a.extLen a.opMode u₀
      (prePassCounts (canonicalTreeLayout h w 0).fe a.opMode
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val m_pre) vals₁ m₁ m₂)
    (hraw_sib : ∀ u < 2 * (canonicalTreeLayout h w 0).fe.numRoots,
      u ≠ ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val →
      ∀ i < prePassCounts (canonicalTreeLayout h w 0).fe a.opMode
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val m_pre u,
        rawVals u i = vals₁ u i)
    (hraw_keep : ∀ j < prePassCounts (canonicalTreeLayout h w 0).fe a.opMode
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val m_pre
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val,
      (∀ q < a.extLen, (readExtEntry (mkCanonicalSlotDecodeCfg h w 0 ℓ₀
          ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val u₀.val) m₁.mem q).jExt
          = 1 →
        (readExtEntry (mkCanonicalSlotDecodeCfg h w 0 ℓ₀
          ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val u₀.val) m₁.mem q).sExt
          ≠ j) → rawVals ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val j =
        vals₁ ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val j)
    (hs3 : RebuildStage3Ge2Post h w ℓ₀
      ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val a.len a.extLen a.opMode r
      h2₀ hℓ₀ u₀ scheme g_new ((canonicalSchedule h).paddedDom d') (xk ∘ τ)
      (fun k => (d' k).getD ⟨0, (canonicalSchedule h).val_pos⟩)
      (prePassCounts (canonicalTreeLayout h w 0).fe a.opMode
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val m_pre) rawVals
      (fun j h2 hlt => (st_pre.inner j h2 (hlt.trans_le hℓ₀)
        ((canonicalSchedule h).ancestorAt hlt.le u₀)).table)
      (fun j h2 hlt => (ctx.anc_ok j h2 hlt).choose) s_p1 m₂ t) :
    RbGe2Q3 h w padCard ℓ₀ h2₀ hℓ₀ scheme st g_new d d' u₀ key a
      ⟨(s .core).mem, (s .core).frontier⟩ r m₂ t := by
  let fe := (canonicalTreeLayout h w 0).fe
  let u₁ := (canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀
  let cnts := prePassCounts fe a.opMode u₁.val m_pre
  obtain ⟨hhdr0, hhdr2, hkq2, _⟩ :=
    rebuild_ge2_rootMeta_frame ctx.u_le u₀ u₁.isLt ctx.pre.pre_mod hm1 hpp2.mod_p2
  obtain ⟨_, hcore, _⟩ := ctx.pre.tree_rep.rootRep
  have hcnt_tc := rootCount_le_tc hcore u₁.isLt
  have hmod' := (hm1_reb.trans hpp2.mod_reb).trans hs3.mod_reb
  have hcl' := rebuild_clmul_of_mod h ctx.u_le hmod' (Set.notMem_empty _)
    (fun i hi => by
      rw [rebuildFp_port_empty h u₀ (Or.inl rfl)] at hi
      exact hi) ctx.ready.clmulRep
  have hcnt_u_le : readRootCount fe m_pre u₁.val ≤ cnts u₁.val :=
    (Nat.le_add_right _ _).trans_eq (prePassCounts_self (fe := fe) u₁.isLt).symm
  have hspl := rebuild_ge2_full_splice (s₀ := ⟨(s .core).mem, (s .core).frontier⟩)
    (wl₀ := fun j h2 hlt => (ctx.anc_ok j h2 hlt).choose)
    ctx.u_le ctx.pre (fun j h2 hlt => (ctx.anc_ok j h2 hlt).choose_spec) hsd
    hofFn hp1 hmod' hcl' hext2 (hhdr2 u₁.val u₁.isLt).1 (fun j hj => hkq2 j (hj.trans_le hcnt_tc))
    (fun u hu hnu i hi =>
      (hraw_sib u (lt_rootPoolEnv_numRoots (fe := fe) hu) hnu i
        (lt_of_lt_of_eq hi ((prePassCounts_ne (fe := fe) (op := a.opMode) (mem := m_pre)
          hnu).trans (ite_eq_left (show u < fe.numRoots from hu))).symm)).trans
        (hsib₁ u hnu i))
    (fun j hj hnr =>
      (hraw_keep j (hj.trans_le hcnt_u_le) fun q hq hje hse =>
        hnr q hq ((congrArg ExtEntry.jExt (hext1 q hq)).symm.trans hje)
          ((congrArg ExtEntry.sExt (hext1 q hq)).symm.trans hse)).trans
        (hvu₁ j (hj.trans_le hcnt_u_le))) hs3
  refine ⟨hs3.frontier_eq, hs3.wf, hmod', hspl, ?_⟩
  have ha := hs3.forest_amort fun u _ hnu => (prePassCounts_ne hnu).trans
    (rootCountsOf_apply_congr fun hu => (hhdr2 u hu).1).symm
  have hpp := (hpp2.poolPot_eq cnts).trans
    ((rebuild_dir_of_mod h ctx.u_le hm1 (Set.notMem_empty ·)).2 cnts)
  have hsum : ∑ u ∈ Finset.range fe.numRoots, readRootInsCount fe m₂.mem u =
      ∑ u ∈ Finset.range fe.numRoots, readRootInsCount fe (s .core).mem u :=
    Finset.sum_congr rfl fun u hu =>
      (hhdr2 u (Finset.mem_range.mp hu)).2.trans (hhdr0 u (Finset.mem_range.mp hu)).2.symm
  have hpc0 : prePassCounts fe a.opMode u₁.val (s .core).mem = cnts := by
    have hrc : rootCountsOf fe (s .core).mem = rootCountsOf fe m_pre :=
      funext fun u => rootCountsOf_apply_congr fun hu => (hhdr0 u hu).1
    dsimp only [cnts, prePassCounts]
    rw [hrc, (hhdr0 u₁.val u₁.isLt).1]
  rw [hpc0]
  dsimp only [prePassForestPot]
  rwa [hpp, hsum] at ha

private theorem rb_ge2_s3_step {r : ℕ} {m₁ m₂ : Memory.State}
    (ctx : RebuildGe2Ctx h w padCard ℓ₀ h2₀ hℓ₀ scheme st st_pre g_new d d' storeLvl sl_pre u₀
      key vals_pre ys a xk oldCode m_pre s)
    (hsd : ∀ j (hj : j ≤ (canonicalSchedule h).depth) (v : Fin ((canonicalSchedule h).numNodes j)),
      ¬ (canonicalSchedule h).InSubtree ℓ₀ u₀ j v → g_new.seed j hj v = st.seeds.seed j hj v)
    (hext_ge : a.len - (canonicalSchedule h).nLow ℓ₀ ≤ a.extLen)
    (hext_wm : a.extLen ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hp1s : RebuildStage1Post h w ℓ₀
      ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val a.len a.extLen a.opMode
      a.freshValLow hℓ₀ u₀ scheme g_new ((canonicalSchedule h).paddedDom d') xk oldCode
      (fun x => ⟨((d' x).getD ⟨0, (canonicalSchedule h).val_pos⟩).val,
        (Fin.isLt _).trans_eq (canonicalSchedule_valBound h)⟩)
      (prePassCounts (canonicalTreeLayout h w 0).fe a.opMode
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val m_pre)
      vals_pre ⟨(s .core).mem, (s .core).frontier⟩ r m₁)
    (hp2 : Pass2RelocatePost h w 0 ℓ₀
      ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val u₀.val a.len a.freshValLow
      (fun k => (readItemTuple (canonicalItemBuf h w 0) m₁.mem k.val).f4)
      (fun k => (readItemTuple (canonicalItemBuf h w 0) m₁.mem k.val).f1) m₁ m₂) :
    let P := canonicalSchedule h
    let inp3 := RebuildStage3Args.ofLayout (canonicalTreeLayout h w 0)
      a.lvl0 a.rootU1 a.subRoot a.len a.extLen a.opMode r
    RebuildStage3Pre w inp3 m₂ ∧
    Memory.FramedTriple w m₂ (rebuildStage3Prog inp3)
      (pass3InitSubCost P ℓ₀ + (48 + 76 * a.len) + pass3AncCost P ℓ₀ a.len a.extLen)
      (subtreeStepModSet h w 0)
      (fun _ t => RbGe2Q3 h w padCard ℓ₀ h2₀ hℓ₀ scheme st g_new d d' u₀ key a
        ⟨(s .core).mem, (s .core).frontier⟩ r m₂ t) := by
  let P := canonicalSchedule h
  let h1₀ := Nat.one_le_of_lt h2₀
  let u₁ := P.ancestorAt h1₀ u₀
  let cnts := prePassCounts (canonicalTreeLayout h w 0).fe a.opMode u₁.val m_pre
  let valOf : Fin P.paddedUniv → Fin P.valBound := fun x => (d' x).getD ⟨0, P.val_pos⟩
  let valV : Fin P.paddedUniv → Fin V :=
    fun x => ⟨(valOf x).val, (valOf x).isLt.trans_eq (canonicalSchedule_valBound h)⟩
  have hne1 : ℓ₀ ≠ 1 := Nat.ne_of_gt h2₀
  have hop : a.opMode ≠ 0 := (rebuild_mode_dom ctx.pre.mode).1
  have hadd0 : rebuildStage1Add P ℓ₀ a.len a.opMode = 0 := ite_eq_right hne1
  have hupd0 : Function.update cnts u₁.val (cnts u₁.val + rebuildStage1Add P ℓ₀ a.len a.opMode) =
      cnts := by rw [hadd0, Nat.add_zero, Function.update_eq_self]
  obtain ⟨_, hsp0, hit0, _, _⟩ := hp1s.p1
  obtain ⟨_, _, hp10⟩ := hsp0.sorted_post
  obtain ⟨vals₁, hrep₁, hsib₁, hvu₁⟩ := hp1s.pool
  rw [hupd0] at hrep₁
  have hev1 : ExtTabValid P (mkCanonicalSlotDecodeCfg h w 0 ℓ₀ u₁.val u₀.val) ℓ₀
      (cnts u₁.val) a.extLen m₁.mem := by
    have h' := hp1s.ext_valid
    rwa [hadd0, Nat.add_zero] at h'
  have hpp2 := rebuild_post_pass2
    (newCode := fun k => (readItemTuple (canonicalItemBuf h w 0) m₁.mem k.val).f1)
    h ctx.u_le ctx.v_lt.le h1₀ hℓ₀ u₀ u₁.isLt hop
    (ctx.frontier_le.trans_eq hp1s.frontier_eq.symm) hp1s.ready.descRep hev1 hrep₁ le_rfl
    (fun k => by
      rw [hit0 k.val k.isLt]
      exact hp10.active_code (fun h' => (hne1 h').elim) (fun _ => hext_ge) k) hp2
  obtain ⟨rawVals, hraw, hraw_sib, hraw_keep, hraw_low⟩ := hpp2.pool
  obtain ⟨_, τ, hofFn, hp1, hrel, hinp⟩ := rb_s3in_of_p2 (m₀ := ⟨(s .core).mem, (s .core).frontier⟩)
    h1₀ ctx.u_le ctx.v_lt ctx.frontier_le u₁.isLt hop
    (SubtreeLoadReady.of_allGoodSeeds hℓ₀ u₀ ctx.pre.good_new) (fun h' => (hne1 h').elim)
    ctx.xk_inj ctx.xk_img hp1s hp2 hpp2.mod_p2 (by rwa [hupd0]) hraw_low
  rw [hupd0] at hinp
  have hext1 : ∀ j < a.extLen, readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0 u₁.val 0) m₁.mem j =
      readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0 u₁.val 0) (s .core).mem j := hp1s.ext_eq
  have hext2 : ∀ j < a.extLen, readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0 u₁.val 0) m₂.mem j =
      readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0 u₁.val 0) (s .core).mem j := fun j hj =>
    (rebuild_ext_of_mod (ℓ₀ := 0) (u₁ := u₁.val) (u₀ := 0) h hp1s.wf hp2.wf hpp2.mod_p2
      (Set.notMem_empty ·) (hj.trans_le hext_wm)).trans (hext1 j hj)
  have hm1 := hp1s.mod_ge2 h2₀
  have hext_low := rebuild_ext_low_of_pass2 (valOf := fun k => valV (xk (τ k)))
    h2₀ hp1 hp1s.ready.descRep hraw_low hrel
  obtain ⟨hp3, hft3⟩ := rebuildStage3_ge2_spec
    (wl₀ := fun j h2 hlt => (ctx.anc_ok j h2 hlt).choose) h2₀ hinp
    (fun _ _ hfr_s _ hwf_s hmi hms hrdy_s hpool_s hit_s hext_s =>
      rebuild_ge2_mk_anc_ctx (s₀ := ⟨(s .core).mem, (s .core).frontier⟩) ctx.u_le ctx.pre
        (fun j h2 hlt => (ctx.anc_ok j h2 hlt).choose_spec) hinp.xk_inj hinp.xk_img
        hp1 hrep₁ hm1 hpp2 hraw_sib (hraw_keep h2₀) hext_low hext1
        (fun j hj => (hext_s j hj).trans (hext2 j hj))
        (ctx.frontier_le.trans_eq (hfr_s.trans (hp2.frontier_eq.trans hp1s.frontier_eq)).symm)
        hwf_s hmi hms hrdy_s hpool_s hit_s)
  dsimp only
  rw [ctx.lvl_eq, ctx.root_eq, ctx.subRoot_eq]
  exact ⟨hp3, hft3.mono le_rfl fun _ _ => rb_ge2_s3_post ctx hsd hofFn hp1 hp1s.mod_reb hm1
    hext1 hext2 hsib₁ hvu₁ hpp2 hraw_sib (hraw_keep h2₀)⟩

/-- Full-tree `2 ≤ ℓ₀ ≤ depth` `Store.StoreTriple` for `subtreeRebuild` (`opMode ∈ {1, 2, 3}`). -/
theorem subtreeRebuild_ge2_storeTriple
    (ctx : RebuildGe2Ctx h w padCard ℓ₀ h2₀ hℓ₀ scheme st st_pre g_new d d' storeLvl sl_pre u₀
      key vals_pre ys a xk oldCode m_pre s) :
    RebuildStorePre w a s ∧
    Store.StoreTriple w s (subtreeRebuild a)
      (rebuildGe2Cost (canonicalSchedule h) ℓ₀ a.len a.extLen)
      (StoreFootprint.only {.core})
      (fun _ s' => RebuildFullPost h w padCard ℓ₀ (Nat.one_le_of_lt h2₀) hℓ₀ scheme st g_new d d'
        u₀ key a s s') := by
  let P := canonicalSchedule h
  let m₀ : Memory.State := ⟨(s .core).mem, (s .core).frontier⟩
  have h1₀ := Nat.one_le_of_lt h2₀
  let u₁ := P.ancestorAt h1₀ u₀
  let cnts := prePassCounts (canonicalTreeLayout h w 0).fe a.opMode u₁.val m_pre
  let valV : Fin P.paddedUniv → Fin V := fun x =>
    ⟨((d' x).getD ⟨0, P.val_pos⟩).val, (Fin.isLt _).trans_eq (canonicalSchedule_valBound h)⟩
  have hne1 : ℓ₀ ≠ 1 := Nat.ne_of_gt h2₀
  have hop : a.opMode ≠ 0 := (rebuild_mode_dom ctx.pre.mode).1
  obtain ⟨htab, _⟩ := rebuild_preFp_empty_tabs_rootMeta h u₀ u₁.val
  have hsd : ∀ j (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      ¬ P.InSubtree ℓ₀ u₀ j v → g_new.seed j hj v = st.seeds.seed j hj v := fun j hj v hns =>
    (rebuild_seeds_off_of_pre ctx.u_le u₀ (fun h' => (hne1 h').elim) ctx.pre.tree_rep ctx.ready
      ctx.pre.pre_mod (Set.notMem_empty _) Set.Subset.rfl j hj v hns).trans
      (congrArg (fun sa => sa.seed j hj v) ctx.pre.seeds_eq)
  obtain ⟨hext_add, hev⟩ := rebuild_ge2_ext_valid ctx.pre hsd
  have hlen_eq : a.len = (g_new.activeAt (P.paddedDom d') ℓ₀ hℓ₀ u₀).card := by
    rw [← ctx.xk_img, Finset.card_image_of_injective _ ctx.xk_inj, Finset.card_fin]
  have hext_ge : a.len - P.nLow ℓ₀ ≤ a.extLen :=
    Nat.sub_le_of_le_add (hlen_eq.trans hext_add.symm).le
  have hload := SubtreeLoadReady.of_allGoodSeeds hℓ₀ u₀ ctx.pre.good_new
  have hs1ctx : RebuildStage1Ctx h w ℓ₀ u₁.val a.len a.extLen a.opMode a.freshValLow h1₀ hℓ₀ u₀
      scheme g_new (P.paddedDom d') xk oldCode valV cnts vals_pre m₀ :=
    ⟨ctx.u_le, ctx.v_lt.le, ctx.frontier_le, ctx.wf, u₁.isLt, ctx.ready,
      rebuild_mm_of_mod h ctx.pre.pre_mod htab ctx.pre.tree_rep.mmTabRep,
      rebuild_choose_of_mod h ctx.u_le ctx.pre.pre_mod htab ctx.pre.tree_rep.chooseRep,
      hload, ctx.xk_inj, ctx.xk_img, ctx.xk_mono, ctx.buf, ctx.pool_rep, hev,
      fun h' => (hne1 h').elim, fun _ => ctx.old_ok⟩
  obtain ⟨hpre1, hft1⟩ := rebuildStage1_spec hs1ctx
  obtain ⟨hwc, hfa_c⟩ := rb_ge2_costs P hne1 a.len a.extLen a.opMode
  obtain ⟨hpre, hst⟩ := rb_store_compose
    (Q1 := RebuildStage1Post h w ℓ₀ u₁.val a.len a.extLen a.opMode a.freshValLow hℓ₀ u₀
      scheme g_new (P.paddedDom d') xk oldCode valV cnts vals_pre m₀)
    (Q2 := fun _ m₁ m₂ => Pass2RelocatePost h w 0 ℓ₀ u₁.val u₀.val a.len a.freshValLow
      (fun k => (readItemTuple (canonicalItemBuf h w 0) m₁.mem k.val).f4)
      (fun k => (readItemTuple (canonicalItemBuf h w 0) m₁.mem k.val).f1) m₁ m₂)
    (Q3 := fun r _ m₂ t => RbGe2Q3 h w padCard ℓ₀ h2₀ hℓ₀ scheme st g_new d d' u₀ key a m₀ r m₂ t)
    h ctx.u_le ctx.v_lt ctx.cfg ctx.width_eq ctx.wf
    (by
      dsimp only
      rw [ctx.lvl_eq, ctx.root_eq, ctx.subRoot_eq]
      exact ⟨hpre1, hft1⟩)
    (fun _ _ hp => hp.frontier_eq)
    (fun _ _ hcf hw1 _ hp1s => rb_pass2_step (m₀ := m₀) h1₀ ctx.u_le ctx.v_lt.le ctx.frontier_le
      (hcf.symm ▸ ctx.cfg) hw1 ctx.lvl_eq ctx.root_eq ctx.subRoot_eq u₁.isLt hop hload ctx.xk_inj
      ctx.xk_img ctx.fresh_lt ctx.old_inj (fun h' => (hne1 h').elim) (fun _ => hext_ge) hp1s)
    (fun _ _ _ hp1s hp2 =>
      let ⟨hp3, hft3⟩ := rb_ge2_s3_step ctx hsd hext_ge (hev.len_le_cap h1₀ hℓ₀) hp1s hp2
      ⟨hp3, hft3, fun _ hq => hq.1⟩) hwc
  obtain ⟨hv, hc, hm, hcf, hw', hfr', htl, _, _, _, _, _,
    ⟨_, hwf', hmod', hspl, ha3⟩, hsc⟩ := Store.storeTriple_iff.mp hst
  obtain ⟨_, hmc1, _, _⟩ := framedTriple_iff_realization.mp hft1
  rw [ctx.lvl_eq, ctx.root_eq, ctx.subRoot_eq] at hsc
  refine ⟨hpre, Store.storeTriple_iff.mpr ⟨hv, hc, hm,
    ⟨hcf, hw', hfr', hwf', htl, hmod', hspl, ?_⟩⟩⟩
  dsimp only
  rw [ite_eq_right hne1]
  dsimp only [m₀, u₁, P] at hmc1 ha3 hsc hfa_c
  omega

end Ge2

end Specs

/-! ## Section 4: Closed Boundary and Conditional `StoreTriple` Witnesses -/

/-- Closed boundary witness (without unfolding `thresholdLogN`) verifying
`realizes_subtreeRebuild`, plus (at `U = 2 ^ w - 1`, `Fits w U ∧ 2 ^ w ≤ U + n`,
`V ∈ {1, 2 ^ w - 1}`) `CfgRep`, `loadCfgSlice_of_cfgRep` for `92` words at offset `1`,
`mkStage1Input`/`mkStage3Input` equality, `coreSig_peak_eq`, `rebuildFp_port_empty` on all
`11` preserved `CoreRegion`s, and the `opMode = 0` amortized cost formula, and (at
`U = 2 ^ (2 * L'), w = 2 * L', V = 2`) `3 ≤ depth` and `Fits (2 * L')` for every
`canonicalCfgWord` slot below `cfgWords`. -/
private example :
    let L := thresholdLogN 1 2
    let w := 2 * L + 1
    let U := 2 ^ w - 1
    let n := 2 ^ L
    Fits w U ∧ 2 ^ w ≤ U + n ∧
    Store.Realizes coreSig .exact subtreeRebuild WordEncoding.encode WordEncoding.encode
      RebuildStorePre (fun _ _ => 0) ∧
    (∀ V, V = 1 ∨ V = 2 ^ w - 1 → ∃ (h : ValidRegime U V n n 1 1 2 1)
      (s : AddressSpaceStore CorePort),
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      let u₁ : Fin (P.numNodes 1) := ⟨0, P.numNodes_pos 1⟩
      CfgRep h w (s .cfg) ∧
      Store.StoreTriple w s (loadCfgSlice 92 1) 92 (StoreFootprint.only ∅)
        (fun c s' => c = (fun i : Fin 92 => (s .cfg).mem (1 + i.val)) ∧ s' = s) ∧
      (∀ a c1,
        mkStage1Input (fun i : Fin 92 => (s .cfg).mem (1 + i.val)) a =
          ⟨Pass1AssignInput.ofLayout tl (chooseTabOffOf P) a.lvl0 a.subRoot a.len,
            tl.fe, a.rootU1, a.opMode⟩ ∧
        mkStage3Input (fun i : Fin 92 => (s .cfg).mem (1 + i.val)) a c1 =
          RebuildStage3Args.ofLayout tl a.lvl0 a.rootU1 a.subRoot a.len a.extLen a.opMode c1) ∧
      (∀ a t, Store.peak (subtreeRebuild a) s t = (s t).frontier) ∧
      (∀ op (rg : CoreRegion), (rg = .clmul ∨ rg = .hdr ∨ rg = .tabs ∨ rg = .seeds ∨
          rg = .altSeeds ∨ rg = .tmpHdr ∨ rg = .path ∨ rg = .rootPref ∨ rg = .bridgeSeed ∨
          rg = .rootOverflowSlots ∨ rg = .guard) →
        (rebuildFp h 1 u₁ u₁.val op).bits rg = ∅) ∧
      ∀ len, rebuildLvl1ForestAmortCost P len 0 =
        rebuildBaseCost P 1 len + 158 + 76 * len +
          5066 * (len - P.branchFactor 1 * P.nLow 2)) ∧
    (∃ (L' : ℕ) (h' : ValidRegime (2 ^ (2 * L')) 2 (2 ^ L') (2 ^ L') 1 1 1 1),
      3 ≤ (canonicalSchedule h').depth ∧
      ∀ i < cfgWords, Fits (2 * L') (canonicalCfgWord h' (2 * L') i)) := by
  intro L w U n
  have h4 : 4 ≤ L := ValidRegime.four_le_thresholdLogN 1 2
  have hn_pos : 1 ≤ n := Nat.two_pow_pos L
  have hU_lo : n ^ (1 + 1) ≤ U ^ 1 := by
    have hp2 : n ^ (1 + 1) = 2 ^ (2 * L) :=
      (Nat.pow_mul 2 L 2).symm.trans (congrArg (2 ^ ·) (Nat.mul_comm L 2))
    rw [pow_one, hp2]
    exact Nat.le_sub_one_of_lt (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _))
  have hU_up : U ^ 1 ≤ n ^ (1 + 2) :=
    (pow_one U).le.trans (((Nat.sub_le _ _).trans
      (Nat.pow_le_pow_right Nat.two_pos (show w ≤ L * 3 by omega))).trans_eq (Nat.pow_mul 2 L 3))
  refine ⟨Nat.sub_lt (Nat.two_pow_pos w) Nat.zero_lt_one, by omega, realizes_subtreeRebuild,
    fun V hVm => ?_, ?_⟩
  · have h2 : 2 ≤ 2 ^ w := Nat.le_self_pow (by omega) 2
    have hVbd : 1 ≤ V ∧ V < 2 ^ w := by rcases hVm with rfl | rfl <;> omega
    have hreg : ValidRegime U V n n 1 1 2 1 := by
      refine ⟨le_rfl, le_rfl, le_rfl, hVbd.1, (thresholdN_eq 1 2).le, hU_lo, hU_up, hn_pos,
        le_rfl, ?_⟩
      dsimp only [n]
      rw [Nat.log_pow Nat.one_lt_two]
      exact Nat.le_mul_of_pos_right _ (by omega)
    let s : AddressSpaceStore CorePort := fun
      | .cfg => Cslib.WordRAM.AddressSpace.ofMem w cfgWords (canonicalCfgWord hreg w)
      | .core => Cslib.WordRAM.AddressSpace.ofMem w 0 (fun _ => 0)
    have hcfg : CfgRep hreg w (s .cfg) := ⟨le_rfl, fun _ hi => ite_eq_left hi⟩
    obtain ⟨_, hld⟩ := loadCfgSlice_of_cfgRep hreg (Nat.sub_le _ _) hVbd.2.le 92 1 (by decide) hcfg
    exact ⟨hreg, s, hcfg, hld, mkStageInputs_eq hreg hcfg,
      fun a t => coreSig_peak_eq (subtreeRebuild a) s t,
      fun _ _ hrg => rebuildFp_port_empty hreg ⟨0, (canonicalSchedule hreg).numNodes_pos 1⟩ hrg,
      fun len => by
        let P := canonicalSchedule hreg
        let c1 := len - P.branchFactor 1 * P.nLow 2
        change (rebuildBaseCost P 1 len + 158 + 76 * len + 2566 * c1) + 2500 * c1 =
          rebuildBaseCost P 1 len + 158 + 76 * len + 5066 * c1
        omega⟩
  · obtain ⟨L', h', h3⟩ := Ops.exists_validRegime_three_le_depth
    have h2 : 2 ≤ 2 ^ (2 * L') := h'.two_le_n.trans
      ((Nat.le_mul_of_pos_left _ Nat.two_pos).trans h'.two_mul_n_le_univ)
    exact ⟨L', h', h3, fun i _ => canonicalCfgWord_fits h' le_rfl h2 i⟩

/-- Conditional `StoreTriple` witness (not a closed non-vacuity witness: contexts are assumed),
exercising all three `subtreeRebuild_*_storeTriple` theorems (extracting `RebuildFullPost.splice`
at `ℓ₀ = 1`, `ℓ₀ = 2`, and `ℓ₀ = 3`) and `RootSubtreeRep.of_sibling_write`. -/
private example :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1),
      let w := 2 * L
      let P := canonicalSchedule h
      (∀ scheme g S u₁ a xk oc valOf cnts vals s,
        RebuildLvl1Ctx h w scheme g S u₁ a xk oc valOf cnts vals s →
        RebuildStorePre w a s ∧
        ∀ (st_s : P.TreeState) (u : Fin (P.numNodes 1)), u ≠ u₁ →
          RootSubtreeRep P w scheme st_s u (cnts u.val)
            ((rootSubtreeLayoutWith h .seeds (Or.inl rfl) u).get (coreView h w 0 (s .core).mem))
            (vals u.val) →
          ∃ vals' : ℕ → ℕ → ℕ, RootSubtreeRep P w scheme st_s u (Function.update cnts u₁.val
              (a.len - P.branchFactor 1 * P.nLow 2) u.val)
            ((rootSubtreeLayoutWith h .seeds (Or.inl rfl) u).get
              (coreView h w 0 ((Store.spec coreSig w).clientState s (subtreeRebuild a) .core).mem))
            (vals' u.val)) ∧
      (∀ (pc : ℕ) scheme st g d d' sl u₁ key a xk oc m_pre s,
        RebuildLvl1FullCtx h w pc scheme st g d d' sl u₁ key a xk oc m_pre s →
        RebuildStorePre w a s ∧
        ∃ st' : P.TreeState, st'.seeds = g ∧ st'.sentCount = st.sentCount) ∧
      ∃ h3 : 3 ≤ P.depth,
        (∀ (pc : ℕ) scheme st st_p g d d' sl sl_p u₀ key vp ys a xk oc m_pre s,
          RebuildGe2Ctx h w pc 2 le_rfl P.two_le_depth scheme st st_p g d d' sl sl_p u₀ key vp ys
            a xk oc m_pre s →
          RebuildStorePre w a s ∧
          ∃ st' : P.TreeState, st'.seeds = g ∧ st'.sentCount = st.sentCount) ∧
        (∀ (pc : ℕ) scheme st st_p g d d' sl sl_p u₀ key vp ys a xk oc m_pre s,
          RebuildGe2Ctx h w pc 3 (by decide) h3 scheme st st_p g d d' sl sl_p u₀ key vp ys
            a xk oc m_pre s →
          RebuildStorePre w a s ∧
          ∃ st' : P.TreeState, st'.seeds = g ∧ st'.sentCount = st.sentCount) := by
  obtain ⟨L, h, h3⟩ := Ops.exists_validRegime_three_le_depth
  refine ⟨L, h, fun _ _ _ u₁ a _ _ _ _ _ _ ctx => ?_,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ctx => ?_, h3,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ctx => ?_,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ctx => ?_⟩
  · obtain ⟨hpre, hst⟩ := subtreeRebuild_lvl1_storeTriple ctx
    obtain ⟨_, _, _, hp⟩ := Store.storeTriple_iff.mp hst
    obtain ⟨vals', _, _, _, hsib, _⟩ := hp.state
    refine ⟨hpre, fun _ u hne hr => ⟨vals', hr.of_sibling_write hne
      (hp.modifies.mono (rebuildFp_sub_rootSubtreeWriteFp h u₁ a.opMode) Set.Subset.rfl)
      (Function.update_of_ne (fun he => hne (Fin.ext he)) _ _)
      (hsib u.val (u.isLt.trans_le (Nat.le_mul_of_pos_left _ Nat.two_pos))
        (fun he => hne (Fin.ext he)))⟩⟩
  · obtain ⟨hpre, hst⟩ := subtreeRebuild_lvl1_full_storeTriple ctx
    obtain ⟨_, _, _, hp⟩ := Store.storeTriple_iff.mp hst
    obtain ⟨st', _, hsd, hsc, _⟩ := hp.splice
    exact ⟨hpre, st', hsd, hsc⟩
  · obtain ⟨hpre, hst⟩ := subtreeRebuild_ge2_storeTriple ctx
    obtain ⟨_, _, _, hp⟩ := Store.storeTriple_iff.mp hst
    obtain ⟨st', _, hsd, hsc, _⟩ := hp.splice
    exact ⟨hpre, st', hsd, hsc⟩
  · obtain ⟨hpre, hst⟩ := subtreeRebuild_ge2_storeTriple ctx
    obtain ⟨_, _, _, hp⟩ := Store.storeTriple_iff.mp hst
    obtain ⟨st', _, hsd, hsc, _⟩ := hp.splice
    exact ⟨hpre, st', hsd, hsc⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

end
