/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash.PhysCommon
import CslibFrontier.Computability.WordRAM.AddressSpace.ForLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash.MigrateInv
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash.MigrateSteps
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.CoreStep
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import Mathlib.Tactic.Ring

/-!
# Global Rehash: Fixed-Count Gradual Migration on `physSig`

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, gradual global-rehash migration). Given a sampled good alternate level-`0` seed in
`CoreRegion.altSeeds` and a sampled good bridge seed in `CoreRegion.bridgeSeed`, migrates every
level-`1` root subtree from `Ao u` (under `c.st.seeds`) to `An u` (under the alternate level-`0`
seed) while applying the single-key insert or delete trigger, using `2 ^ bridgeStepBits P` rounds
of fixed-count guarded `for` loops (no `while` loops, no banker's potential, and no `rKeys` or
`Ops.NodeQuery` calls). All Stage 3 bundle, per-step, and loop helpers stay private to this module.

## Main definitions

* `MigratePost`: exit postcondition on `physSig` preserving the seven-port frame and `[coreWords h
  c.w, ∞)`, preserving alternate and primary level-`0` seeds, draining overflow buckets to zero,
  and establishing `RootSubtreeRep` / `NodeStoreSem` on `An u` with `d'` values.

## Main results

* `exists_migrateGlobal_phys`: parameter-free, `¬ReadsWidth` Stage 3 migration emitter on
  `physSig` running in expected time at most `cMig * (maxLevelStepCost q_min p_max + 1) * n ^ 2`
  (accepting aliased `src` registers) with `peakFrontiers = x.addressSpaces · |>.frontier`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.WordRAM.AddressSpace (CodeExecDist forRangeCode forRangeCode_not_readsWidth)
open Cslib.WordRAM.AddressSpace.CodeExecDist
  (const_nat forRange_law of_codeExecPeak_eq seq_const_exists_law seq_pure_nat)
open Cslib.WordRAM.AddressSpace.Code
  (readsWidth_branch readsWidth_mapPort readsWidth_op readsWidth_seq readsWidth_skip)
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.SubconstantRedundancy
open DfsCoordSpec Layout
open SubtreeHarvest SubtreePrePass SubtreeRehash SubtreeSample SubtreeSpace
open TreeSchedule.SeedAssignment (mem_activeAt_iff)
open scoped ENNReal

private abbrev MgData (r : ℕ) := AddressSpace.Data PhysPort r
private abbrev MgCode (r : ℕ) := AddressSpace.Code physSig .exact r

/-! ## Section 1: Public Exit Contract -/

/-- Exit postcondition of `exists_migrateGlobal_phys` on `physSig`. Preserves all seven
`PhysPort`s via `frame` (`.cfg`, `.rootPref`, `.bridgeSeed`, `.rKeys` verbatim; width and frontier
of every port; non-`tmp` registers; and the `.core` tail `[coreWords h c.w, ∞)`), preserves the
alternate level-`0` seed and primary level-`0` seed row, drains every overflow bucket to zero, and
leaves each level-`1` root `u` storing `An u` (lifted under `c.st.seeds`) with `d'` values. -/
structure MigratePost {U V n R p_min q_min p_max q_max r m : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    (c : GlobalSampleCtx h) (d' : (canonicalSchedule h).PaddedDict)
    (tmp : Fin m → Fin r) (x z : AddressSpace.Data PhysPort r) : Prop where
  /-- Full seven-port frame, register preservation, and `[coreWords h c.w, ∞)` core tail. -/
  frame : PhysRehashFrame h c.w tmp x z
  /-- Sampled alternate level-`0` seed in `CoreRegion.altSeeds` is unchanged. -/
  alt_eq : altTopSeedOf h c.w (z.addressSpaces .core).mem =
    altTopSeedOf h c.w (x.addressSpaces .core).mem
  /-- Header (`sentCount`, `padCard`), static tables (`c.scheme`), readiness, and lookup tables. -/
  meta_rep : GlobalCoreMeta c (coreSeedsOf h c.w (z.addressSpaces .core).mem)
    (z.addressSpaces .core).mem
  /-- Primary level-`0` seed row is still `c.st.seeds.seed 0`. -/
  seed_zero_eq : (coreSeedsOf h c.w (z.addressSpaces .core).mem).seed 0 (Nat.zero_le _) =
    c.st.seeds.seed 0 (Nat.zero_le _)
  /-- Shared root value pool (with empty overflow buckets) and per-root migrated subtrees. -/
  forest :
    let P := canonicalSchedule h
    let h1d := Nat.one_le_of_lt P.two_le_depth
    let s0 := c.st.seeds
    let gAlt := replaceSeedRow s0 0 (fun _ => altTopSeedOf h c.w (x.addressSpaces .core).mem)
    let seeds := coreSeedsOf h c.w (z.addressSpaces .core).mem
    let rv := coreView h c.w 0 (z.addressSpaces .core).mem
    let vD' : Fin P.paddedUniv → Fin P.valBound := fun y => (d' y).getD ⟨0, P.val_pos⟩
    ∃ (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ),
      SharedRootPoolRep h c.w cnts vals (rv .rootPoolDir) ((rootPoolValSpan h).get rv) ∧
      RootPoolOverflowEmpty P cnts ∧
      ∀ u : Fin (P.numNodes 1),
        let An := gAlt.primSetAt c.S' 1 h1d u
        let Su := An.map (liftPrimOne s0 u)
        ∃ (st_u : P.TreeState) (sl_u : Fin P.paddedUniv → ℕ),
          cnts u.val + P.branchFactor 1 * P.nLow 2 = An.card ∧
          RootSubtreeRep P c.w c.scheme st_u u (cnts u.val)
            ((rootSubtreeLayoutWith h .seeds (Or.inl rfl) u).get rv) (vals u.val) ∧
          (∀ y ∈ seeds.activeAt Su 1 h1d u, 1 ≤ sl_u y ∧ sl_u y ≤ P.depth) ∧
          ∀ j (h1j : 1 ≤ j) (hjd : j ≤ P.depth) (v : Fin (P.numNodes j)),
            P.InSubtree 1 u j v →
            NodeStoreSem seeds Su sl_u (fun y => vD' (liftPrimOne gAlt u (prim1OfPaddedKey P y)))
              h1j hjd v (st_u.nodeDom j h1j hjd v) (st_u.nodeQuery c.scheme j h1j hjd v)


/-! ## Section 3: Emitter Bundle, Register Bank, and Stage 3 Code -/

/-- Bundled component emitters, scratch counts, cost constants, and realization certificates for
Stage 3 gradual migration. -/
private structure MgBundle where
  /-- Scratch count of `emitPrep`. -/
  nPrep : ℕ
  /-- Cost constant of `emitPrep`. -/
  cPrep : ℕ
  /-- Scratch count of `emitInit`. -/
  nInit : ℕ
  /-- Cost constant of `emitInit`. -/
  cInit : ℕ
  /-- Scratch count of `emitFind`. -/
  nFind : ℕ
  /-- Cost constant of `emitFind`. -/
  cFind : ℕ
  /-- Scratch count of `emitPop`. -/
  nPop : ℕ
  /-- Cost constant of `emitPop`. -/
  cPop : ℕ
  /-- Scratch count of `emitReh`. -/
  nReh : ℕ
  /-- Cost constant of `emitReh`. -/
  cReh : ℕ
  /-- Scratch count of `emitPush`. -/
  nPush : ℕ
  /-- Cost constant of `emitPush`. -/
  cPush : ℕ
  /-- Trigger-preprocessing `coreSig` emitter. -/
  emitPrep : ∀ {r : ℕ}, (Fin 2 → Fin r) → (Fin (6 + nPrep + 1) → Fin r) →
    AddressSpace.Code coreSig .exact r
  /-- Overflow-counter zero-initialization `physSig` emitter. -/
  emitInit : ∀ {r : ℕ}, (Fin 15 → Fin r) → (Fin (0 + nInit + 1) → Fin r) →
    AddressSpace.Code physSig .exact r
  /-- Departing-key scan `coreSig` emitter. -/
  emitFind : ∀ {r : ℕ}, (Fin 5 → Fin r) → (Fin (6 + nFind + 1) → Fin r) →
    AddressSpace.Code coreSig .exact r
  /-- Room-guarded overflow-pop `physSig` emitter. -/
  emitPop : ∀ {r : ℕ}, (Fin 16 → Fin r) → (Fin (4 + nPop + 1) → Fin r) →
    AddressSpace.Code physSig .exact r
  /-- Relaxed level-`1` subtree-rehash `coreSig` emitter. -/
  emitReh : RehLvl1Emit nReh
  /-- Overflow-push `physSig` emitter. -/
  emitPush : ∀ {r : ℕ}, (Fin 18 → Fin r) → (Fin (0 + nPush + 1) → Fin r) →
    AddressSpace.Code physSig .exact r
  /-- Realization certificate for `emitPrep`. -/
  hPrep : Store.Realizes.Spec coreSig .exact prepTrigger encode encode PrepTrigStorePre
    (fun _ _ => 0) nPrep cPrep emitPrep
  /-- Realization certificate for `emitInit`. -/
  hInit : Store.Realizes.Spec (k := 15) physSig .exact initBridgeOvf encode encode InitBridgeOvfPre
    (fun _ _ => 0) nInit cInit emitInit
  /-- Realization certificate for `emitFind`. -/
  hFind : Store.Realizes.Spec coreSig .exact findDeparting encode encode FindDepStorePre
    (fun _ _ => 0) nFind cFind emitFind
  /-- Realization certificate for `emitPop`. -/
  hPop : Store.Realizes.Spec physSig .exact popBridgeOvfIfRoom encode encode PopBridgeOvfPre
    (fun _ _ => 0) nPop cPop emitPop
  /-- Level-`1` subtree-rehash certificate for `emitReh`. -/
  hReh : RehLvl1Spec nReh cReh emitReh
  /-- Realization certificate for `emitPush`. -/
  hPush : Store.Realizes.Spec physSig .exact pushBridgeOvf encode encode PushBridgeOvfPre
    (fun _ _ => 0) nPush cPush emitPush

/-- Maximum callee scratch-slice width across `B`'s six emitters. -/
private abbrev MgBundle.M (B : MgBundle) : ℕ :=
  max (6 + B.nPrep + 1) (max (0 + B.nInit + 1) (max (6 + B.nFind + 1)
    (max (4 + B.nPop + 1) (max (1 + B.nReh) (0 + B.nPush + 1)))))

/-- Total Stage 3 scratch-register count (`34` fixed slots plus `B.M`). -/
private abbrev MgBundle.nScr (B : MgBundle) : ℕ := 34 + B.M

private theorem MgBundle.le_ovf (B : MgBundle) : 0 + 15 ≤ B.nScr := by
  dsimp only [MgBundle.nScr, MgBundle.M]
  omega
private theorem MgBundle.le_prep (B : MgBundle) : 15 + (6 + B.nPrep + 1) ≤ B.nScr := by
  dsimp only [MgBundle.nScr, MgBundle.M]
  omega
private theorem MgBundle.le_init (B : MgBundle) : 34 + (0 + B.nInit + 1) ≤ B.nScr := by
  dsimp only [MgBundle.nScr, MgBundle.M]
  omega
private theorem MgBundle.le_find (B : MgBundle) : 27 + (6 + B.nFind + 1) ≤ B.nScr := by
  dsimp only [MgBundle.nScr, MgBundle.M]
  omega
private theorem MgBundle.le_pop (B : MgBundle) : 27 + (4 + B.nPop + 1) ≤ B.nScr := by
  dsimp only [MgBundle.nScr, MgBundle.M]
  omega
private theorem MgBundle.le_reh (B : MgBundle) : 33 + (1 + B.nReh) ≤ B.nScr := by
  dsimp only [MgBundle.nScr, MgBundle.M]
  omega
private theorem MgBundle.le_push (B : MgBundle) : 34 + (0 + B.nPush + 1) ≤ B.nScr := by
  dsimp only [MgBundle.nScr, MgBundle.M]
  omega

/-- Combined Stage 3 expected-step constant. -/
private abbrev MgBundle.cMig (B : MgBundle) : ℕ :=
  B.cPrep + 5 * B.cInit + B.cFind + 47 * B.cPush + 37 * B.cPop + B.cReh + 48

private def mgOvfSlots (i : Fin 15) : ℕ := if i.val < 14 then i.val + 2 else 88

/-- Fixed register-bank index `k < 34` inside `Fin B.nScr`. -/
private abbrev mgIdx {B : MgBundle} (k : ℕ) (hk : k < 34 := by decide) : Fin B.nScr :=
  ⟨k, Nat.lt_of_lt_of_le hk (Nat.le_add_right 34 B.M)⟩

private def mgSrcPrep {r : ℕ} (src : Fin 4 → Fin r) : Fin 2 → Fin r
  | ⟨0, _⟩ => src 1 | ⟨1, _⟩ => src 2

private def mgSrcFind {B : MgBundle} {r : ℕ} (src : Fin 4 → Fin r) (tmp : Fin B.nScr → Fin r) :
    Fin 5 → Fin r
  | ⟨0, _⟩ => tmp (mgIdx 25) | ⟨1, _⟩ => tmp (mgIdx 24) | ⟨2, _⟩ => src 0
  | ⟨3, _⟩ => tmp (mgIdx 17) | ⟨4, _⟩ => tmp (mgIdx 16)

private def mgSrcPush {B : MgBundle} {r : ℕ} (tmp : Fin B.nScr → Fin r)
    (rU rZ rV : Fin r) (i : Fin 18) : Fin r :=
  if hi : i.val < 15 then tmp (mgIdx i.val (by omega))
  else if i.val = 15 then rU else if i.val = 16 then rZ else rV

private def mgSrcPop {B : MgBundle} {r : ℕ} (tmp : Fin B.nScr → Fin r) (i : Fin 16) : Fin r :=
  if hi : i.val < 15 then tmp (mgIdx i.val (by omega)) else tmp (mgIdx 25)

private def mgSrcReh {B : MgBundle} {r : ℕ} (tmp : Fin B.nScr → Fin r)
    (rOp rVal : Fin r) : Fin 7 → Fin r
  | ⟨0, _⟩ => tmp (mgIdx 22) | ⟨1, _⟩ => rOp | ⟨2, _⟩ => tmp (mgIdx 23)
  | ⟨3, _⟩ => tmp (mgIdx 28) | ⟨4, _⟩ => tmp (mgIdx 29) | ⟨5, _⟩ => tmp (mgIdx 25)
  | ⟨6, _⟩ => rVal

private abbrev mgMap {r : ℕ} (cd : AddressSpace.Code coreSig .exact r) : MgCode r :=
  cd.mapPort CorePort.toPhys coreSig_le_physSig

/-- Stage 3 prologue: load `OvfEnv`, run `prepTrigger`, set `0, 1, 2`, and zero overflow counts. -/
private def MgBundle.prologue (B : MgBundle) {r : ℕ} (src : Fin 4 → Fin r)
    (tmp : Fin B.nScr → Fin r) : AddressSpace.Code physSig .exact r :=
  .seq (mgMap (emitCfgWords 15 mgOvfSlots (grRegSlice tmp 0 15 B.le_ovf))) <|
  .seq (mgMap (B.emitPrep (mgSrcPrep src) (grRegSlice tmp 15 (6 + B.nPrep + 1) B.le_prep))) <|
  .seq (.op (.const (tmp (mgIdx 21)) 0)) <|
  .seq (.op (.const (tmp (mgIdx 22)) 1)) <|
  .seq (.op (.const (tmp (mgIdx 23)) 2))
    (B.emitInit (grRegSlice tmp 0 15 B.le_ovf) (grRegSlice tmp 34 (0 + B.nInit + 1) B.le_init))

/-- Lifted departing-key scan call writing `FindDepOut` into `tmp[27..32]`. -/
private def MgBundle.findCode (B : MgBundle) {r : ℕ} (src : Fin 4 → Fin r)
    (tmp : Fin B.nScr → Fin r) : AddressSpace.Code physSig .exact r :=
  mgMap (B.emitFind (mgSrcFind src tmp) (grRegSlice tmp 27 (6 + B.nFind + 1) B.le_find))

/-- Phase A found branch: delete the departing key and conditionally push to overflow. -/
private def MgBundle.phaseAFound (B : MgBundle) {r : ℕ} (tmp : Fin B.nScr → Fin r) :
    AddressSpace.Code physSig .exact r :=
  .seq (mgMap (B.emitReh (mgSrcReh tmp (tmp (mgIdx 23)) (tmp (mgIdx 21)))
      (grRegSlice tmp 33 (1 + B.nReh) B.le_reh)))
    (.branch (.eq (tmp (mgIdx 32)) (tmp (mgIdx 22)))
      (B.emitPush (mgSrcPush tmp (tmp (mgIdx 31)) (tmp (mgIdx 30)) (tmp (mgIdx 33)))
        (grRegSlice tmp 34 (0 + B.nPush + 1) B.le_push))
      .skip)

/-- One guarded Phase A inner-loop iteration: scan and, if found, run `phaseAFound`. -/
private def MgBundle.phaseABody (B : MgBundle) {r : ℕ} (src : Fin 4 → Fin r)
    (tmp : Fin B.nScr → Fin r) : AddressSpace.Code physSig .exact r :=
  .seq (B.findCode src tmp) <|
  .branch (.eq (tmp (mgIdx 27)) (tmp (mgIdx 22))) (B.phaseAFound tmp) .skip

/-- Guarded trigger-insert push executed when `opMode = 1` and `rd = rX`. -/
private def MgBundle.trigCode (B : MgBundle) {r : ℕ} (src : Fin 4 → Fin r)
    (tmp : Fin B.nScr → Fin r) : AddressSpace.Code physSig .exact r :=
  .branch (.eq (src 0) (tmp (mgIdx 22)))
    (.branch (.eq (tmp (mgIdx 24)) (tmp (mgIdx 15)))
      (B.emitPush (mgSrcPush tmp (tmp (mgIdx 18)) (tmp (mgIdx 16)) (src 3))
        (grRegSlice tmp 34 (0 + B.nPush + 1) B.le_push))
      .skip)
    .skip

private abbrev MgBundle.phaseBIns (B : MgBundle) {r : ℕ} (tmp : Fin B.nScr → Fin r) : MgCode r :=
  mgMap (B.emitReh (mgSrcReh tmp (tmp (mgIdx 22)) (tmp (mgIdx 30)))
    (grRegSlice tmp 33 (1 + B.nReh) B.le_reh))

/-- One guarded Phase B inner-loop iteration: room-guarded pop and, if popped, insert. -/
private def MgBundle.phaseBBody (B : MgBundle) {r : ℕ} (tmp : Fin B.nScr → Fin r) :
    AddressSpace.Code physSig .exact r :=
  .seq (B.emitPop (mgSrcPop tmp) (grRegSlice tmp 27 (4 + B.nPop + 1) B.le_pop)) <|
  .branch (.eq (tmp (mgIdx 27)) (tmp (mgIdx 22))) (B.phaseBIns tmp) .skip

/-- Full Stage 3 `physSig` code: prologue followed by `2 ^ bridgeStepBits P` rounds. -/
private def MgBundle.emit (B : MgBundle) {r : ℕ} (src : Fin 4 → Fin r)
    (tmp : Fin B.nScr → Fin r) : AddressSpace.Code physSig .exact r :=
  .seq (B.prologue src tmp) <|
  forRangeCode (tmp (mgIdx 24)) (tmp (mgIdx 19)) (tmp (mgIdx 22)) <|
    .seq (forRangeCode (tmp (mgIdx 25)) (tmp (mgIdx 3)) (tmp (mgIdx 22))
      (forRangeCode (tmp (mgIdx 26)) (tmp (mgIdx 14)) (tmp (mgIdx 22)) (B.phaseABody src tmp))) <|
    .seq (B.trigCode src tmp)
      (forRangeCode (tmp (mgIdx 25)) (tmp (mgIdx 3)) (tmp (mgIdx 22))
        (forRangeCode (tmp (mgIdx 26)) (tmp (mgIdx 20)) (tmp (mgIdx 22)) (B.phaseBBody tmp)))

private theorem mg_disj_push {B : MgBundle} {r : ℕ} {tmp : Fin B.nScr → Fin r}
    (htmp : Function.Injective tmp) {rU rZ rV : Fin r}
    (hU : ∀ j, rU ≠ grRegSlice tmp 34 (0 + B.nPush + 1) B.le_push j)
    (hZ : ∀ j, rZ ≠ grRegSlice tmp 34 (0 + B.nPush + 1) B.le_push j)
    (hV : ∀ j, rV ≠ grRegSlice tmp 34 (0 + B.nPush + 1) B.le_push j) :
    ∀ i j, mgSrcPush tmp rU rZ rV i ≠ grRegSlice tmp 34 (0 + B.nPush + 1) B.le_push j := by
  intro i j
  dsimp only [mgSrcPush]
  split_ifs with h1 _ _
  · exact grNe_regSlice htmp B.le_push (show i.val < 34 by omega) j
  · exact hU j
  · exact hZ j
  · exact hV j

private theorem mg_disj_reh {B : MgBundle} {r : ℕ} {tmp : Fin B.nScr → Fin r}
    (htmp : Function.Injective tmp) {a b : Fin B.nScr} (ha : a.val < 33) (hb : b.val < 33) :
    ∀ i j, mgSrcReh tmp (tmp a) (tmp b) i ≠ grRegSlice tmp 33 (1 + B.nReh) B.le_reh j :=
  fun i j => match i with
    | ⟨0, _⟩ => grNe_regSlice htmp B.le_reh (show 22 < 33 by decide) j
    | ⟨1, _⟩ => grNe_regSlice htmp B.le_reh ha j
    | ⟨2, _⟩ => grNe_regSlice htmp B.le_reh (show 23 < 33 by decide) j
    | ⟨3, _⟩ => grNe_regSlice htmp B.le_reh (show 28 < 33 by decide) j
    | ⟨4, _⟩ => grNe_regSlice htmp B.le_reh (show 29 < 33 by decide) j
    | ⟨5, _⟩ => grNe_regSlice htmp B.le_reh (show 25 < 33 by decide) j
    | ⟨6, _⟩ => grNe_regSlice htmp B.le_reh hb j

private theorem mg_disj_find {B : MgBundle} {r : ℕ} {src : Fin 4 → Fin r}
    {tmp : Fin B.nScr → Fin r} (htmp : Function.Injective tmp) (hdisj : ∀ i j, src i ≠ tmp j) :
    ∀ i j, mgSrcFind src tmp i ≠ grRegSlice tmp 27 (6 + B.nFind + 1) B.le_find j :=
  fun i j => match i with
    | ⟨0, _⟩ => grNe_regSlice htmp B.le_find (show 25 < 27 by decide) j
    | ⟨1, _⟩ => grNe_regSlice htmp B.le_find (show 24 < 27 by decide) j
    | ⟨2, _⟩ => hdisj 0 _
    | ⟨3, _⟩ => grNe_regSlice htmp B.le_find (show 17 < 27 by decide) j
    | ⟨4, _⟩ => grNe_regSlice htmp B.le_find (show 16 < 27 by decide) j

private theorem mg_disj_pop {B : MgBundle} {r : ℕ} {tmp : Fin B.nScr → Fin r}
    (htmp : Function.Injective tmp) :
    ∀ i j, mgSrcPop tmp i ≠ grRegSlice tmp 27 (4 + B.nPop + 1) B.le_pop j := by
  intro i j
  dsimp only [mgSrcPop]
  split_ifs with h1
  · exact grNe_regSlice htmp B.le_pop (show i.val < 27 by omega) j
  · exact grNe_regSlice htmp B.le_pop (show 25 < 27 by decide) j

private theorem mg_disj_prep {B : MgBundle} {r : ℕ} {src : Fin 4 → Fin r}
    {tmp : Fin B.nScr → Fin r} (hdisj : ∀ i j, src i ≠ tmp j) :
    ∀ i j, mgSrcPrep src i ≠ grRegSlice tmp 15 (6 + B.nPrep + 1) B.le_prep j :=
  fun i _ => match i with | ⟨0, _⟩ => hdisj 1 _ | ⟨1, _⟩ => hdisj 2 _

/-- `MgBundle.emit` never reads the CPU word width. -/
private theorem MgBundle.not_readsWidth (B : MgBundle) {r : ℕ} {src : Fin 4 → Fin r}
    {tmp : Fin B.nScr → Fin r} (htmp : Function.Injective tmp) (hdisj : ∀ i j, src i ≠ tmp j) :
    ¬(B.emit src tmp).ReadsWidth := by
  have hpro : ¬(B.prologue src tmp).ReadsWidth := by
    dsimp only [MgBundle.prologue, mgMap]
    simp only [readsWidth_seq, readsWidth_mapPort, readsWidth_op, not_or]
    exact ⟨emitCfgWords_not_readsWidth _ _ _,
      (B.hPrep _ _ (slice_inj htmp B.le_prep) (mg_disj_prep hdisj)).1, id, id, id,
      (B.hInit (grRegSlice tmp 0 15 B.le_ovf) (grRegSlice tmp 34 (0 + B.nInit + 1) B.le_init)
        (slice_inj htmp B.le_init)
        (fun i j => grNe_regSlice htmp B.le_init (show 0 + i.val < 34 by omega) j)).1⟩
  have hpA : ¬(B.phaseABody src tmp).ReadsWidth := by
    dsimp only [MgBundle.phaseABody, MgBundle.findCode, MgBundle.phaseAFound, mgMap]
    simp only [readsWidth_seq, readsWidth_branch, readsWidth_mapPort, readsWidth_skip, not_or,
      not_false_eq_true, and_true]
    exact ⟨(B.hFind _ _ (slice_inj htmp B.le_find) (mg_disj_find htmp hdisj)).1,
      (B.hReh _ _ (slice_inj htmp B.le_reh)
        (mg_disj_reh htmp (show 23 < 33 by decide) (show 21 < 33 by decide))).1,
      (B.hPush _ _ (slice_inj htmp B.le_push) (mg_disj_push htmp
        (grNe_regSlice htmp B.le_push (show 31 < 34 by decide))
        (grNe_regSlice htmp B.le_push (show 30 < 34 by decide))
        (grNe_regSlice htmp B.le_push (show 33 < 34 by decide)))).1⟩
  have htr : ¬(B.trigCode src tmp).ReadsWidth := by
    dsimp only [MgBundle.trigCode]
    simp only [readsWidth_branch, readsWidth_skip, not_or, not_false_eq_true, and_true]
    exact (B.hPush _ _ (slice_inj htmp B.le_push) (mg_disj_push htmp
      (grNe_regSlice htmp B.le_push (show 18 < 34 by decide))
      (grNe_regSlice htmp B.le_push (show 16 < 34 by decide)) (fun _ => hdisj 3 _))).1
  have hpB : ¬(B.phaseBBody tmp).ReadsWidth := by
    dsimp only [MgBundle.phaseBBody, MgBundle.phaseBIns, mgMap]
    simp only [readsWidth_seq, readsWidth_branch, readsWidth_mapPort, readsWidth_skip, not_or,
      not_false_eq_true, and_true]
    exact ⟨(B.hPop _ _ (slice_inj htmp B.le_pop) (mg_disj_pop htmp)).1,
      (B.hReh _ _ (slice_inj htmp B.le_reh)
        (mg_disj_reh htmp (show 22 < 33 by decide) (show 30 < 33 by decide))).1⟩
  dsimp only [MgBundle.emit]
  refine mt (readsWidth_seq ..).mp (not_or.mpr ⟨hpro, forRangeCode_not_readsWidth _ _ _ ?_⟩)
  simp only [readsWidth_seq, not_or]
  exact ⟨forRangeCode_not_readsWidth _ _ _ (forRangeCode_not_readsWidth _ _ _ hpA), htr,
    forRangeCode_not_readsWidth _ _ _ (forRangeCode_not_readsWidth _ _ _ hpB)⟩

/-! ## Section 3: Register-Bank Invariant and Per-Step Proofs -/

section Exec

variable {U V n R p_min q_min p_max q_max r : ℕ}
  {h : ValidRegime U V n R p_min q_min p_max q_max}

private theorem mg_toOvf {w : ℕ} {x : MgData r} (hx : PhysRehashReady h w x)
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) : OvfStoreReady h w x.addressSpaces :=
  ⟨hU, hV, hx.core_width, (Nat.zero_add _).symm.trans_le hx.toCore.space_le, hx.core_wf,
    hx.cnt_width, hx.cnt_fr,
    ⟨hx.cnt_fr_fits, fun a =>
      Eq.mp (congrArg (Fits · _) hx.cnt_width) ((hx.bounded.2 .overflowCnt).mem_fits a)⟩,
    hx.slots_width, hx.slots_fr,
    ⟨hx.slots_fr_fits, fun a =>
      Eq.mp (congrArg (Fits · _) hx.slots_width) ((hx.bounded.2 .overflowSlots).mem_fits a)⟩⟩

/-- Canonical `base = 0` `OvfEnv` loaded into `tmp[0..14]`. -/
private abbrev mgOvfEnv (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) : OvfEnv :=
  ⟨(canonicalTreeLayout h w 0).fe, (canonicalSchedule h).delta 1⟩

/-- Canonical `PrepTrigOut` loaded into `tmp[15..20]`. -/
private noncomputable abbrev mgPrepOut (E : MgEnv h) : PrepTrigOut :=
  let P := canonicalSchedule h
  ⟨E.rX, (prim1ToRouterRight P E.pX).val, (E.c.st.seeds.nodeAt 1 (mgH1d h) E.c.x).val,
    (E.gAlt.nodeAt 1 (mgH1d h) E.c.x).val, 2 ^ bridgeStepBits P, 2 * P.delta 1⟩

/-- Fixed entry assumptions for one Stage 3 migration run. -/
private structure MgRun (B : MgBundle) (E : MgEnv h) (src : Fin 4 → Fin r)
    (tmp : Fin B.nScr → Fin r) (x₀ : AddressSpace.Data PhysPort r) : Prop where
  /-- Scratch register bank is injective. -/
  htmp : Function.Injective tmp
  /-- Source registers are disjoint from `tmp`. -/
  hdisj : ∀ i j, src i ≠ tmp j
  /-- Initial seven-port readiness. -/
  hx₀ : PhysRehashReady h E.c.w x₀
  /-- Initial `src` registers encode `GlobalRehashArgs`. -/
  hin : x₀.regs ∘ src = encode (⟨E.c.opMode, E.c.tag, E.c.idx, E.insVal⟩ : GlobalRehashArgs)

/-- Persistent Stage 3 frame and fixed-register invariant on `tmp[0..23]`. -/
private structure MgState (B : MgBundle) (E : MgEnv h) (tmp : Fin B.nScr → Fin r)
    (x₀ z : AddressSpace.Data PhysPort r) : Prop where
  /-- Cumulative seven-port frame from `x₀` to `z`. -/
  frame : PhysRehashFrame h E.c.w tmp x₀ z
  /-- `tmp[0..14]` holds `encOvfEnv (mgOvfEnv h E.c.w)`. -/
  ovf_r : ∀ i : Fin 15, z.regs (tmp (mgIdx i.val (by omega))) = encOvfEnv (mgOvfEnv h E.c.w) i
  /-- `tmp[15..20]` holds `encPrepTrigOut (mgPrepOut E)`. -/
  prep_r : ∀ i : Fin 6, z.regs (tmp (mgIdx (15 + i.val) (by omega))) =
    encPrepTrigOut (mgPrepOut E) i
  /-- `tmp[21]` holds constant `0`. -/
  r0 : z.regs (tmp (mgIdx 21)) = 0
  /-- `tmp[22]` holds constant `1`. -/
  r1 : z.regs (tmp (mgIdx 22)) = 1
  /-- `tmp[23]` holds constant `2`. -/
  r2 : z.regs (tmp (mgIdx 23)) = 2

/-- Shared postcondition of `mg_phaseA_found` and one Phase A inner-loop iteration. -/
private abbrev MgPhaseAPost (B : MgBundle) (E : MgEnv h) (tmp : Fin B.nScr → Fin r)
    (x₀ z : AddressSpace.Data PhysPort r) (rd k : ℕ)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) (w : AddressSpace.Data PhysPort r) : Prop :=
  MgState B E tmp x₀ w ∧
  (∀ a : Fin B.nScr, a.val ≤ 26 → w.regs (tmp a) = z.regs (tmp a)) ∧
  ∃ tree' ovf', MgForestRep E rd tree' ovf' w.addressSpaces ∧
    MgPhaseAInv E rd u₁.val tree' ovf' ∧
    (roundSlice (canonicalSchedule h) (bridgeStepBits (canonicalSchedule h)) E.θ
      (tree' u₁) rd).card ≤
      (canonicalSchedule h).delta 1 - (k + 1)

private theorem mg_keep_slice {B : MgBundle} {w off k : ℕ} {tmp : Fin B.nScr → Fin r}
    {z z' : MgData r} (htmp : Function.Injective tmp) (hle : off + k ≤ B.nScr)
    (hf : PhysRehashFrame h w (grRegSlice tmp off k hle) z z')
    {a : Fin B.nScr} (ha : a.val < off) : z'.regs (tmp a) = z.regs (tmp a) :=
  hf.regs_eq (tmp a) fun j => (grNe_regSlice htmp hle ha j).symm

private theorem MgState.of_slice {B : MgBundle} {E : MgEnv h} {tmp : Fin B.nScr → Fin r}
    {x₀ z z' : MgData r} {off k : ℕ} (hs : MgState B E tmp x₀ z)
    (htmp : Function.Injective tmp) (hle : off + k ≤ B.nScr) (h24 : 24 ≤ off)
    (hf : PhysRehashFrame h E.c.w (grRegSlice tmp off k hle) z z') : MgState B E tmp x₀ z' :=
  ⟨hs.frame.trans hf (fun _ => ⟨_, rfl⟩),
    fun i => (mg_keep_slice htmp hle hf (show i.val < off by omega)).trans (hs.ovf_r i),
    fun i => (mg_keep_slice htmp hle hf (show 15 + i.val < off by omega)).trans (hs.prep_r i),
    (mg_keep_slice htmp hle hf (show 21 < off by omega)).trans hs.r0,
    (mg_keep_slice htmp hle hf (show 22 < off by omega)).trans hs.r1,
    (mg_keep_slice htmp hle hf (show 23 < off by omega)).trans hs.r2⟩

/-- Updating `tmp[k]` (`24 ≤ k`) with a `w`-fitting value preserves `MgState`. -/
private theorem MgState.set_ge {B : MgBundle} {E : MgEnv h} {tmp : Fin B.nScr → Fin r}
    {x₀ z : AddressSpace.Data PhysPort r} {k : Fin B.nScr} {v : ℕ} (hs : MgState B E tmp x₀ z)
    (htmp : Function.Injective tmp) (h24 : 24 ≤ k.val) (hv : Fits E.c.w v) :
    MgState B E tmp x₀ (z.set (tmp k) v) := by
  have hk {a : Fin B.nScr} (ha : a.val < 24) : (z.set (tmp k) v).regs (tmp a) = z.regs (tmp a) :=
    grSet_regs_ne htmp (Nat.ne_of_lt (ha.trans_le h24))
  exact ⟨hs.frame.setReg k hv,
    fun i => (hk (show i.val < 24 by omega)).trans (hs.ovf_r i),
    fun i => (hk (show 15 + i.val < 24 by omega)).trans (hs.prep_r i),
    (hk (show 21 < 24 by decide)).trans hs.r0,
    (hk (show 22 < 24 by decide)).trans hs.r1,
    (hk (show 23 < 24 by decide)).trans hs.r2⟩

private theorem MgState.src_eq {B : MgBundle} {E : MgEnv h} {src : Fin 4 → Fin r}
    {tmp : Fin B.nScr → Fin r} {x₀ z : MgData r} (hr : MgRun B E src tmp x₀)
    (hs : MgState B E tmp x₀ z) (i : Fin 4) :
    z.regs (src i) = encGlobalRehashArgs ⟨E.c.opMode, E.c.tag, E.c.idx, E.insVal⟩ i :=
  (hs.frame.regs_eq (src i) fun j => (hr.hdisj i j).symm).trans (congrFun hr.hin i)

private theorem mg_enc_ovfEnv {w : ℕ} (i : Fin 15) :
    canonicalCfgWord h w (mgOvfSlots i) = encOvfEnv (mgOvfEnv h w) i :=
  let e := mgOvfEnv h w
  match i with
  | ⟨0, _⟩ => (encOvfEnv_coord_0 e).symm | ⟨1, _⟩ => (encOvfEnv_coord_1 e).symm
  | ⟨2, _⟩ => (encOvfEnv_coord_2 e).symm | ⟨3, _⟩ => (encOvfEnv_coord_3 e).symm
  | ⟨4, _⟩ => (encOvfEnv_coord_4 e).symm | ⟨5, _⟩ => (encOvfEnv_coord_5 e).symm
  | ⟨6, _⟩ => (encOvfEnv_coord_6 e).symm | ⟨7, _⟩ => (encOvfEnv_coord_7 e).symm
  | ⟨8, _⟩ => (encOvfEnv_coord_8 e).symm | ⟨9, _⟩ => (encOvfEnv_coord_9 e).symm
  | ⟨10, _⟩ => (encOvfEnv_coord_10 e).symm | ⟨11, _⟩ => (encOvfEnv_coord_11 e).symm
  | ⟨12, _⟩ => (encOvfEnv_coord_12 e).symm | ⟨13, _⟩ => (encOvfEnv_coord_13 e).symm
  | ⟨14, _⟩ => (encOvfEnv_coord_14 e).symm

private theorem mg_enc_push {B : MgBundle} {regs : Fin r → ℕ} {tmp : Fin B.nScr → Fin r}
    {env : OvfEnv} {rU rZ rV : Fin r} {u z v : ℕ}
    (he : ∀ i : Fin 15, regs (tmp (mgIdx i.val (by omega))) = encOvfEnv env i)
    (hu : regs rU = u) (hz : regs rZ = z) (hv : regs rV = v) :
    regs ∘ mgSrcPush tmp rU rZ rV = encode (⟨env, u, z, v⟩ : OvfPushArgs) := by
  funext i
  dsimp only [Function.comp_apply, mgSrcPush]
  split_ifs with h1 h2 h3
  · exact (he ⟨i.val, h1⟩).trans (encOvfPushArgs_env ⟨env, u, z, v⟩ ⟨i.val, h1⟩).symm
  · rw [show i = 15 from Fin.ext h2]
    exact hu.trans (encOvfPushArgs_coord_15 ⟨env, u, z, v⟩).symm
  · rw [show i = 16 from Fin.ext h3]
    exact hz.trans (encOvfPushArgs_coord_16 ⟨env, u, z, v⟩).symm
  · rw [show i = 17 from Fin.ext (show i.val = 17 by omega)]
    exact hv.trans (encOvfPushArgs_coord_17 ⟨env, u, z, v⟩).symm

private theorem mg_enc_pop {B : MgBundle} {regs : Fin r → ℕ} {tmp : Fin B.nScr → Fin r}
    {env : OvfEnv} {u : ℕ}
    (he : ∀ i : Fin 15, regs (tmp (mgIdx i.val (by omega))) = encOvfEnv env i)
    (hu : regs (tmp (mgIdx 25)) = u) :
    regs ∘ mgSrcPop tmp = encode (⟨env, u⟩ : OvfPopArgs) := by
  funext i
  dsimp only [Function.comp_apply, mgSrcPop]
  split_ifs with h1
  · exact (he ⟨i.val, h1⟩).trans (encOvfPopArgs_env ⟨env, u⟩ ⟨i.val, h1⟩).symm
  · rw [show i = 15 from Fin.ext (show i.val = 15 by omega)]
    exact hu.trans (encOvfPopArgs_coord_15 ⟨env, u⟩).symm

/-- Initial-frontier peak bound of `x₀`. -/
private abbrev mgPk (x₀ : AddressSpace.Data PhysPort r) : PhysPort → ℕ :=
  fun q => (x₀.addressSpaces q).frontier
/-- Step bound for `emitPrep`. -/
private abbrev mgTPrep (B : MgBundle) (P : TreeSchedule) : ℕ :=
  B.cPrep * (189 + bridgeEvalCost P + 2 * routerRoundCostBound P 0 P.cap)
/-- Step bound for `emitInit`. -/
private abbrev mgTInit (B : MgBundle) (P : TreeSchedule) : ℕ := B.cInit * (4 * P.numNodes 1 + 1)
/-- Step bound for `emitFind`. -/
private abbrev mgTFind (B : MgBundle) (P : TreeSchedule) : ℕ := B.cFind * (189 + scanRootCost P)
/-- Step bound for `emitPush`. -/
private abbrev mgTPush (B : MgBundle) (P : TreeSchedule) : ℕ := B.cPush * (46 * P.rootSlabSize + 57)
/-- Step bound for `emitPop`. -/
private abbrev mgTPop (B : MgBundle) (P : TreeSchedule) : ℕ := B.cPop * (36 * P.rootSlabSize + 19)
/-- Expected-step bound for `emitReh`. -/
private abbrev mgTReh (B : MgBundle) (q_min p_max : ℕ) (P : TreeSchedule) : ℕ :=
  B.cReh * (maxLevelStepCost q_min p_max + 1) * P.nFloor 1 ^ 2

private theorem mg_run_push {B : MgBundle} {E : MgEnv h} {src : Fin 4 → Fin r}
    {tmp : Fin B.nScr → Fin r} {x₀ z : MgData r} {rd : ℕ} {tree ovf}
    {rU rZ rV : Fin r} {v : Fin ((canonicalSchedule h).numNodes 1)}
    {p : (canonicalSchedule h).PrimId 1} {val : Fin (canonicalSchedule h).valBound}
    (hr : MgRun B E src tmp x₀) (hs : MgState B E tmp x₀ z)
    (hF : MgForestRep E rd tree ovf z.addressSpaces)
    (hdisj : ∀ i j, mgSrcPush tmp rU rZ rV i ≠ grRegSlice tmp 34 (0 + B.nPush + 1) B.le_push j)
    (hu : z.regs rU = v.val)
    (hz : z.regs rZ = (prim1ToRouterRight (canonicalSchedule h) p).val)
    (hv : z.regs rV = val.val)
    (hroom : (ovf v).length < 2 * (canonicalSchedule h).delta 1)
    (hsum : mgTot tree ovf + 1 ≤ (canonicalSchedule h).cap) :
    ∃ y : MgData r,
      CodeExecDist E.c.w (B.emitPush (mgSrcPush tmp rU rZ rV)
        (grRegSlice tmp 34 (0 + B.nPush + 1) B.le_push)) z (mgPk x₀)
        (mgTPush B (canonicalSchedule h) : ℝ≥0∞) (PMF.pure y) ∧
      MgState B E tmp x₀ y ∧
      (∀ a : Fin B.nScr, a.val < 34 → y.regs (tmp a) = z.regs (tmp a)) ∧
      MgForestRep E rd tree (Function.update ovf v (ovf v ++ [(p, val)])) y.addressSpaces := by
  have hz_rdy := hs.frame.toReady hr.hx₀
  obtain ⟨seeds, cnts, vals, hmeta, hs0, hpool, hovf, hroots⟩ := hF.body
  have hcap := mg_pool_cap_of_sum (fun u => (tree u).card) (fun u => (ovf u).length)
    (fun u => (hroots u).cnt_add) hovf.cnt_eq hsum
  obtain ⟨hpre, hst⟩ := pushBridgeOvf_storeTriple h
    (mg_toOvf hz_rdy E.c.u_fit.le E.c.v_fit.le) hpool hovf v p val hroom hcap
  obtain ⟨_, y, hex, hpf, _, hof, hpool', hovf'⟩ := runPhysStore B.hPush
    (slice_inj hr.htmp B.le_push) hdisj hz_rdy (mg_enc_push hs.ovf_r hu hz hv) hpre hst
    (fun _ _ hq => hq.1.other_ports) (fun _ _ hq => hq.1.core_tail)
  exact ⟨y, (of_codeExecPeak_eq hex fun q => (hs.frame.frontier_eq q).le).mono le_rfl,
    hs.of_slice hr.htmp B.le_push (by decide) hpf,
    fun _ ha => mg_keep_slice hr.htmp B.le_push hpf ha,
    mg_forest_of_pool hF.alt_eq hF.br_eq hmeta hs0 hroots hof hpool' hovf'
      (fun u => Function.update_of_ne (by
        have := u.isLt
        omega) _ _)
      (fun u => Function.update_of_ne (by
        have := u.isLt
        omega) _ _)⟩

private theorem mg_run_reh {B : MgBundle} {E : MgEnv h} {src : Fin 4 → Fin r}
    {tmp : Fin B.nScr → Fin r} {x₀ z : MgData r} {rd delExp : ℕ} {tree ovf}
    {aOp aVal : Fin B.nScr} {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    {A' : Finset ((canonicalSchedule h).PrimId 1)} {a : PrePassArgs}
    (hr : MgRun B E src tmp x₀) (hs : MgState B E tmp x₀ z)
    (hF : MgForestRep E rd tree ovf z.addressSpaces)
    (haOp : aOp.val < 33) (haVal : aVal.val < 33) (hlvl : a.lvl0 = 1)
    (hin : z.regs ∘ mgSrcReh tmp (tmp aOp) (tmp aVal) = encode a)
    (hbd : (canonicalSchedule h).nLow 1 - 2 * (canonicalSchedule h).delta 1 ≤ A'.card ∧
      A'.card ≤ (canonicalSchedule h).nHigh 1)
    (hsum : a.opMode = 1 → mgTot tree ovf + 1 ≤ (canonicalSchedule h).cap)
    (hmode : ∀ seeds, seeds.seed 0 (Nat.zero_le _) = E.c.st.seeds.seed 0 (Nat.zero_le _) →
      (∀ j (hj : j ≤ (canonicalSchedule h).depth) (v : Fin ((canonicalSchedule h).numNodes j)),
        (canonicalSchedule h).InSubtree 1 u₁ j v →
        (canonicalSchedule h).IsGoodNodeSeed j (seeds.seed j hj v)
          (seeds.primSetAt ((tree u₁).map (liftPrimOne E.c.st.seeds u₁)) j hj v)) →
      PrePassLvl1Mode h E.c.w seeds u₁ ((tree u₁).map (liftPrimOne E.c.st.seeds u₁))
        (A'.map (liftPrimOne E.c.st.seeds u₁)) (E.valOf rd u₁) (E.valOf rd u₁) a delExp) :
    ∃ μ : PMF (MgData r),
      CodeExecDist E.c.w (mgMap (B.emitReh (mgSrcReh tmp (tmp aOp) (tmp aVal))
        (grRegSlice tmp 33 (1 + B.nReh) B.le_reh))) z (mgPk x₀)
        (mgTReh B q_min p_max (canonicalSchedule h) : ℝ≥0∞) μ ∧
      ∀ y ∈ μ.support, MgState B E tmp x₀ y ∧
        (∀ b : Fin B.nScr, b.val < 33 → y.regs (tmp b) = z.regs (tmp b)) ∧
        y.regs (tmp (mgIdx 33)) = delExp ∧
        MgForestRep E rd (Function.update tree u₁ A') ovf y.addressSpaces := by
  have hz_rdy := hs.frame.toReady hr.hx₀
  obtain ⟨seeds, cnts, vals, hmeta, hs0, hpool, hovf, hroots⟩ := hF.body
  obtain ⟨st_u, sl_u, hsub, hsl, hsem⟩ := (hroots u₁).witness
  have hlen_old : (seeds.activeAt ((tree u₁).map (liftPrimOne E.c.st.seeds u₁)) 1
      (mgH1d h) u₁).card = (tree u₁).card := by
    rw [grActiveAt_one_map_lift hs0, Finset.card_map]
  have hlen_new : (seeds.activeAt (A'.map (liftPrimOne E.c.st.seeds u₁)) 1
      (mgH1d h) u₁).card = A'.card := by
    rw [grActiveAt_one_map_lift hs0, Finset.card_map]
  have ctx : RehashLvl1Ctx h E.c.w delExp E.c.scheme st_u cnts vals seeds u₁
      ((tree u₁).map (liftPrimOne E.c.st.seeds u₁)) (A'.map (liftPrimOne E.c.st.seeds u₁))
      sl_u (E.valOf rd u₁) (E.valOf rd u₁) a (z.addressSpaces .core).mem :=
    ⟨E.c.u_fit, E.c.v_fit, hlvl, hmeta.ready, hmeta.mm_rep, hmeta.choose_rep, hsub, hpool,
      hsem, hsl, (hroots u₁).cnt_add.trans hlen_old.symm, by
        dsimp only
        rwa [hlen_new],
      fun h1 => mg_pool_cap_of_sum (fun u => (tree u).card) (fun u => (ovf u).length)
        (fun u => (hroots u).cnt_add) hovf.cnt_eq (hsum h1),
      hmode seeds hs0 (hroots u₁).good⟩
  obtain ⟨μc, hexc, _, hsupc⟩ := (B.hReh _ _ (slice_inj hr.htmp B.le_reh)
    (mg_disj_reh hr.htmp haOp haVal)).2 (physToCore z) hz_rdy.toCore hin ctx
  obtain ⟨μ, hex, _, hsup⟩ := liftCoreDist (fun _ => ()) hz_rdy hexc
    (P := fun regs mem => regs (tmp (mgIdx 33)) = delExp ∧
      RehashLvl1Post h E.c.w a.opMode A'.card E.c.scheme seeds
        (A'.map (liftPrimOne E.c.st.seeds u₁)) u₁ (E.valOf rd u₁) cnts vals
        (z.addressSpaces .core).mem mem)
    fun zc hzc => by
      obtain ⟨hcf, hdv, hpost⟩ := hsupc zc hzc
      rw [hlen_new] at hpost
      exact ⟨hcf, hdv, hpost⟩
  exact ⟨μ, hex.mono_peak (fun q => (hs.frame.frontier_eq q).le), fun y hy => by
    obtain ⟨hpf, hnc, hdv, hpost⟩ := hsup y hy
    exact ⟨hs.of_slice hr.htmp B.le_reh (by decide) hpf,
      fun _ hb => mg_keep_slice hr.htmp B.le_reh hpf hb, hdv,
      mg_forest_of_rehash hF.alt_eq hF.br_eq hmeta hs0 hovf hroots hpost hnc⟩⟩

private noncomputable abbrev mgPrepOutAt (E : MgEnv h) (mem : ℕ → ℕ) : PrepTrigOut :=
  let P := canonicalSchedule h
  ⟨(bridgeRound P (bridgeStepBits P) (bridgeSeedOf h E.c.w mem) E.pX).val,
    (prim1ToRouterRight P E.pX).val,
    (E.c.st.seeds.nodeAt 1 (mgH1d h) E.c.x).val,
    ((replaceSeedRow E.c.st.seeds 0 (fun _ => altTopSeedOf h E.c.w mem)).nodeAt
      1 (mgH1d h) E.c.x).val,
    2 ^ bridgeStepBits P, 2 * P.delta 1⟩

private theorem mg_prologue_prep {B : MgBundle} {E : MgEnv h} {src : Fin 4 → Fin r}
    {tmp : Fin B.nScr → Fin r} {x₀ : MgData r} (hr : MgRun B E src tmp x₀)
    (hmr0 : TreeMemRep h E.c.w 0 E.c.scheme E.c.st E.c.padCard (x₀.addressSpaces .core).mem)
    (halt : altTopSeedOf h E.c.w (x₀.addressSpaces .core).mem = E.s0')
    (hbr : bridgeSeedOf h E.c.w (x₀.addressSpaces .core).mem = E.θ) :
    let P := canonicalSchedule h
    ∃ x₁ x₂ : MgData r,
      CodeExecDist E.c.w (mgMap (emitCfgWords 15 mgOvfSlots (grRegSlice tmp 0 15 B.le_ovf)))
        x₀ (mgPk x₀) ((30 : ℕ) : ℝ≥0∞) (PMF.pure x₁) ∧
      CodeExecDist E.c.w (mgMap (B.emitPrep (mgSrcPrep src)
        (grRegSlice tmp 15 (6 + B.nPrep + 1) B.le_prep)))
        x₁ (mgPk x₀)
        ((B.cPrep * (188 + bridgeEvalCost P + 2 * routerRoundCostBound P 0 P.cap + 1) : ℕ) : ℝ≥0∞)
        (PMF.pure x₂) ∧
      PhysRehashFrame h E.c.w tmp x₀ x₂ ∧
      (∀ i : Fin 15, x₂.regs (tmp (mgIdx i.val (by omega))) = encOvfEnv (mgOvfEnv h E.c.w) i) ∧
      (∀ i : Fin 6, x₂.regs (tmp (mgIdx (15 + i.val) (by omega))) =
        encPrepTrigOut (mgPrepOut E) i) ∧
      ModifiesStore (harvestFootprint ∅)
        (coreView h E.c.w 0 (x₀.addressSpaces .core).mem)
        (coreView h E.c.w 0 (x₂.addressSpaces .core).mem) := by
  intro P
  obtain ⟨x₁, hc1, hf1, has1, hout1⟩ := emitCfgWordsPhys_exec mgOvfSlots
    (grRegSlice tmp 0 15 B.le_ovf) hr.hx₀ E.c.u_fit.le E.c.v_fit.le
    (slice_inj hr.htmp B.le_ovf) (by decide)
  have hx1 := hf1.toReady hr.hx₀
  have hmr1 : TreeMemRep h E.c.w 0 E.c.scheme E.c.st E.c.padCard (x₁.addressSpaces .core).mem := by
    rwa [has1]
  obtain ⟨hpp, hps⟩ := prepTrigger_storeTriple E.c (s := (physToCore x₁).addressSpaces)
    hx1.cfg hx1.core_width hx1.toCore.space_le hx1.core_wf (SeedsAndDescReady.of_treeMemRep hmr1)
  let ga : GlobalRehashArgs := ⟨E.c.opMode, E.c.tag, E.c.idx, E.insVal⟩
  have hin_p : x₁.regs ∘ mgSrcPrep src = encode (⟨E.c.tag, E.c.idx⟩ : PrepTrigArgs) := funext fun
    | ⟨0, _⟩ => (hf1.regs_eq _ fun _ => (hr.hdisj 1 _).symm).trans ((congrFun hr.hin 1).trans
        ((encGlobalRehashArgs_coord_1 ga).trans (encPrepTrigArgs_coord_0 ⟨E.c.tag, E.c.idx⟩).symm))
    | ⟨1, _⟩ => (hf1.regs_eq _ fun _ => (hr.hdisj 2 _).symm).trans ((congrFun hr.hin 2).trans
        ((encGlobalRehashArgs_coord_2 ga).trans (encPrepTrigArgs_coord_1 ⟨E.c.tag, E.c.idx⟩).symm))
  obtain ⟨res, x₂, hc2, hf2, _, hout2, hres, hmod2⟩ := runCoreStorePhys B.hPrep
    (Q := fun (out : PrepTrigOut) mem => out = mgPrepOutAt E (x₁.addressSpaces .core).mem ∧
      ModifiesStore (harvestFootprint ∅)
        (coreView h E.c.w 0 (x₁.addressSpaces .core).mem) (coreView h E.c.w 0 mem))
    (slice_inj hr.htmp B.le_prep) (mg_disj_prep hr.hdisj) hx1 hin_p hpp hps
  rw [has1] at hres hmod2
  have hres' : res = mgPrepOut E := by
    dsimp only [mgPrepOutAt] at hres
    rw [hres, halt, hbr]
  exact ⟨x₁, x₂, of_codeExecPeak_eq hc1 (fun _ => le_rfl),
    of_codeExecPeak_eq hc2 (fun q => (hf1.frontier_eq q).le),
    ((PhysRehashFrame.refl tmp hr.hx₀.bounded).trans hf1 fun _ => ⟨_, rfl⟩).trans hf2
      fun _ => ⟨_, rfl⟩,
    fun i => (mg_keep_slice hr.htmp B.le_prep hf2 (show i.val < 15 by omega)).trans
      ((congrArg (fun a : Fin B.nScr => x₁.regs (tmp a)) (Fin.ext (Nat.zero_add i.val).symm)).trans
        ((hout1 i).trans (mg_enc_ovfEnv i))),
    fun i => (hout2 i).trans (congrArg (encPrepTrigOut · i) hres'), hmod2⟩

/-- Execute `MgBundle.prologue`, establishing `MgState` and the empty-overflow round-`0`
`MgForestRep`. -/
private theorem mg_prologue_exec {B : MgBundle} {E : MgEnv h} {src : Fin 4 → Fin r}
    {tmp : Fin B.nScr → Fin r} {x₀ : AddressSpace.Data PhysPort r} (hr : MgRun B E src tmp x₀)
    (hsr : TreeStoreRep h E.c.w E.c.scheme E.c.st E.c.padCard
      (coreView h E.c.w 0 (x₀.addressSpaces .core).mem))
    (halt : altTopSeedOf h E.c.w (x₀.addressSpaces .core).mem = E.s0')
    (hbr : bridgeSeedOf h E.c.w (x₀.addressSpaces .core).mem = E.θ) :
    let P := canonicalSchedule h
    ∃ y : AddressSpace.Data PhysPort r,
      CodeExecDist E.c.w (B.prologue src tmp) x₀ (mgPk x₀)
        ((33 + mgTPrep B P + mgTInit B P : ℕ) : ℝ≥0∞) (PMF.pure y) ∧
      MgState B E tmp x₀ y ∧ MgForestRep E 0 E.Ao (fun _ => []) y.addressSpaces := by
  intro P
  have hmr0 := (treeMemRep_iff_treeStoreRep h E.c.u_fit.le (le_refl (0 + totalSpaceWords h E.c.w))
    E.c.scheme E.c.st (x₀.addressSpaces .core).mem).mpr hsr
  obtain ⟨x₁, x₂, hd1, hd2, hfr2, hov2, hpr2, hmod2⟩ := mg_prologue_prep hr hmr0 halt hbr
  have ⟨hf_1, hf_2⟩ := And.intro (grFits_le_three E.c (by decide : 1 ≤ 3))
    (grFits_le_three E.c (by decide : 2 ≤ 3))
  let x₅ := ((x₂.set (tmp (mgIdx 21)) 0).set (tmp (mgIdx 22)) 1).set (tmp (mgIdx 23)) 2
  have hk3 {a : Fin B.nScr} (ha : a.val < 21) : x₅.regs (tmp a) = x₂.regs (tmp a) :=
    (grSet_regs_ne hr.htmp (show a.val ≠ 23 by omega)).trans
      ((grSet_regs_ne hr.htmp (show a.val ≠ 22 by omega)).trans
        (grSet_regs_ne hr.htmp (show a.val ≠ 21 by omega)))
  have hs5 : MgState B E tmp x₀ x₅ :=
    ⟨((hfr2.setReg (mgIdx 21) (fits_zero _)).setReg (mgIdx 22) hf_1).setReg (mgIdx 23) hf_2,
      fun i => (hk3 (show i.val < 21 by omega)).trans (hov2 i),
      fun i => (hk3 (show 15 + i.val < 21 by omega)).trans (hpr2 i),
      (grSet_regs_ne hr.htmp (show 21 ≠ 23 by decide)).trans
        ((grSet_regs_ne hr.htmp (show 21 ≠ 22 by decide)).trans
          (by rw [AddressSpace.Data.set_regs, Function.update_self])),
      (grSet_regs_ne hr.htmp (show 22 ≠ 23 by decide)).trans
        (by rw [AddressSpace.Data.set_regs, Function.update_self]),
      by rw [AddressSpace.Data.set_regs, Function.update_self]⟩
  have hmr2 : TreeMemRep h E.c.w 0 E.c.scheme E.c.st E.c.padCard (x₂.addressSpaces .core).mem :=
    (treeMemRep_of_coreModifies E.c.u_fit.le hmr0 hmod2 Set.notMem_empty Set.notMem_empty
      fun rg _ hi => by
        cases rg with
        | scratch | items => exact Set.mem_ofPred_eq.mpr (by decide)
        | _ => exact absurd hi (Set.notMem_empty _)).1
  have hsr2 := (treeMemRep_iff_treeStoreRep h E.c.u_fit.le (le_refl (0 + totalSpaceWords h E.c.w))
    E.c.scheme E.c.st (x₂.addressSpaces .core).mem).mp hmr2
  obtain ⟨cnts, vals, _, hemp2, _⟩ := hsr2.forest
  have hx5 := hs5.frame.toReady hr.hx₀
  have hov5 := mg_toOvf hx5 E.c.u_fit.le E.c.v_fit.le
  obtain ⟨hip, his⟩ := initBridgeOvf_storeTriple h (vals := vals) E.c.u_fit.le hov5.cnt_width
    hov5.cnt_fr hov5.cnt_wf hemp2
  have hin6 : x₅.regs ∘ grRegSlice tmp 0 15 B.le_ovf = encode (mgOvfEnv h E.c.w) :=
    funext fun i => (congrArg (fun a : Fin B.nScr => x₅.regs (tmp a))
      (Fin.ext (Nat.zero_add i.val))).trans (hs5.ovf_r i)
  obtain ⟨_, y, hc6, hf6, _, hoth6, _, hovf6⟩ := runPhysStore
    (src := grRegSlice tmp 0 15 B.le_ovf) (tmp := grRegSlice tmp 34 (0 + B.nInit + 1) B.le_init)
    B.hInit (slice_inj hr.htmp B.le_init)
    (fun i j => grNe_regSlice hr.htmp B.le_init (show 0 + i.val < 34 by omega) j)
    hx5 hin6 hip his (fun _ _ hq q _ h2 _ => hq.1 q h2)
    (fun _ _ hq idx _ _ =>
      congrFun (congrArg Cslib.WordRAM.AddressSpace.mem (hq.1 .core (by decide))) idx)
  have hco6 : y.addressSpaces .core = x₂.addressSpaces .core := hoth6 .core (by decide)
  have hpk2 : ∀ q, (x₂.addressSpaces q).frontier ≤ mgPk x₀ q := fun q => (hfr2.frontier_eq q).le
  have hd := seq_pure_nat hd1 <| seq_pure_nat hd2 <|
    seq_pure_nat (const_nat (tmp (mgIdx 21)) (fits_zero _) hpk2) <|
    seq_pure_nat (const_nat (tmp (mgIdx 22)) hf_1 hpk2) <|
    seq_pure_nat (const_nat (tmp (mgIdx 23)) hf_2 hpk2) (of_codeExecPeak_eq hc6 hpk2)
  refine ⟨y, hd.mono (Nat.cast_le.mpr (le_of_eq (by
      dsimp only [mgTPrep, mgTInit, P]
      ring))),
    hs5.of_slice hr.htmp B.le_init (by decide) hf6,
    mg_forest_init E (by rwa [hco6]) hovf6 ?_ ?_⟩
  · rw [hco6]
    exact (extractAltTop_eq_of_coreModifies h E.c.u_fit.le hmod2 Set.notMem_empty).trans halt
  · rw [hco6]
    exact (extractBridgeSeed_eq_of_coreModifies h E.c.u_fit.le hmod2 Set.notMem_empty).trans hbr

private abbrev MgBundle.phaseAPush (B : MgBundle) (tmp : Fin B.nScr → Fin r) : MgCode r :=
  B.emitPush (mgSrcPush tmp (tmp (mgIdx 31)) (tmp (mgIdx 30)) (tmp (mgIdx 33)))
    (grRegSlice tmp 34 (0 + B.nPush + 1) B.le_push)

/-- Execute `MgBundle.phaseAFound` after `findDeparting` locates a round-`rd` key `p ∈ tree u₁`. -/
private theorem mg_phaseA_found {B : MgBundle} {E : MgEnv h} {src : Fin 4 → Fin r}
    {tmp : Fin B.nScr → Fin r} {x₀ z : AddressSpace.Data PhysPort r} {rd k : ℕ} {tree ovf}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)} {p : (canonicalSchedule h).PrimId 1}
    (hr : MgRun B E src tmp x₀) (hs : MgState B E tmp x₀ z)
    (hrd : rd < 2 ^ bridgeStepBits (canonicalSchedule h))
    (hF : MgForestRep E rd tree ovf z.addressSpaces)
    (hI : MgPhaseAInv E rd u₁.val tree ovf)
    (hpt : p ∈ tree u₁) (hbr : E.br p = rd)
    (hdep : (roundSlice (canonicalSchedule h) (bridgeStepBits (canonicalSchedule h)) E.θ
      (tree u₁) rd).card ≤
      (canonicalSchedule h).delta 1 - k)
    (hru : z.regs (tmp (mgIdx 25)) = u₁.val)
    (hout : ∀ i : Fin 6, z.regs (tmp (mgIdx (27 + i.val) (by omega))) =
      encFindDepOut ⟨1, primXL p, primXR p, (prim1ToRouterRight (canonicalSchedule h) p).val,
        (E.gAlt.nodeAt 1 (mgH1d h) (liftPrimOne E.c.st.seeds u₁ p)).val,
        if E.c.opMode = 2 ∧ u₁.val = (E.c.st.seeds.nodeAt 1 (mgH1d h) E.c.x).val ∧
          (prim1ToRouterRight (canonicalSchedule h) p).val =
            (prim1ToRouterRight (canonicalSchedule h) E.pX).val then 0 else 1⟩ i) :
    let P := canonicalSchedule h
    ∃ μ : PMF (AddressSpace.Data PhysPort r),
      CodeExecDist E.c.w (B.phaseAFound tmp) z (mgPk x₀)
        ((mgTReh B q_min p_max P + (mgTPush B P + 2) : ℕ) : ℝ≥0∞) μ ∧
      ∀ w ∈ μ.support, MgPhaseAPost B E tmp x₀ z rd k u₁ w := by
  intro P
  let y := liftPrimOne E.c.st.seeds u₁ p
  let tree' := Function.update tree u₁ ((tree u₁).erase p)
  have hdep' : (roundSlice P (bridgeStepBits P) E.θ (tree' u₁) rd).card ≤
      P.delta 1 - (k + 1) := by
    dsimp only [tree', roundSlice, P] at hdep ⊢
    rw [Function.update_self, Finset.filter_erase,
      Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hpt, hbr⟩)]
    omega
  obtain ⟨μ₁, hreh, hsup₁⟩ := mg_run_reh (a := ⟨1, 2, 2, primXL p, primXR p, u₁.val, 0⟩)
    (delExp := (E.tV rd u₁ p).val) (A' := (tree u₁).erase p) hr hs hF
    (show 23 < 33 by decide) (show 21 < 33 by decide) rfl
    (grEncPrePassArgs_eq hs.r1 hs.r2 hs.r2 ((hout 1).trans (encFindDepOut_coord_1 _))
      ((hout 2).trans (encFindDepOut_coord_2 _)) hru hs.r0)
    (mg_phaseA_erase_bd hrd hI hbr) (fun h1 => absurd h1 (show (2 : ℕ) ≠ 1 by decide))
    (fun _ hs0 hgood => mg_del_mode E hpt hs0 hgood)
  obtain ⟨μ, hex, _, hQ⟩ := seq_const_exists_law (b₂ := mgTPush B P + 2)
    (c₂ := .branch (.eq (tmp (mgIdx 32)) (tmp (mgIdx 22))) (B.phaseAPush tmp) .skip)
    (Function.const _ ()) (fun _ => PMF.pure ()) (Q := MgPhaseAPost B E tmp x₀ z rd k u₁)
    hreh fun z₁ hz₁ => by
      obtain ⟨hs₁, hk₁, hdv, hF₁⟩ := hsup₁ z₁ hz₁
      have hdp : z₁.regs (tmp (mgIdx 32)) = if E.c.opMode = 2 ∧ y = E.c.x then 0 else 1 :=
        ((hk₁ (mgIdx 32) (show 32 < 33 by decide)).trans
          ((hout 5).trans (encFindDepOut_coord_5 _))).trans (if_congr (mg_cond_iff E u₁ p) rfl rfl)
      obtain ⟨μ₂, hb, hs₂⟩ := CodeExecDist.branch_skip_exists (T := (mgTPush B P : ℝ≥0∞))
        (cond := .eq (tmp (mgIdx 32)) (tmp (mgIdx 22))) (pos := B.phaseAPush tmp)
        (Q := MgPhaseAPost B E tmp x₀ z rd k u₁) (fun q => (hs₁.frame.frontier_eq q).le)
        (fun hpos => by
          have hns : ¬(E.c.opMode = 2 ∧ y = E.c.x) := fun hc => by
            have he : z₁.regs (tmp (mgIdx 32)) = z₁.regs (tmp (mgIdx 22)) := hpos
            rw [hdp, ite_eq_left hc, hs₁.r1] at he
            exact Nat.zero_ne_one he
          have hsum : mgTot (Function.update tree u₁ ((tree u₁).erase p)) ovf + 1 ≤ P.cap := by
            have ht := mg_tot_upd_tree tree ovf u₁ ((tree u₁).erase p)
            have hce := Finset.card_erase_add_one hpt
            have hle : mgTot tree ovf ≤ P.cap := hI.tot_le.trans (mg_budget_le_cap E rd)
            omega
          obtain ⟨z₂, hpu, hs₂, hk₂, hF₂⟩ := mg_run_push (v := E.gAlt.nodeAt 1 (mgH1d h) y)
            (p := p) (val := E.tV rd u₁ p) hr hs₁ hF₁
            (mg_disj_push hr.htmp (grNe_regSlice hr.htmp B.le_push (show 31 < 34 by decide))
              (grNe_regSlice hr.htmp B.le_push (show 30 < 34 by decide))
              (grNe_regSlice hr.htmp B.le_push (show 33 < 34 by decide)))
            ((hk₁ (mgIdx 31) (show 31 < 33 by decide)).trans
              ((hout 4).trans (encFindDepOut_coord_4 _)))
            ((hk₁ (mgIdx 30) (show 30 < 33 by decide)).trans
              ((hout 3).trans (encFindDepOut_coord_3 _)))
            hdv (mg_phaseA_ovf_room hrd hI _) hsum
          exact ⟨PMF.pure z₂, hpu, fun w hw => by
            rw [(PMF.mem_support_pure_iff _ _).mp hw]
            exact ⟨hs₂, fun a ha => (hk₂ a (by omega)).trans (hk₁ a (by omega)),
              tree', _, hF₂, mg_phaseA_step_push hrd hI hpt hbr hns, hdep'⟩⟩)
        (fun hneg => by
          have hc : E.c.opMode = 2 ∧ y = E.c.x := Classical.byContradiction fun hns =>
            hneg (show z₁.regs (tmp (mgIdx 32)) = z₁.regs (tmp (mgIdx 22)) by
              rw [hdp, ite_eq_right hns, hs₁.r1])
          exact ⟨hs₁, fun a ha => hk₁ a (by omega),
            tree', ovf, hF₁, mg_phaseA_step_skip hrd hI hbr hc.1 hc.2, hdep'⟩)
      exact ⟨μ₂, hb.mono (le_of_eq (by
          rw [Nat.cast_add, (Nat.cast_ofNat : ((2 : ℕ) : ℝ≥0∞) = 2)])), PMF.map_const μ₂ (), hs₂⟩
  exact ⟨μ, hex, hQ⟩

/-- Execute `MgBundle.findCode` on root `u₁` in round `rd`, preserving `MgForestRep`. -/
private theorem mg_run_find {B : MgBundle} {E : MgEnv h} {src : Fin 4 → Fin r}
    {tmp : Fin B.nScr → Fin r} {x₀ z : AddressSpace.Data PhysPort r} {rd : ℕ} {tree ovf}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    (hr : MgRun B E src tmp x₀) (hs : MgState B E tmp x₀ z)
    (hF : MgForestRep E rd tree ovf z.addressSpaces)
    (hhi : (tree u₁).card ≤ (canonicalSchedule h).nHigh 1)
    (hrr : z.regs (tmp (mgIdx 24)) = rd) (hru : z.regs (tmp (mgIdx 25)) = u₁.val) :
    let P := canonicalSchedule h
    let Su := (tree u₁).map (liftPrimOne E.c.st.seeds u₁)
    let a : FindDepArgs := ⟨u₁.val, rd, E.c.opMode,
      (E.c.st.seeds.nodeAt 1 (mgH1d h) E.c.x).val, (prim1ToRouterRight P E.pX).val⟩
    ∃ (out : FindDepOut) (z₁ : AddressSpace.Data PhysPort r) (seeds : P.SeedAssignment),
      CodeExecDist E.c.w (B.findCode src tmp) z (mgPk x₀)
        ((B.cFind * (188 + scanRootCost P + 1) : ℕ) : ℝ≥0∞) (PMF.pure z₁) ∧
      MgState B E tmp x₀ z₁ ∧
      (∀ b : Fin B.nScr, b.val ≤ 26 → z₁.regs (tmp b) = z.regs (tmp b)) ∧
      MgForestRep E rd tree ovf z₁.addressSpaces ∧
      (∀ i : Fin 6, z₁.regs (tmp (mgIdx (27 + i.val) (by omega))) = encFindDepOut out i) ∧
      seeds.seed 0 (Nat.zero_le _) = E.c.st.seeds.seed 0 (Nat.zero_le _) ∧
      FindDepOutOk P seeds E.gAlt E.θ u₁ Su a out := by
  intro P Su a
  have hz_rdy := hs.frame.toReady hr.hx₀
  obtain ⟨seeds, cnts, vals, hmeta, hs0, hpool, _, hroots⟩ := hF.body
  obtain ⟨st_u, sl_u, hsub, hsl, hsem⟩ := (hroots u₁).witness
  have hctx : FindDepCtx E.c seeds u₁ Su st_u sl_u (E.valOf rd u₁) cnts vals
      (z.addressSpaces .core).mem :=
    ⟨hmeta.ready, hmeta.mm_rep, hmeta.choose_rep, hsub, hpool, hsem, hsl, by
      rw [grActiveAt_one_map_lift hs0, Finset.card_map]
      exact hhi⟩
  obtain ⟨hfp, hfs⟩ := findDeparting_storeTriple (a := a) (s := (physToCore z).addressSpaces)
    rfl hz_rdy.cfg hz_rdy.core_width hz_rdy.toCore.space_le hz_rdy.core_wf hctx
  have hin : z.regs ∘ mgSrcFind src tmp = encode a := funext fun
    | ⟨0, _⟩ => hru.trans (encFindDepArgs_coord_0 a).symm
    | ⟨1, _⟩ => hrr.trans (encFindDepArgs_coord_1 a).symm
    | ⟨2, _⟩ => ((hs.src_eq hr 0).trans (encGlobalRehashArgs_coord_0 _)).trans
        (encFindDepArgs_coord_2 a).symm
    | ⟨3, _⟩ => ((hs.prep_r 2).trans (encPrepTrigOut_coord_2 _)).trans
        (encFindDepArgs_coord_3 a).symm
    | ⟨4, _⟩ => ((hs.prep_r 1).trans (encPrepTrigOut_coord_1 _)).trans
        (encFindDepArgs_coord_4 a).symm
  obtain ⟨out, z₁, hcf, hpf, hnc, hout, hmod, hok⟩ := runCoreStorePhys B.hFind
    (Q := fun (out : FindDepOut) mem =>
      ModifiesStore (harvestFootprint ∅)
        (coreView h E.c.w 0 (z.addressSpaces .core).mem) (coreView h E.c.w 0 mem) ∧
      FindDepOutOk P seeds
        (replaceSeedRow E.c.st.seeds 0 (fun _ => altTopSeedOf h E.c.w (z.addressSpaces .core).mem))
        (bridgeSeedOf h E.c.w (z.addressSpaces .core).mem) u₁ Su a out)
    (slice_inj hr.htmp B.le_find) (mg_disj_find hr.htmp hr.hdisj) hz_rdy hin hfp hfs
  have hs₁ := hs.of_slice hr.htmp B.le_find (by decide) hpf
  rw [hF.alt_eq, hF.br_eq] at hok
  exact ⟨out, z₁, seeds, of_codeExecPeak_eq hcf (fun q => (hs.frame.frontier_eq q).le), hs₁,
    fun _ hb => mg_keep_slice hr.htmp B.le_find hpf (Nat.lt_succ_of_le hb),
    mg_forest_of_harvest hF hmod hnc,
    hout, hs0, hok⟩

/-- Execute `MgBundle.trigCode`, advancing from Phase A of round `rd` to Phase B of `rd + 1`. -/
private theorem mg_trig_exec {B : MgBundle} {E : MgEnv h} {src : Fin 4 → Fin r}
    {tmp : Fin B.nScr → Fin r} {x₀ z : AddressSpace.Data PhysPort r} {rd : ℕ} {tree ovf}
    (hr : MgRun B E src tmp x₀) (hs : MgState B E tmp x₀ z)
    (hrd : rd < 2 ^ bridgeStepBits (canonicalSchedule h))
    (hF : MgForestRep E rd tree ovf z.addressSpaces)
    (hI : MgPhaseAInv E rd ((canonicalSchedule h).numNodes 1) tree ovf)
    (hrr : z.regs (tmp (mgIdx 24)) = rd) :
    ∃ μ : PMF (AddressSpace.Data PhysPort r),
      CodeExecDist E.c.w (B.trigCode src tmp) z (mgPk x₀)
        ((mgTPush B (canonicalSchedule h) + 4 : ℕ) : ℝ≥0∞) μ ∧
      ∀ w ∈ μ.support, MgState B E tmp x₀ w ∧ w.regs (tmp (mgIdx 24)) = rd ∧
        ∃ ovf', MgForestRep E (rd + 1) tree ovf' w.addressSpaces ∧
          MgPhaseBInv E (rd + 1) 0 tree ovf' := by
  have hF' := mg_forest_next_rd hF (fun u => hI.dep_done u u.isLt)
  have hop_r : z.regs (src 0) = E.c.opMode :=
    (hs.src_eq hr 0).trans (encGlobalRehashArgs_coord_0 _)
  have hrX_r : z.regs (tmp (mgIdx 15)) = E.rX :=
    (hs.prep_r 0).trans (encPrepTrigOut_coord_0 _)
  have hpk : ∀ q, (z.addressSpaces q).frontier ≤ mgPk x₀ q := fun q => (hs.frame.frontier_eq q).le
  have hc2 (a : ℕ) : ((a + 2 : ℕ) : ℝ≥0∞) = (a : ℝ≥0∞) + 2 := by
    rw [Nat.cast_add, (Nat.cast_ofNat : ((2 : ℕ) : ℝ≥0∞) = 2)]
  rw [show ((mgTPush B (canonicalSchedule h) + 4 : ℕ) : ℝ≥0∞) =
      ((mgTPush B (canonicalSchedule h) + 2 : ℕ) : ℝ≥0∞) + 2 from hc2 _]
  refine CodeExecDist.branch_skip_exists hpk (fun h1 => ?_)
    (fun h1 => ⟨hs, hrr, ovf, hF', mg_phaseA_trig_skip hI fun ⟨hop, _⟩ =>
      h1 (show z.regs (src 0) = z.regs (tmp (mgIdx 22)) by rw [hop_r, hop, hs.r1])⟩)
  have hop : E.c.opMode = 1 := hop_r.symm.trans (Eq.trans h1 hs.r1)
  rw [hc2]
  refine CodeExecDist.branch_skip_exists hpk (fun h2 => ?_)
    (fun h2 => ⟨hs, hrr, ovf, hF', mg_phaseA_trig_skip hI fun ⟨_, hre⟩ =>
      h2 (show z.regs (tmp (mgIdx 24)) = z.regs (tmp (mgIdx 15)) by rw [hrr, hre, hrX_r])⟩)
  have hre : rd = E.rX := hrr.symm.trans (Eq.trans h2 hrX_r)
  obtain ⟨hsum, hI'⟩ := mg_phaseA_trig_push hI hop hre
  obtain ⟨_, hd_eq⟩ := E.hd'.ins_eq hop
  have hvx : (E.vD' E.c.x).val = E.insVal := by
    dsimp only [MgEnv.vD']
    rw [hd_eq, Function.update_self, Option.getD_some]
  obtain ⟨y, hpu, hsy, hky, hFy⟩ := mg_run_push (v := E.gAlt.nodeAt 1 (mgH1d h) E.c.x)
    (p := E.pX) (val := E.vD' E.c.x) hr hs hF'
    (mg_disj_push hr.htmp (grNe_regSlice hr.htmp B.le_push (show 18 < 34 by decide))
      (grNe_regSlice hr.htmp B.le_push (show 16 < 34 by decide)) (fun _ => hr.hdisj 3 _))
    ((hs.prep_r 3).trans (encPrepTrigOut_coord_3 _))
    ((hs.prep_r 1).trans (encPrepTrigOut_coord_1 _))
    (((hs.src_eq hr 3).trans (encGlobalRehashArgs_coord_3 _)).trans hvx.symm)
    (mg_phaseA_ovf_room hrd hI _) hsum
  exact ⟨PMF.pure y, hpu, fun w hw => by
    rw [(PMF.mem_support_pure_iff _ _).mp hw]
    exact ⟨hsy, (hky (mgIdx 24) (show 24 < 34 by decide)).trans hrr, _, hFy, hI'⟩⟩

private theorem mg_phaseB_popped {B : MgBundle} {E : MgEnv h} {src : Fin 4 → Fin r}
    {tmp : Fin B.nScr → Fin r} {x₀ z₁ : MgData r} {rd k : ℕ} {tree ovf}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    (hr : MgRun B E src tmp x₀) (hs₁ : MgState B E tmp x₀ z₁)
    (hI : MgPhaseBInv E rd u₁.val tree ovf)
    (hF₁ : MgForestRep E rd tree (Function.update ovf u₁ (ovf u₁).dropLast) z₁.addressSpaces)
    (hne : ovf u₁ ≠ []) (hlt : (tree u₁).card < (canonicalSchedule h).nHigh 1)
    (hr0 : (ovf u₁).length ≤ 2 * (canonicalSchedule h).delta 1 - k)
    (hru : z₁.regs (tmp (mgIdx 25)) = u₁.val)
    (hout : ∀ i : Fin 4, z₁.regs (tmp (mgIdx (27 + i.val) (by omega))) =
      encOvfPopOut ⟨1, primXL ((ovf u₁).getLast hne).1, primXR ((ovf u₁).getLast hne).1,
        ((ovf u₁).getLast hne).2.val⟩ i) :
    let P := canonicalSchedule h
    ∃ μ : PMF (MgData r),
      CodeExecDist E.c.w (B.phaseBIns tmp) z₁ (mgPk x₀) (mgTReh B q_min p_max P : ℝ≥0∞) μ ∧
      ∀ w ∈ μ.support, MgState B E tmp x₀ w ∧
        (∀ b : Fin B.nScr, b.val ≤ 26 → w.regs (tmp b) = z₁.regs (tmp b)) ∧
        ∃ tree' ovf', MgForestRep E rd tree' ovf' w.addressSpaces ∧
          MgPhaseBInv E rd u₁.val tree' ovf' ∧
          ((ovf' u₁).length ≤ 2 * P.delta 1 - (k + 1) ∨ (tree' u₁).card = P.nHigh 1) := by
  intro P
  let pv := (ovf u₁).getLast hne
  obtain ⟨hpv_nt, hpv_val, hsum, hI'⟩ := mg_phaseB_step_pop hI hne hlt
  have hci : (insert pv.1 (tree u₁)).card = (tree u₁).card + 1 :=
    Finset.card_insert_of_notMem hpv_nt
  have hrem' : (ovf u₁).dropLast.length ≤ 2 * P.delta 1 - (k + 1) := by
    rw [List.length_dropLast]
    dsimp only [P]
    omega
  obtain ⟨μ', hex', hs'⟩ := mg_run_reh
    (a := ⟨1, 1, 2, primXL pv.1, primXR pv.1, u₁.val, pv.2.val⟩) (delExp := 0)
    (A' := insert pv.1 (tree u₁)) hr hs₁ hF₁
    (show 22 < 33 by decide) (show 30 < 33 by decide) rfl
    (grEncPrePassArgs_eq hs₁.r1 hs₁.r1 hs₁.r2
      ((hout 1).trans (encOvfPopOut_coord_1 _))
      ((hout 2).trans (encOvfPopOut_coord_2 _)) hru
      ((hout 3).trans (encOvfPopOut_coord_3 _)))
    ⟨(hI.tree_bd u₁).1.trans (by omega), by omega⟩ (fun _ => hsum)
    (fun _ hsd _ => mg_ins_mode E hpv_nt hpv_val hsd)
  exact ⟨μ', hex', fun w hw => by
    obtain ⟨hsw, hkw, _, hFw⟩ := hs' w hw
    exact ⟨hsw, fun b hb => hkw b (by omega), _, _, hFw, hI',
      Or.inl (by rwa [Function.update_self])⟩⟩

/-- Execute one guarded Phase B inner-loop iteration `MgBundle.phaseBBody` on root `u₁`. -/
private theorem mg_phaseBBody_exec {B : MgBundle} {E : MgEnv h} {src : Fin 4 → Fin r}
    {tmp : Fin B.nScr → Fin r} {x₀ z : AddressSpace.Data PhysPort r} {rd k : ℕ} {tree ovf}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    (hr : MgRun B E src tmp x₀) (hs : MgState B E tmp x₀ z)
    (hF : MgForestRep E rd tree ovf z.addressSpaces)
    (hI : MgPhaseBInv E rd u₁.val tree ovf)
    (hrem : (ovf u₁).length ≤ 2 * (canonicalSchedule h).delta 1 - k ∨
      (tree u₁).card = (canonicalSchedule h).nHigh 1)
    (hru : z.regs (tmp (mgIdx 25)) = u₁.val) :
    let P := canonicalSchedule h
    ∃ μ : PMF (AddressSpace.Data PhysPort r),
      CodeExecDist E.c.w (B.phaseBBody tmp) z (mgPk x₀)
        ((mgTPop B P + mgTReh B q_min p_max P + 2 : ℕ) : ℝ≥0∞) μ ∧
      ∀ w ∈ μ.support, MgState B E tmp x₀ w ∧
        (∀ a : Fin B.nScr, a.val ≤ 26 → w.regs (tmp a) = z.regs (tmp a)) ∧
        ∃ tree' ovf', MgForestRep E rd tree' ovf' w.addressSpaces ∧
          MgPhaseBInv E rd u₁.val tree' ovf' ∧
          ((ovf' u₁).length ≤ 2 * P.delta 1 - (k + 1) ∨ (tree' u₁).card = P.nHigh 1) := by
  intro P
  have hz_rdy := hs.frame.toReady hr.hx₀
  obtain ⟨seeds, cnts, vals, hmeta, hs0, hpool, hovf, hroots⟩ := hF.body
  obtain ⟨_, _, hsub, _, _⟩ := (hroots u₁).witness
  have ⟨hrc, hca⟩ := And.intro (mg_readRootCount_eq E.c.u_fit.le hsub) (hroots u₁).cnt_add
  have htc_eq : (canonicalSchedule h).tableCap 1 =
      (canonicalSchedule h).nHigh 1 -
        (canonicalSchedule h).branchFactor 1 * (canonicalSchedule h).nLow 2 := rfl
  obtain ⟨hpp, hps⟩ := popBridgeOvfIfRoom_storeTriple h
    (mg_toOvf hz_rdy E.c.u_fit.le E.c.v_fit.le) hpool hovf u₁
  obtain ⟨out, z₁, hcp, hpf, hout, hQ⟩ := runPhysStore B.hPop (slice_inj hr.htmp B.le_pop)
    (mg_disj_pop hr.htmp) hz_rdy (mg_enc_pop hs.ovf_r hru) hpp hps
    (fun _ _ hq q h1 h2 h3 => by
      split_ifs at hq
      · exact match hq with | ⟨_, hof, _, _⟩ => hof.other_ports q h1 h2 h3
      · exact congrFun hq.2 q)
    (fun _ _ hq idx hlo hhi => by
      split_ifs at hq
      · exact match hq with | ⟨_, hof, _, _⟩ => hof.core_tail idx hlo hhi
      · exact congrFun (congrArg Cslib.WordRAM.AddressSpace.mem (congrFun hq.2 .core)) idx)
  have hs₁ := hs.of_slice hr.htmp B.le_pop (by decide) hpf
  have hk₁ (b : Fin B.nScr) (hb : b.val ≤ 26) :=
    mg_keep_slice hr.htmp B.le_pop hpf (Nat.lt_succ_of_le hb)
  have hp0 : z₁.regs (tmp (mgIdx 27)) = out.popped := (hout 0).trans (encOvfPopOut_coord_0 out)
  obtain ⟨μ, hbr, hsup⟩ := CodeExecDist.branch_skip_exists (T := (mgTReh B q_min p_max P : ℝ≥0∞))
    (cond := .eq (tmp (mgIdx 27)) (tmp (mgIdx 22))) (pos := B.phaseBIns tmp)
    (Q := fun w => MgState B E tmp x₀ w ∧
      (∀ b : Fin B.nScr, b.val ≤ 26 → w.regs (tmp b) = z.regs (tmp b)) ∧
      ∃ tree' ovf', MgForestRep E rd tree' ovf' w.addressSpaces ∧
        MgPhaseBInv E rd u₁.val tree' ovf' ∧
        ((ovf' u₁).length ≤ 2 * P.delta 1 - (k + 1) ∨ (tree' u₁).card = P.nHigh 1))
    (fun q => (hs₁.frame.frontier_eq q).le)
    (fun hpos => by
      split_ifs at hQ with hpop
      · obtain ⟨hout_eq, hof, hpool', hovf'⟩ := hQ
        have hlt : (tree u₁).card < (canonicalSchedule h).nHigh 1 := by omega
        have hF₁ := mg_forest_of_pool hF.alt_eq hF.br_eq hmeta hs0 hroots
          hof hpool' hovf' (fun u => Function.update_of_ne
            (Nat.ne_of_lt (u.isLt.trans_le (Nat.le_add_right _ _))) _ _) (fun _ => rfl)
        obtain ⟨μ', hex', hs'⟩ := mg_phaseB_popped hr hs₁ hI hF₁
          (List.ne_nil_of_length_pos hpop.1) hlt (hrem.resolve_right (Nat.ne_of_lt hlt))
          ((hk₁ (mgIdx 25) (show 25 ≤ 26 by decide)).trans hru)
          (fun i => (hout i).trans (congrArg (encOvfPopOut · i) hout_eq))
        exact ⟨μ', hex', fun w hw => match hs' w hw with
          | ⟨hsw, hkw, hrest⟩ => ⟨hsw, fun b hb => (hkw b hb).trans (hk₁ b hb), hrest⟩⟩
      · have he : z₁.regs (tmp (mgIdx 27)) = z₁.regs (tmp (mgIdx 22)) := hpos
        rw [hp0, hQ.1, hs₁.r1] at he
        exact absurd he Nat.zero_ne_one)
    (fun hneg => by
      split_ifs at hQ with hpop
      · exact absurd (show z₁.regs (tmp (mgIdx 27)) = z₁.regs (tmp (mgIdx 22)) by
          rw [hp0, hQ.1, hs₁.r1]) hneg
      · have hhi := (hI.tree_bd u₁).2
        refine ⟨hs₁, hk₁, tree, ovf, by rwa [hQ.2], hI, ?_⟩
        dsimp only [P]
        exact (Nat.eq_zero_or_pos (ovf u₁).length).imp (fun h0 => by omega) (fun _ => by omega))
  exact ⟨μ, ((of_codeExecPeak_eq hcp fun q => (hs.frame.frontier_eq q).le).seq_pure hbr).mono
    (le_of_eq (by
      rw [← (Nat.cast_ofNat : ((2 : ℕ) : ℝ≥0∞) = 2), ← Nat.cast_add (mgTReh B q_min p_max P) 2,
        ← Nat.cast_add, ← Nat.add_assoc])), hsup⟩

private theorem mg_total_cost_tail {a b c m k : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (h3c : 3 * c ≤ k) (h4k : 4 ≤ k) (hk : k ≤ m * k) :
    33 + 3 + 13 * a + 12 * b + 17 * c ≤ 48 * (m * k) :=
  ((Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9 h4k)
      (Nat.mul_le_mul_left 13 (hab.trans hbc))) (Nat.mul_le_mul_left 12 hbc)) le_rfl).trans_eq
    (show 9 * k + 13 * c + 12 * c + 17 * c = 9 * k + 14 * (3 * c) by ring)).trans
    ((Nat.add_le_add_left (Nat.mul_le_mul_left 14 h3c) _).trans
      ((show 9 * k + 14 * k ≤ 48 * k by omega).trans (Nat.mul_le_mul_left _ hk)))

/-- Total Stage 3 expected-step bound in terms of `B.cMig`, `maxLevelStepCost`, and `n ^ 2`. -/
private theorem mg_total_cost_le (B : MgBundle)
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    let Tbr := 2 ^ bridgeStepBits P
    let bA := 3 + P.numNodes 1 *
      (3 + P.delta 1 * (mgTFind B P + mgTReh B q_min p_max P + mgTPush B P + 4 + 3) + 3)
    let bB := 3 + P.numNodes 1 *
      (3 + 2 * P.delta 1 * (mgTPop B P + mgTReh B q_min p_max P + 2 + 3) + 3)
    (33 + mgTPrep B P + mgTInit B P) + (3 + Tbr * (bA + (mgTPush B P + 4 + bB) + 3)) ≤
      B.cMig * (maxLevelStepCost q_min p_max + 1) * n ^ 2 := by
  intro P Tbr bA bB
  set Mq := maxLevelStepCost q_min p_max + 1
  set N1 := P.numNodes 1
  set d1 := P.delta 1
  set nf := P.nFloor 1
  set X := Tbr * d1 * N1 * nf ^ 2
  have ⟨h3X, hfind, hprep, hpu, hpo⟩ :
      3 * X ≤ n ^ 2 ∧ Tbr * d1 * N1 * (189 + scanRootCost P) ≤ n ^ 2 ∧
        189 + bridgeEvalCost P + 2 * routerRoundCostBound P 0 P.cap ≤ n ^ 2 ∧
        46 * P.rootSlabSize + 57 ≤ 47 * nf ^ 2 ∧ 36 * P.rootSlabSize + 19 ≤ 37 * nf ^ 2 :=
    grMigrate_cost_bounds h
  have h1d : 1 ≤ d1 := Nat.one_le_two_pow.trans (canonical_two_pow_bridgeStepBits_le_delta_one h)
  have h1nf : 1 ≤ nf ^ 2 := Nat.pow_pos (P.nFloor_pos 1 (mgH1d h))
  have h4n : 4 ≤ n ^ 2 := (Nat.mul_le_mul h.two_le_n h.two_le_n).trans_eq (sq n).symm
  have hn_sq : n ≤ n ^ 2 := (Nat.le_mul_self n).trans_eq (sq n).symm
  have hN1_le : N1 ≤ n := (P.numNodes_le_cap (mgH1d h)).trans_eq (canonicalSchedule_cap h)
  have hTN : Tbr ≤ Tbr * N1 := Nat.le_mul_of_pos_right _ (P.numNodes_pos 1)
  have hTNd : Tbr * N1 ≤ Tbr * N1 * d1 := Nat.le_mul_of_pos_right _ h1d
  have hTdN : Tbr * N1 * d1 = Tbr * d1 * N1 := by ring
  have hMq : n ^ 2 ≤ Mq * n ^ 2 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h1 : mgTPrep B P ≤ B.cPrep * (Mq * n ^ 2) := Nat.mul_le_mul_left _ (hprep.trans hMq)
  have h2 : mgTInit B P ≤ 5 * B.cInit * (Mq * n ^ 2) :=
    (Nat.mul_le_mul_left B.cInit (show 4 * N1 + 1 ≤ 5 * n ^ 2 by omega)).trans
      ((by ring : B.cInit * (5 * n ^ 2) = 5 * B.cInit * n ^ 2).le.trans
        (Nat.mul_le_mul_left _ hMq))
  have h3 : Tbr * d1 * N1 * mgTFind B P ≤ B.cFind * (Mq * n ^ 2) :=
    (show Tbr * d1 * N1 * mgTFind B P = B.cFind * (Tbr * d1 * N1 * (189 + scanRootCost P)) by
      dsimp only [mgTFind]
      ring).le.trans (Nat.mul_le_mul_left _ (hfind.trans hMq))
  have hpt {cnt c u k : ℕ} (hc : cnt ≤ 3 * (Tbr * d1 * N1)) (hu : u ≤ k * nf ^ 2) :
      cnt * (c * u) ≤ k * c * (Mq * n ^ 2) :=
    ((Nat.mul_le_mul hc (Nat.mul_le_mul_left c hu)).trans_eq
      (show 3 * (Tbr * d1 * N1) * (c * (k * nf ^ 2)) = k * c * (3 * X) by
        dsimp only [X]
        ring)).trans (Nat.mul_le_mul_left _ (h3X.trans hMq))
  have h4 := hpt (c := B.cPush) (show Tbr * N1 * d1 + Tbr ≤ 3 * (Tbr * d1 * N1) by omega) hpu
  have h5 := hpt (c := B.cPop) (show 2 * (Tbr * d1 * N1) ≤ 3 * (Tbr * d1 * N1) by omega) hpo
  have h6 : 3 * (Tbr * d1 * N1) * mgTReh B q_min p_max P ≤ B.cReh * (Mq * n ^ 2) :=
    (show 3 * (Tbr * d1 * N1) * mgTReh B q_min p_max P = B.cReh * (Mq * (3 * X)) by
      dsimp only [mgTReh, X, Mq, nf]
      ring).le.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3X))
  have h7 := (congrArg (33 + 3 + 13 * Tbr + 12 * (Tbr * N1) + 17 * ·) hTdN).le.trans
    (mg_total_cost_tail hTN (hTNd.trans_eq hTdN)
      ((Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_right _ h1nf)).trans h3X) h4n hMq)
  have hlhs : (33 + mgTPrep B P + mgTInit B P) +
      (3 + Tbr * (bA + (mgTPush B P + 4 + bB) + 3)) = mgTPrep B P + mgTInit B P +
      Tbr * d1 * N1 * mgTFind B P + (Tbr * N1 * d1 + Tbr) * mgTPush B P +
      2 * (Tbr * d1 * N1) * mgTPop B P + 3 * (Tbr * d1 * N1) * mgTReh B q_min p_max P +
      (33 + 3 + 13 * Tbr + 12 * (Tbr * N1) + 17 * (Tbr * N1 * d1)) := by
    dsimp only [bA, bB, N1, d1]
    ring
  have hrhs : B.cMig * Mq * n ^ 2 = B.cPrep * (Mq * n ^ 2) + 5 * B.cInit * (Mq * n ^ 2) +
      B.cFind * (Mq * n ^ 2) + 47 * B.cPush * (Mq * n ^ 2) + 37 * B.cPop * (Mq * n ^ 2) +
      B.cReh * (Mq * n ^ 2) + 48 * (Mq * n ^ 2) := by
    dsimp only [MgBundle.cMig]
    ring
  rw [hlhs, hrhs]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4) h5) h6) h7

end Exec

section Loops

variable {U V n R p_min q_min p_max q_max r : ℕ}
  {h : ValidRegime U V n R p_min q_min p_max q_max}

private theorem mg_phaseABody_exec {B : MgBundle} {E : MgEnv h} {src : Fin 4 → Fin r}
    {tmp : Fin B.nScr → Fin r} {x₀ z : MgData r} {rd k : ℕ} {tree ovf}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    (hr : MgRun B E src tmp x₀) (hs : MgState B E tmp x₀ z)
    (hrd : rd < 2 ^ bridgeStepBits (canonicalSchedule h))
    (hF : MgForestRep E rd tree ovf z.addressSpaces)
    (hI : MgPhaseAInv E rd u₁.val tree ovf)
    (hdep : (roundSlice (canonicalSchedule h) (bridgeStepBits (canonicalSchedule h)) E.θ
      (tree u₁) rd).card ≤
      (canonicalSchedule h).delta 1 - k)
    (hrr : z.regs (tmp (mgIdx 24)) = rd) (hru : z.regs (tmp (mgIdx 25)) = u₁.val) :
    let P := canonicalSchedule h
    ∃ μ : PMF (MgData r),
      CodeExecDist E.c.w (B.phaseABody src tmp) z (mgPk x₀)
        ((mgTFind B P + mgTReh B q_min p_max P + mgTPush B P + 4 : ℕ) : ℝ≥0∞) μ ∧
      ∀ w ∈ μ.support, MgPhaseAPost B E tmp x₀ z rd k u₁ w := by
  intro P
  obtain ⟨out, z₁, seeds, hdf, hs₁, hk₁, hF₁, hout, hs0, hok⟩ :=
    mg_run_find hr hs hF (hI.tree_bd u₁).2 hrr hru
  have hf0 : z₁.regs (tmp (mgIdx 27)) = out.found := (hout 0).trans (encFindDepOut_coord_0 out)
  let bF := mgTReh B q_min p_max P + (mgTPush B P + 2)
  obtain ⟨μ, hbr, hsup⟩ := CodeExecDist.branch_skip_exists (T := (bF : ℝ≥0∞))
    (cond := .eq (tmp (mgIdx 27)) (tmp (mgIdx 22))) (pos := B.phaseAFound tmp)
    (Q := MgPhaseAPost B E tmp x₀ z rd k u₁)
    (fun q => (hs₁.frame.frontier_eq q).le)
    (fun hpos => by
      rcases hok with ⟨h0, _⟩ | ⟨y, hyA, hbry, hout_eq⟩
      · have he : z₁.regs (tmp (mgIdx 27)) = z₁.regs (tmp (mgIdx 22)) := hpos
        rw [hf0, h0, hs₁.r1] at he
        exact absurd he Nat.zero_ne_one
      · obtain ⟨p, hpt, rfl⟩ := Finset.mem_map.mp (mem_activeAt_iff.mp hyA).1
        dsimp only at hbry hout_eq
        rw [grPrim1_lift] at hbry hout_eq
        obtain ⟨μ', hex', hs'⟩ := mg_phaseA_found hr hs₁ hrd hF₁ hI hpt hbry hdep
          ((hk₁ (mgIdx 25) (show 25 ≤ 26 by decide)).trans hru)
          (fun i => (hout i).trans (congrArg (encFindDepOut · i) hout_eq))
        exact ⟨μ', hex', fun w hw => by
          obtain ⟨hsw, hkw, hrest⟩ := hs' w hw
          exact ⟨hsw, fun b hb => (hkw b hb).trans (hk₁ b hb), hrest⟩⟩)
    (fun hneg => by
      rcases hok with ⟨_, hnone⟩ | ⟨_, _, _, hout_eq⟩
      · refine ⟨hs₁, hk₁, tree, ovf, hF₁, hI, ?_⟩
        have hemp : roundSlice P (bridgeStepBits P) E.θ (tree u₁) rd = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
            obtain ⟨hpt, hbrp⟩ := Finset.mem_filter.mp hp
            have hyA : liftPrimOne E.c.st.seeds u₁ p ∈
                seeds.activeAt ((tree u₁).map (liftPrimOne E.c.st.seeds u₁)) 1 (mgH1d h) u₁ := by
              rw [grActiveAt_one_map_lift hs0]
              exact Finset.mem_map_of_mem _ hpt
            have hn := hnone _ hyA
            rw [grPrim1_lift] at hn
            exact hn hbrp
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le _
      · exact absurd (show z₁.regs (tmp (mgIdx 27)) = z₁.regs (tmp (mgIdx 22)) by
          rw [hf0, hout_eq, hs₁.r1]) hneg)
  have hbr' := hbr.mono (le_of_eq (show (bF : ℝ≥0∞) + 2 = ((bF + 2 : ℕ) : ℝ≥0∞) by
    rw [Nat.cast_add bF 2, (Nat.cast_ofNat : ((2 : ℕ) : ℝ≥0∞) = 2)]))
  exact ⟨μ, (seq_pure_nat hdf hbr').mono (Nat.cast_le.mpr (le_of_eq (by
    dsimp only [bF, mgTFind, P]
    ring))), hsup⟩

private theorem mg_for_state {B : MgBundle} {E : MgEnv h} {tmp : Fin B.nScr → Fin r}
    {x₀ z : MgData r} {cnt b : ℕ} {idx lim : Fin B.nScr} {body : MgCode r}
    {J : ℕ → AddressSpaceStore PhysPort → Prop}
    (htmp : Function.Injective tmp) (hidx : 24 ≤ idx.val) (hs : MgState B E tmp x₀ z)
    (hlim : ∀ w, MgState B E tmp x₀ w → w.regs (tmp lim) = cnt)
    (h0 : J 0 z.addressSpaces)
    (hstep : ∀ i < cnt, ∀ w, MgState B E tmp x₀ w → w.regs (tmp idx) = i →
      (∀ a : Fin B.nScr, a.val < idx.val → w.regs (tmp a) = z.regs (tmp a)) →
      J i w.addressSpaces →
      ∃ μ₁ : PMF (MgData r), CodeExecDist E.c.w body w (mgPk x₀) (b : ℝ≥0∞) μ₁ ∧
        ∀ y ∈ μ₁.support, MgState B E tmp x₀ y ∧
          (∀ a : Fin B.nScr, a.val ≤ idx.val → y.regs (tmp a) = w.regs (tmp a)) ∧
          J (i + 1) y.addressSpaces) :
    ∃ μ : PMF (MgData r),
      CodeExecDist E.c.w (forRangeCode (tmp idx) (tmp lim) (tmp (mgIdx 22)) body) z (mgPk x₀)
        ((3 + cnt * (b + 3) : ℕ) : ℝ≥0∞) μ ∧
      ∀ y ∈ μ.support, MgState B E tmp x₀ y ∧
        (∀ a : Fin B.nScr, a.val < idx.val → y.regs (tmp a) = z.regs (tmp a)) ∧
        J cnt y.addressSpaces := by
  have hcnt : Fits E.c.w cnt := (hlim z hs).symm.trans_lt (hs.frame.bounded.1 (tmp lim))
  obtain ⟨μ, hex, _, hsup⟩ := forRange_law (tmp idx) (tmp lim) (tmp (mgIdx 22))
    (I := fun i w => MgState B E tmp x₀ w ∧ w.regs (tmp idx) = i ∧
      (∀ a : Fin B.nScr, a.val < idx.val → w.regs (tmp a) = z.regs (tmp a)) ∧
      J i w.addressSpaces)
    (fun _ => ()) (fun _ _ => PMF.pure ()) hcnt (fun q => (hs.frame.frontier_eq q).le)
    ⟨hs.set_ge htmp hidx (fits_zero _),
      by rw [AddressSpace.Data.set_regs, Function.update_self],
      fun _ ha => grSet_regs_ne htmp (Nat.ne_of_lt ha), h0⟩
    (fun _ _ w ⟨hsw, hwi, _, _⟩ => ⟨hwi, hlim w hsw⟩)
    (fun i hi w ⟨hsw, hwi, hwk, hJ⟩ => by
      obtain ⟨μ₁, hb, hs₁⟩ := hstep i hi w hsw hwi hwk hJ
      refine ⟨μ₁, hb, PMF.map_const μ₁ (), fun y hy => ?_⟩
      obtain ⟨hsy, hyk, hJ'⟩ := hs₁ y hy
      exact ⟨(hyk idx le_rfl).trans hwi, hsy.r1,
        hsy.set_ge htmp hidx (Nat.lt_of_le_of_lt hi hcnt),
        by rw [AddressSpace.Data.set_regs, Function.update_self],
        fun a ha => (grSet_regs_ne htmp (Nat.ne_of_lt ha)).trans ((hyk a ha.le).trans (hwk a ha)),
        hJ'⟩)
  exact ⟨μ, hex, fun y hy => match hsup y hy with | ⟨hsy, _, hyk, hJ⟩ => ⟨hsy, hyk, hJ⟩⟩

/-- Execute the nested Phase A fixed-count loops across all `P.numNodes 1` roots in round `rd`. -/
private theorem mg_phaseA_loop {B : MgBundle} {E : MgEnv h} {src : Fin 4 → Fin r}
    {tmp : Fin B.nScr → Fin r} {x₀ z : AddressSpace.Data PhysPort r} {rd : ℕ} {t0 o0}
    (hr : MgRun B E src tmp x₀) (hs : MgState B E tmp x₀ z)
    (hrd : rd < 2 ^ bridgeStepBits (canonicalSchedule h))
    (hrr : z.regs (tmp (mgIdx 24)) = rd)
    (hF0 : MgForestRep E rd t0 o0 z.addressSpaces)
    (hI0 : MgPhaseBInv E rd ((canonicalSchedule h).numNodes 1) t0 o0) :
    let P := canonicalSchedule h
    ∃ μ : PMF (AddressSpace.Data PhysPort r),
      CodeExecDist E.c.w
        (forRangeCode (tmp (mgIdx 25)) (tmp (mgIdx 3)) (tmp (mgIdx 22))
          (forRangeCode (tmp (mgIdx 26)) (tmp (mgIdx 14)) (tmp (mgIdx 22))
            (B.phaseABody src tmp)))
        z (mgPk x₀)
        ((3 + P.numNodes 1 *
          (3 + P.delta 1 * (mgTFind B P + mgTReh B q_min p_max P + mgTPush B P + 4 + 3) + 3) : ℕ) :
          ℝ≥0∞) μ ∧
      ∀ y ∈ μ.support, MgState B E tmp x₀ y ∧
        (∀ a : Fin B.nScr, a.val < 25 → y.regs (tmp a) = z.regs (tmp a)) ∧
        ∃ tree ovf, MgForestRep E rd tree ovf y.addressSpaces ∧
          MgPhaseAInv E rd (P.numNodes 1) tree ovf := by
  intro P
  exact mg_for_state (idx := mgIdx 25) (lim := mgIdx 3)
    (J := fun i s => ∃ tree ovf, MgForestRep E rd tree ovf s ∧ MgPhaseAInv E rd i tree ovf)
    hr.htmp (show 24 ≤ 25 by decide) hs
    (fun w hw => (hw.ovf_r 3).trans (encOvfEnv_coord_3 _))
    ⟨t0, o0, hF0, mg_round_to_phaseA hrd.le hI0⟩
    fun i hi w hsw hwi hwk ⟨tr, ov, hFw, hIw⟩ => by
      let u₁ : Fin (P.numNodes 1) := ⟨i, hi⟩
      have hd0 : (roundSlice P (bridgeStepBits P) E.θ (tr u₁) rd).card ≤ P.delta 1 - 0 :=
        ((Finset.card_le_card (hIw.dep_sub u₁)).trans_lt
          (card_roundSlice_lt_delta (E.br_good u₁).1 ((mg_Ao_bounds E u₁).2.trans_lt
            (canonical_nHigh_one_lt_quarter_delta_mul_steps h)) hrd)).le.trans (by
            dsimp only [P]
            omega)
      obtain ⟨μk, hk, hsk⟩ := mg_for_state (cnt := P.delta 1) (idx := mgIdx 26) (lim := mgIdx 14)
        (J := fun k s => ∃ tree ovf, MgForestRep E rd tree ovf s ∧
          MgPhaseAInv E rd i tree ovf ∧
            (roundSlice P (bridgeStepBits P) E.θ (tree u₁) rd).card ≤ P.delta 1 - k)
        hr.htmp (show 24 ≤ 26 by decide) hsw
        (fun q hq => (hq.ovf_r 14).trans (encOvfEnv_coord_14 _))
        ⟨tr, ov, hFw, hIw, hd0⟩
        fun _ _ _ hsq _ hqk ⟨_, _, hFq, hIq, hdep⟩ =>
          mg_phaseABody_exec hr hsq hrd hFq hIq hdep
            ((hqk (mgIdx 24) (show 24 < 26 by decide)).trans
              ((hwk (mgIdx 24) (show 24 < 25 by decide)).trans hrr))
            ((hqk (mgIdx 25) (show 25 < 26 by decide)).trans hwi)
      refine ⟨μk, hk, fun y hy => ?_⟩
      obtain ⟨hsy, hyk, tr', ov', hFy, hIy, hdep⟩ := hsk y hy
      exact ⟨hsy, fun a ha => hyk a (Nat.lt_succ_of_le ha), tr', ov', hFy,
        ⟨hIy.nodup, hIy.disj_old, hIy.union_old, hIy.old_le, hIy.dep_sub, fun u hu =>
          (Nat.lt_succ_iff_lt_or_eq.mp hu).elim (hIy.dep_done u) fun he => by
            rw [show u = u₁ from Fin.ext he]
            exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hdep.trans_eq (Nat.sub_self _))),
          hIy.ovf_le, hIy.arr_iff, hIy.tree_bd, hIy.tot_le, hIy.ovf_val⟩⟩

/-- Execute the nested Phase B fixed-count drain loops across all `P.numNodes 1` roots. -/
private theorem mg_phaseB_loop {B : MgBundle} {E : MgEnv h} {src : Fin 4 → Fin r}
    {tmp : Fin B.nScr → Fin r} {x₀ z : AddressSpace.Data PhysPort r} {rd : ℕ} {t1 o2}
    (hr : MgRun B E src tmp x₀) (hs : MgState B E tmp x₀ z)
    (hF2 : MgForestRep E rd t1 o2 z.addressSpaces)
    (hI2 : MgPhaseBInv E rd 0 t1 o2) :
    let P := canonicalSchedule h
    ∃ μ : PMF (AddressSpace.Data PhysPort r),
      CodeExecDist E.c.w
        (forRangeCode (tmp (mgIdx 25)) (tmp (mgIdx 3)) (tmp (mgIdx 22))
          (forRangeCode (tmp (mgIdx 26)) (tmp (mgIdx 20)) (tmp (mgIdx 22)) (B.phaseBBody tmp)))
        z (mgPk x₀)
        ((3 + P.numNodes 1 *
          (3 + 2 * P.delta 1 * (mgTPop B P + mgTReh B q_min p_max P + 2 + 3) + 3) : ℕ) : ℝ≥0∞) μ ∧
      ∀ y ∈ μ.support, MgState B E tmp x₀ y ∧
        (∀ a : Fin B.nScr, a.val < 25 → y.regs (tmp a) = z.regs (tmp a)) ∧
        ∃ tree ovf, MgForestRep E rd tree ovf y.addressSpaces ∧
          MgPhaseBInv E rd (P.numNodes 1) tree ovf := by
  intro P
  exact mg_for_state (idx := mgIdx 25) (lim := mgIdx 3)
    (J := fun i s => ∃ tree ovf, MgForestRep E rd tree ovf s ∧ MgPhaseBInv E rd i tree ovf)
    hr.htmp (show 24 ≤ 25 by decide) hs
    (fun w hw => (hw.ovf_r 3).trans (encOvfEnv_coord_3 _)) ⟨t1, o2, hF2, hI2⟩
    fun i hi w hsw hwi _ ⟨tr, ov, hFw, hIw⟩ => by
      let u₁ : Fin (P.numNodes 1) := ⟨i, hi⟩
      obtain ⟨_, _, _, _, _, _, hovf, _⟩ := hFw.body
      obtain ⟨μk, hk, hsk⟩ := mg_for_state (cnt := 2 * P.delta 1)
        (idx := mgIdx 26) (lim := mgIdx 20)
        (J := fun k s => ∃ tree ovf, MgForestRep E rd tree ovf s ∧
          MgPhaseBInv E rd i tree ovf ∧
          ((ovf u₁).length ≤ 2 * P.delta 1 - k ∨ (tree u₁).card = P.nHigh 1))
        hr.htmp (show 24 ≤ 26 by decide) hsw
        (fun q hq => (hq.prep_r 5).trans (encPrepTrigOut_coord_5 _))
        ⟨tr, ov, hFw, hIw, Or.inl (hovf.len_le u₁)⟩
        fun _ _ _ hsq _ hqk ⟨_, _, hFq, hIq, hrem⟩ =>
          mg_phaseBBody_exec hr hsq hFq hIq hrem
            ((hqk (mgIdx 25) (show 25 < 26 by decide)).trans hwi)
      refine ⟨μk, hk, fun y hy => ?_⟩
      obtain ⟨hsy, hyk, tr', ov', hFy, hIy, hrem⟩ := hsk y hy
      exact ⟨hsy, fun a ha => hyk a (Nat.lt_succ_of_le ha), tr', ov', hFy,
        ⟨hIy.nodup, hIy.ovf_lt, hIy.disj, hIy.union_eq, fun u hu =>
          (Nat.lt_succ_iff_lt_or_eq.mp hu).elim (hIy.drained u) fun he => by
            rw [show u = u₁ from Fin.ext he]
            dsimp only [P] at hrem
            exact hrem.imp_left fun h0 => List.eq_nil_of_length_eq_zero (by omega),
          hIy.tree_bd, hIy.tot_le, hIy.ovf_val⟩⟩

end Loops

/-! ## Section 4: Round Composition and Full Stage 3 Emitter -/

section Round

variable {U V n R p_min q_min p_max q_max r : ℕ}
  {h : ValidRegime U V n R p_min q_min p_max q_max}

private theorem mg_forest_to_post {E : MgEnv h} {m : ℕ} {tmp : Fin m → Fin r}
    {x z : MgData r} {tree ovf}
    (hs0_eq : E.s0' = altTopSeedOf h E.c.w (x.addressSpaces .core).mem)
    (hfr : PhysRehashFrame h E.c.w tmp x z)
    (hF : MgForestRep E (2 ^ bridgeStepBits (canonicalSchedule h)) tree ovf z.addressSpaces)
    (hI : MgPhaseBInv E (2 ^ bridgeStepBits (canonicalSchedule h))
      ((canonicalSchedule h).numNodes 1) tree ovf) :
    MigratePost E.c E.d' tmp x z := by
  let P := canonicalSchedule h
  obtain ⟨seeds, cnts, vals, hmeta, hs0, hpool, hovf, hroots⟩ := hF.body
  have hsd : coreSeedsOf h E.c.w (z.addressSpaces .core).mem = seeds := hmeta.ready.seeds_eq
  refine ⟨hfr, hF.alt_eq.trans hs0_eq, by rwa [hsd], by rwa [hsd],
    cnts, vals, hpool, fun u hlo hhi => ?_, fun u => ?_⟩
  · have hu : P.numNodes 1 + (u - P.numNodes 1) = u := Nat.add_sub_of_le hlo
    have hlt : u - P.numNodes 1 < P.numNodes 1 := by
      dsimp only [P]
      omega
    dsimp only [P] at hu
    rw [← hu, hovf.cnt_eq ⟨u - P.numNodes 1, hlt⟩, (mg_round_exit hI _).1, List.length_nil]
  · have htr := (mg_round_exit hI u).2
    have hru := hroots u
    rw [htr] at hru
    obtain ⟨st_u, sl_u, hsub, hsl, hsem⟩ := hru.witness
    dsimp only
    rw [← hs0_eq, hsd]
    exact ⟨st_u, sl_u, hru.cnt_add, hsub, hsl, fun j h1j hjd v hin =>
      grNodeStoreSem_congr_val (hsem j h1j hjd v hin) fun _ _ =>
        mg_tV_of_lt E u (Fin.isLt _)⟩

private theorem mg_round_exec {B : MgBundle} {E : MgEnv h} {src : Fin 4 → Fin r}
    {tmp : Fin B.nScr → Fin r} {x₀ z : MgData r} {rd : ℕ}
    (hr : MgRun B E src tmp x₀) (hs : MgState B E tmp x₀ z)
    (hrd : rd < 2 ^ bridgeStepBits (canonicalSchedule h))
    (hrr : z.regs (tmp (mgIdx 24)) = rd)
    (hJ : ∃ tree ovf, MgForestRep E rd tree ovf z.addressSpaces ∧
      MgPhaseBInv E rd ((canonicalSchedule h).numNodes 1) tree ovf) :
    let P := canonicalSchedule h
    let bA := 3 + P.numNodes 1 *
      (3 + P.delta 1 * (mgTFind B P + mgTReh B q_min p_max P + mgTPush B P + 4 + 3) + 3)
    let bB := 3 + P.numNodes 1 *
      (3 + 2 * P.delta 1 * (mgTPop B P + mgTReh B q_min p_max P + 2 + 3) + 3)
    ∃ μ : PMF (MgData r),
      CodeExecDist E.c.w
        (.seq (forRangeCode (tmp (mgIdx 25)) (tmp (mgIdx 3)) (tmp (mgIdx 22))
            (forRangeCode (tmp (mgIdx 26)) (tmp (mgIdx 14)) (tmp (mgIdx 22))
              (B.phaseABody src tmp))) <|
          .seq (B.trigCode src tmp)
            (forRangeCode (tmp (mgIdx 25)) (tmp (mgIdx 3)) (tmp (mgIdx 22))
              (forRangeCode (tmp (mgIdx 26)) (tmp (mgIdx 20)) (tmp (mgIdx 22))
                (B.phaseBBody tmp))))
        z (mgPk x₀) ((bA + (mgTPush B P + 4 + bB) : ℕ) : ℝ≥0∞) μ ∧
      ∀ y ∈ μ.support, MgState B E tmp x₀ y ∧ y.regs (tmp (mgIdx 24)) = rd ∧
        ∃ tree ovf, MgForestRep E (rd + 1) tree ovf y.addressSpaces ∧
          MgPhaseBInv E (rd + 1) (P.numNodes 1) tree ovf := by
  intro P bA bB
  obtain ⟨t0, o0, hF0, hI0⟩ := hJ
  let Q (y : MgData r) : Prop := MgState B E tmp x₀ y ∧ y.regs (tmp (mgIdx 24)) = rd ∧
    ∃ tree ovf, MgForestRep E (rd + 1) tree ovf y.addressSpaces ∧
      MgPhaseBInv E (rd + 1) (P.numNodes 1) tree ovf
  let cB := forRangeCode (tmp (mgIdx 25)) (tmp (mgIdx 3)) (tmp (mgIdx 22))
    (forRangeCode (tmp (mgIdx 26)) (tmp (mgIdx 20)) (tmp (mgIdx 22)) (B.phaseBBody tmp))
  obtain ⟨μA, hA, hsA⟩ := mg_phaseA_loop hr hs hrd hrr hF0 hI0
  obtain ⟨μ, hex, _, hQ⟩ := seq_const_exists_law (c₂ := .seq (B.trigCode src tmp) cB)
    (b₂ := mgTPush B P + 4 + bB) (Function.const _ ()) (fun _ => PMF.pure ()) (Q := Q)
    hA fun z₁ hz₁ => by
      obtain ⟨hs₁, hk₁, t1, o1, hF1, hI1⟩ := hsA z₁ hz₁
      obtain ⟨μT, hT, hsT⟩ := mg_trig_exec hr hs₁ hrd hF1 hI1
        ((hk₁ (mgIdx 24) (show 24 < 25 by decide)).trans hrr)
      obtain ⟨μTB, hTB, _, hQTB⟩ := seq_const_exists_law (c₂ := cB) (b₂ := bB)
        (Function.const _ ()) (fun _ => PMF.pure ()) (Q := Q) hT fun z₂ hz₂ => by
          obtain ⟨hs₂, hrr₂, o2, hF2, hI2⟩ := hsT z₂ hz₂
          obtain ⟨μB, hB, hsB⟩ := mg_phaseB_loop hr hs₂ hF2 hI2
          exact ⟨μB, hB, PMF.map_const μB (), fun y hy => match hsB y hy with
            | ⟨hsy, hyk, hJy⟩ => ⟨hsy, (hyk (mgIdx 24) (show 24 < 25 by decide)).trans hrr₂, hJy⟩⟩
      exact ⟨μTB, hTB, PMF.map_const μTB (), hQTB⟩
  exact ⟨μ, hex, hQ⟩

end Round

/-- Parameter-free, width-free (`¬ReadsWidth`) seven-port `physSig` emitter for gradual
global-rehash migration (Stage 3). Given a sampled good alternate level-`0` seed in
`CoreRegion.altSeeds` and a sampled good bridge seed in `CoreRegion.bridgeSeed`, migrates every
level-`1` root subtree from `Ao u` to `An u` and applies the single-key insert/delete trigger in at
most `cMig * (maxLevelStepCost q_min p_max + 1) * n ^ 2` expected steps with a peak-frontier bound
equal to the initial frontiers and `MigratePost` on every supported outcome. Source registers in
`src` may alias. -/
theorem exists_migrateGlobal_phys :
    ∃ (nScr cMig : ℕ)
      (emit : ∀ {r : ℕ}, (Fin 4 → Fin r) → (Fin nScr → Fin r) →
        AddressSpace.Code physSig .exact r),
      ∀ {r : ℕ} (src : Fin 4 → Fin r) (tmp : Fin nScr → Fin r),
        Function.Injective tmp → (∀ i j, src i ≠ tmp j) →
        ¬(emit src tmp).ReadsWidth ∧
        ∀ {U V n R p_min q_min p_max q_max : ℕ}
          {h : ValidRegime U V n R p_min q_min p_max q_max}
          (c : GlobalSampleCtx h) (insVal : ℕ) (d' : (canonicalSchedule h).PaddedDict)
          (x : AddressSpace.Data PhysPort r),
          let P := canonicalSchedule h
          let h1d := Nat.one_le_of_lt P.two_le_depth
          let m₀ := (x.addressSpaces .core).mem
          let s0' := altTopSeedOf h c.w m₀
          let gAlt := replaceSeedRow c.st.seeds 0 (fun _ => s0')
          GlobalRehashDictMode c insVal d' →
          PhysRehashReady h c.w x →
          x.regs ∘ src = encode (⟨c.opMode, c.tag, c.idx, insVal⟩ : GlobalRehashArgs) →
          TreeStoreRep h c.w c.scheme c.st c.padCard (coreView h c.w 0 m₀) →
          P.IsGoodNodeSeed 0 s0' (primSetZero P c.S') →
          IsGoodBridgeSeed P (bridgeStepBits P) (bridgeSeedOf h c.w m₀)
            (fun u => c.st.seeds.primSetAt (P.paddedDom c.d) 1 h1d u)
            (fun u => gAlt.primSetAt c.S' 1 h1d u) →
          ∃ μ : PMF (AddressSpace.Data PhysPort r),
            CodeExecDist c.w (emit src tmp) x (fun q => (x.addressSpaces q).frontier)
              ((cMig * (maxLevelStepCost q_min p_max + 1) * n ^ 2 : ℕ) : ℝ≥0∞) μ ∧
            ∀ z ∈ μ.support, MigratePost c d' tmp x z := by
  obtain ⟨nP, cP, eP, hP⟩ := realizes_prepTrigger
  obtain ⟨nI, cI, eI, hI⟩ := realizes_initBridgeOvf
  obtain ⟨nF, cF, eF, hF⟩ := realizes_findDeparting
  obtain ⟨nO, cO, eO, hO⟩ := realizes_popBridgeOvfIfRoom
  obtain ⟨nR, cR, eR, hR⟩ := exists_rehLvl1
  obtain ⟨nU, cU, eU, hU⟩ := realizes_pushBridgeOvf
  let B : MgBundle :=
    ⟨nP, cP, nI, cI, nF, cF, nO, cO, nR, cR, nU, cU,
      eP, eI, eF, eO, eR, eU, hP, hI, hF, hO, hR, hU⟩
  refine ⟨B.nScr, B.cMig, fun src tmp => B.emit src tmp, fun src tmp htmp hdisj =>
    ⟨B.not_readsWidth htmp hdisj, fun {U V n R p_min q_min p_max q_max h} c insVal d' x
      hd' hx hin hsr htop hbr => ?_⟩⟩
  let E : MgEnv h := ⟨c, insVal, d', hd', altTopSeedOf h c.w (x.addressSpaces .core).mem,
    bridgeSeedOf h c.w (x.addressSpaces .core).mem, htop, hbr⟩
  have hr : MgRun B E src tmp x := ⟨htmp, hdisj, hx, hin⟩
  obtain ⟨y₀, hpro, hs₀, hF₀⟩ := mg_prologue_exec hr hsr rfl rfl
  let P := canonicalSchedule h
  have hT_fit : Fits c.w (2 ^ bridgeStepBits P) :=
    ((hs₀.prep_r 4).trans (encPrepTrigOut_coord_4 _)).symm.trans_lt
      (hs₀.frame.bounded.1 (tmp (mgIdx 19)))
  obtain ⟨μ, hloop, _, hsup⟩ := forRange_law (tmp (mgIdx 24)) (tmp (mgIdx 19))
    (tmp (mgIdx 22))
    (I := fun rd w => MgState B E tmp x w ∧ w.regs (tmp (mgIdx 24)) = rd ∧
      ∃ tree ovf, MgForestRep E rd tree ovf w.addressSpaces ∧
        MgPhaseBInv E rd (P.numNodes 1) tree ovf)
    (fun _ => ()) (fun _ _ => PMF.pure ()) hT_fit (fun q => (hs₀.frame.frontier_eq q).le)
    ⟨hs₀.set_ge htmp (show 24 ≤ 24 by decide) (fits_zero _),
      by rw [AddressSpace.Data.set_regs, Function.update_self],
      E.Ao, fun _ => [], hF₀, mg_round_init E⟩
    (fun _ _ w ⟨hsw, hwr, _⟩ => ⟨hwr, (hsw.prep_r 4).trans (encPrepTrigOut_coord_4 _)⟩)
    (fun rd hrd w ⟨hsw, hwr, hJ⟩ => by
      obtain ⟨μr, hrx, hsr'⟩ := mg_round_exec hr hsw hrd hwr hJ
      exact ⟨μr, hrx, PMF.map_const μr (), fun y hy => match hsr' y hy with
        | ⟨hsy, hyr, hJ'⟩ => ⟨hyr, hsy.r1,
            hsy.set_ge htmp (show 24 ≤ 24 by decide) (Nat.lt_of_le_of_lt hrd hT_fit),
            by rw [AddressSpace.Data.set_regs, Function.update_self], hJ'⟩⟩)
  exact ⟨μ, (seq_pure_nat hpro hloop).mono (Nat.cast_le.mpr (mg_total_cost_le B h)),
    fun z hz => by
    obtain ⟨hsz, _, tr, ov, hFz, hIz⟩ := hsup z hz
    exact mg_forest_to_post rfl hsz.frame hFz hIz⟩

/-! ## Section 3: Closed and Conditional Witnesses -/

/-- Witness checking `¬ReadsWidth` of `exists_migrateGlobal_phys` on aliased `src` registers (tied
to a conditional `MigratePost` clause, not a closed inhabitant of `GlobalSampleCtx`/`TreeStoreRep`)
together with closed `3 ≤ numNodes 1` and `grMigrate_cost_bounds` at the `depth = 2`,
`U = 2 ^ w - 1`, `¬Fits w (U + n)` boundary. -/
private example :
    let s := thresholdLogN 1 2
    let L := 2 ^ (10 * s)
    let n := 2 ^ L
    let w := 2 * L + 1
    let U := 2 ^ w - 1
    (∃ (nScr : ℕ) (cd : AddressSpace.Code physSig .exact (4 + nScr)),
      let srcAlias : Fin 4 → Fin (4 + nScr) := fun _ => ⟨0, by omega⟩
      ¬cd.ReadsWidth ∧
      ∀ {U' V' n' R' p1 q1 p2 q2 : ℕ} {h' : ValidRegime U' V' n' R' p1 q1 p2 q2}
        (c : GlobalSampleCtx h') (insVal : ℕ) (d' : (canonicalSchedule h').PaddedDict)
        (x : AddressSpace.Data PhysPort (4 + nScr)),
        let P := canonicalSchedule h'
        let m₀ := (x.addressSpaces .core).mem
        GlobalRehashDictMode c insVal d' → PhysRehashReady h' c.w x →
        x.regs ∘ srcAlias = encode (⟨c.opMode, c.tag, c.idx, insVal⟩ : GlobalRehashArgs) →
        TreeStoreRep h' c.w c.scheme c.st c.padCard (coreView h' c.w 0 m₀) →
        P.IsGoodNodeSeed 0 (altTopSeedOf h' c.w m₀) (primSetZero P c.S') →
        IsGoodBridgeSeed P (bridgeStepBits P) (bridgeSeedOf h' c.w m₀)
          (fun u => c.st.seeds.primSetAt (P.paddedDom c.d) 1 (mgH1d h') u)
          (fun u => (replaceSeedRow c.st.seeds 0
            (fun _ => altTopSeedOf h' c.w m₀)).primSetAt c.S' 1 (mgH1d h') u) →
        ∃ (T : ℝ≥0∞) (μ : PMF (AddressSpace.Data PhysPort (4 + nScr))),
          CodeExecDist c.w cd x (fun q => (x.addressSpaces q).frontier) T μ ∧
          ∀ z ∈ μ.support, MigratePost c d' (Fin.natAdd 4) x z) ∧
    (∃ h : ValidRegime U 1 n (2 ^ (L - s)) 1 1 2 1,
      (canonicalSchedule h).depth = 2 ∧ ¬Fits w (U + n) ∧
      3 ≤ (canonicalSchedule h).numNodes 1 ∧
      3 * (2 ^ bridgeStepBits (canonicalSchedule h) * (canonicalSchedule h).delta 1 *
        (canonicalSchedule h).numNodes 1 * (canonicalSchedule h).nFloor 1 ^ 2) ≤ n ^ 2) := by
  obtain ⟨nScr, _, emit, hE⟩ := exists_migrateGlobal_phys
  obtain ⟨hnw, hrun⟩ := hE (fun _ : Fin 4 => (⟨0, by omega⟩ : Fin (4 + nScr))) (Fin.natAdd 4)
    (Fin.natAdd_injective nScr 4)
    (fun _ j he => absurd (congrArg Fin.val he) (show 0 ≠ 4 + j.val by omega))
  obtain ⟨h, hd2, _, hnf⟩ := Ops.exists_validRegime_depth_two_overflow (V := 1) le_rfl
  have hd1 := delta_pos_of_le_depth h (mgH1d h)
  have hwm := canonical_two_mul_workMax_le_numNodes_one h
  dsimp only [workMaxSubtreeItems] at hwm
  refine ⟨⟨nScr, _, hnw, ?_⟩, h, hd2, hnf, by omega, (grMigrate_cost_bounds h).1⟩
  intro _ _ _ _ _ _ _ _ _ c insVal d' x _ _ hd' hx hin hsr htop hbr
  obtain ⟨μ, hex, hsup⟩ := hrun c insVal d' x hd' hx hin hsr htop hbr
  exact ⟨_, μ, hex, hsup⟩

/-- Conditional witness (not a closed non-vacuity witness) exercising `exists_migrateGlobal_phys`
and inspecting all seven `PhysPort`s on `MigratePost`. -/
private example {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    (c : GlobalSampleCtx h) (insVal : ℕ) (d' : (canonicalSchedule h).PaddedDict)
    (st : AddressSpaceStore PhysPort)
    (hd' : GlobalRehashDictMode c insVal d')
    (hbd : st.Bounded) (hcfg : CfgRep h c.w (st .cfg))
    (hcw : (st .core).width = c.w) (hcf : coreWords h c.w ≤ (st .core).frontier)
    (hcff : Fits c.w (st .core).frontier)
    (hnw : (st .overflowCnt).width = c.w)
    (hnf : physPortWords h c.w .overflowCnt ≤ (st .overflowCnt).frontier)
    (hnff : Fits c.w (st .overflowCnt).frontier)
    (hsw : (st .overflowSlots).width = c.w)
    (hsf : physPortWords h c.w .overflowSlots ≤ (st .overflowSlots).frontier)
    (hsff : Fits c.w (st .overflowSlots).frontier)
    (hins : Fits c.w insVal)
    (hsr : TreeStoreRep h c.w c.scheme c.st c.padCard (coreView h c.w 0 (st .core).mem))
    (htop : (canonicalSchedule h).IsGoodNodeSeed 0 (altTopSeedOf h c.w (st .core).mem)
      (primSetZero (canonicalSchedule h) c.S'))
    (hbr : IsGoodBridgeSeed (canonicalSchedule h) (bridgeStepBits (canonicalSchedule h))
      (bridgeSeedOf h c.w (st .core).mem)
      (fun u => c.st.seeds.primSetAt ((canonicalSchedule h).paddedDom c.d) 1 (mgH1d h) u)
      (fun u => (replaceSeedRow c.st.seeds 0
        (fun _ => altTopSeedOf h c.w (st .core).mem)).primSetAt c.S' 1 (mgH1d h) u)) :
    ∃ (nScr : ℕ) (cd : AddressSpace.Code physSig .exact (4 + nScr))
      (x : AddressSpace.Data PhysPort (4 + nScr)) (T : ℝ≥0∞)
      (μ : PMF (AddressSpace.Data PhysPort (4 + nScr))),
      x.addressSpaces = st ∧ ¬cd.ReadsWidth ∧
      CodeExecDist c.w cd x (fun q => (st q).frontier) T μ ∧
      ∀ z ∈ μ.support,
        MigratePost c d' (Fin.natAdd 4) x z ∧
        z.addressSpaces .cfg = st .cfg ∧ z.addressSpaces .rootPref = st .rootPref ∧
        z.addressSpaces .bridgeSeed = st .bridgeSeed ∧ z.addressSpaces .rKeys = st .rKeys ∧
        (∀ q, (z.addressSpaces q).width = (st q).width ∧
          (z.addressSpaces q).frontier = (st q).frontier) ∧
        ∀ idx, coreWords h c.w ≤ idx → (z.addressSpaces .core).mem idx = (st .core).mem idx := by
  obtain ⟨nScr, _, _, hE⟩ := exists_migrateGlobal_phys
  let a : GlobalRehashArgs := ⟨c.opMode, c.tag, c.idx, insVal⟩
  let x : MgData (4 + nScr) :=
    ⟨fun i => if hi : i.val < 4 then encGlobalRehashArgs a ⟨i.val, hi⟩ else 0, st⟩
  have ⟨h2n, hU⟩ : 2 * n ≤ U ∧ U < 2 ^ c.w := ⟨h.two_mul_n_le_univ, c.u_fit⟩
  have hj : ∀ j : Fin 4, Fits c.w (encGlobalRehashArgs a j) := encGlobalRehashArgs_fits
    (by
      rcases c.trigger with ⟨ho, _⟩ | ⟨ho, _⟩ <;>
        exact grFits_le_three c (show c.opMode ≤ 3 by omega))
    (by
      rcases c.key_enc with ⟨ht, _⟩ | ⟨ht, _⟩ <;>
        exact grFits_le_three c (show c.tag ≤ 3 by omega))
    (by rcases c.key_enc with ⟨_, hx, _⟩ | ⟨_, hx, _⟩ <;> exact show c.idx < 2 ^ c.w by omega)
    hins
  have hrf (i : Fin (4 + nScr)) : Fits c.w (x.regs i) := by
    dsimp only [x]
    split_ifs with hi
    · exact hj ⟨i.val, hi⟩
    · exact fits_zero c.w
  obtain ⟨hnw_cd, hrun⟩ := hE (Fin.castAdd nScr) (Fin.natAdd 4) (Fin.natAdd_injective nScr 4)
    (fun i j he => absurd (congrArg Fin.val he) (show i.val ≠ 4 + j.val by omega))
  obtain ⟨μ, hex, hsup⟩ := hrun
    c insVal d' x hd' ⟨⟨hrf, hbd⟩, hcfg, hcw, hcf, hcff, hnw, hnf, hnff, hsw, hsf, hsff⟩
    (funext fun i => dite_eq_left i.isLt) hsr htop hbr
  refine ⟨nScr, _, x, _, μ, rfl, hnw_cd, hex, fun z hz => ?_⟩
  have hp := hsup z hz
  exact ⟨hp, hp.frame.other_ports .cfg (by decide) (by decide) (by decide),
    hp.frame.other_ports .rootPref (by decide) (by decide) (by decide),
    hp.frame.other_ports .bridgeSeed (by decide) (by decide) (by decide),
    hp.frame.other_ports .rKeys (by decide) (by decide) (by decide),
    fun q => ⟨hp.frame.width_eq q, hp.frame.frontier_eq q⟩, hp.frame.core_tail⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash

end
